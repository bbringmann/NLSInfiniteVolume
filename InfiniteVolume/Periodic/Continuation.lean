module

public import InfiniteVolume.Periodic.Stability
import Mathlib.Order.Filter.Cofinite

/-!
# Deterministic continuation along bounded Galerkin grids

Local stability propagates convergence to adjacent grid points. Local solutions are then glued
on expanding symmetric intervals; no global Galerkin convergence theorem is used.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace InfiniteVolume.Periodic

private theorem localTime_pos_aux {c γ K : ℝ} (hc : 0 < c) (hK : 0 < K) :
    0 < localTime c γ K := lt_min zero_lt_one (mul_pos hc (Real.rpow_pos_of_pos hK _))

private theorem localTime_mono_aux {c d γ K : ℝ} (hcd : c ≤ d) (hK : 0 ≤ K) :
    localTime c γ K ≤ localTime d γ K :=
  min_le_min_left _ (mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg hK _))

private theorem point_le_yNorm_aux (I : Set ℝ) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ)
    (t : ℝ) (ht : t ∈ I) : ‖u t‖ₑ ≤ yNorm I u w := by
  apply le_add_right
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

private theorem exists_step_aux (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ K : ℝ, 1 ≤ K → ∀ (φ : Hsig) (𝒩 : Set ℕ) (t₀ : ℝ) (ψ : Hsig),
      ‖ψ‖ ≤ K →
      Tendsto (fun m ↦ galSol p L (2 ^ m) t₀ φ) (atTop ⊓ 𝓟 𝒩) (𝓝 ψ) →
      (∀ m ∈ 𝒩, ‖galSol p L (2 ^ m) t₀ φ‖ ≤ K) →
      ∃ u w, IsStrongSol p L Set.univ
          (Set.Icc (t₀ - localTime c₀ (localExponent p) K)
            (t₀ + localTime c₀ (localExponent p) K)) t₀ ψ u w ∧
        ∀ t ∈ Set.Icc (t₀ - localTime c₀ (localExponent p) K)
            (t₀ + localTime c₀ (localExponent p) K),
          Tendsto (fun m ↦ galSol p L (2 ^ m) t φ) (atTop ⊓ 𝓟 𝒩) (𝓝 (u t)) := by
  obtain ⟨Cl, cl, _, hcl, hloc⟩ := local_existence p hp3 hp5 L hL
  obtain ⟨Cs, cs, _, hcs, hstab⟩ := stability p hp3 hp5 L hL
  refine ⟨min cl cs, lt_min hcl hcs, fun K hK φ 𝒩 t₀ ψ hψ hconv hb ↦ ?_⟩
  let δ := localTime (min cl cs) (localExponent p) K
  have hδ : 0 < δ := localTime_pos_aux (lt_min hcl hcs) (by linarith only [hK])
  have hδl : δ ≤ localTime cl (localExponent p) K :=
    localTime_mono_aux (min_le_left _ _) (by linarith only [hK])
  have hδs : δ ≤ localTime cs (localExponent p) K :=
    localTime_mono_aux (min_le_right _ _) (by linarith only [hK])
  have ht₀ : t₀ ∈ Set.Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hIl : Set.Icc (t₀ - δ) (t₀ + δ) ⊆
      Set.Icc (t₀ - localTime cl (localExponent p) K)
        (t₀ + localTime cl (localExponent p) K) := by
    intro t ht
    exact ⟨by linarith only [ht.1, hδl], by linarith only [ht.2, hδl]⟩
  have hIs : Set.Icc (t₀ - δ) (t₀ + δ) ⊆
      Set.Icc (t₀ - localTime cs (localExponent p) K)
        (t₀ + localTime cs (localExponent p) K) := by
    intro t ht
    exact ⟨by linarith only [ht.1, hδs], by linarith only [ht.2, hδs]⟩
  obtain ⟨u, w, hu⟩ := (hloc Set.univ K hK t₀ ψ hψ (t₀ - δ) (t₀ + δ) ht₀ hIl).1
  refine ⟨u, w, hu, fun t ht ↦ ?_⟩
  have hinit : u t₀ = ψ := hu.apply_initial
  let F : Filter ℕ := atTop ⊓ 𝓟 𝒩
  have hdiff : Tendsto (fun m ↦ ‖u t₀ - galSol p L (2 ^ m) t₀ φ‖ₑ) F (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := u t₀)).sub hconv).enorm
    simpa only [hinit, sub_self, enorm_zero] using h
  have hrem := (tendsto_lintegral_nonlinH_sub_proj hp3 hp5 hL
    (show t₀ - δ ≤ t₀ + δ by linarith) (hu.2.1 _ _ Set.Subset.rfl)).mono_left
      (show F ≤ atTop from inf_le_left)
  have hupper := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal Cs) (hdiff.add hrem)
    (Or.inr ENNReal.ofReal_ne_top)
  simp only [add_zero, mul_zero] at hupper
  have hbound : ∀ᶠ m in F, ‖u t - galSol p L (2 ^ m) t φ‖ₑ ≤
      ENNReal.ofReal Cs * (‖u t₀ - galSol p L (2 ^ m) t₀ φ‖ₑ +
        ∫⁻ s in Set.Icc (t₀ - δ) (t₀ + δ),
          ‖nonlinH p L Set.univ (w s) - nonlinH p L ↑(modes L (2 ^ m)) (w s)‖ₑ) := by
    apply eventually_inf_principal.mpr
    apply Filter.Eventually.of_forall
    intro m hm
    have hv := (isStrongSol_galSol p hp3 hp5 L hL (2 ^ m) φ).recenter hp3 hp5 hL
      Set.ordConnected_univ Set.ordConnected_Icc (Set.subset_univ _) ht₀
    have hu' := hu.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc
      Set.Subset.rfl ht₀
    have hh := (hstab K hK m t₀ (t₀ - δ) (t₀ + δ) ht₀ hIs u
      (fun s ↦ galSol p L (2 ^ m) s φ) w (fun s ↦ galRep p L (2 ^ m) s φ)
      hu' hv (by rwa [hinit]) (hb m hm)).2.2
    exact (point_le_yNorm_aux _ (u - fun s ↦ galSol p L (2 ^ m) s φ)
      (w - fun s ↦ galRep p L (2 ^ m) s φ) t ht).trans hh
  have hzero := tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Filter.Eventually.of_forall fun m ↦ (bot_le : (0 : ℝ≥0∞) ≤
      ‖u t - galSol p L (2 ^ m) t φ‖ₑ)) hbound
  apply tendsto_iff_enorm_sub_tendsto_zero.mpr
  simpa only [enorm_sub_rev] using hzero

private theorem glue_three_aux {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L)
    (a' a b b' : ℝ) (haa : a' ≤ a) (hab : a ≤ b) (hbb : b ≤ b') (t₀ : ℝ) (ψ : Hsig)
    (u ur ul : ℝ → Hsig) (w wr wl : ℝ → ℝ →ᵇ ℂ)
    (hu : IsStrongSol p L Set.univ (Set.Icc a b) t₀ ψ u w)
    (hr : IsStrongSol p L Set.univ (Set.Icc b b') b (u b) ur wr)
    (hl : IsStrongSol p L Set.univ (Set.Icc a' a) a (u a) ul wl) :
    ∃ U W, IsStrongSol p L Set.univ (Set.Icc a' b') t₀ ψ U W ∧
      Set.EqOn U u (Set.Icc a b) ∧ Set.EqOn U ur (Set.Icc b b') ∧
        Set.EqOn U ul (Set.Icc a' a) := by
  obtain ⟨_, v, z, hv, he, her⟩ := hu.glue hp3 hp5 hL Set.ordConnected_Icc
    Set.ordConnected_Icc hr (t₁ := b) ⟨⟨hab, le_rfl⟩, ⟨le_rfl, hbb⟩⟩ hr.apply_initial
  rw [Set.Icc_union_Icc_eq_Icc hab hbb] at hv
  have hla : ul a = v a := hl.apply_initial.trans (he ⟨le_rfl, hab⟩).symm
  obtain ⟨_, U, W, hU, hev, hel⟩ := hv.glue hp3 hp5 hL Set.ordConnected_Icc
    Set.ordConnected_Icc hl (t₁ := a) ⟨⟨le_rfl, hab.trans hbb⟩, ⟨haa, le_rfl⟩⟩ hla
  rw [Set.union_comm, Set.Icc_union_Icc_eq_Icc haa (hab.trans hbb)] at hU
  refine ⟨U, W, hU, fun t ht ↦ ?_, fun t ht ↦ ?_, hel⟩
  · exact (hev ⟨ht.1, ht.2.trans hbb⟩).trans (he ht)
  · exact (hev ⟨hab.trans ht.1, ht.2⟩).trans (her ht)

private theorem bound_of_limit_aux {α : Type*} {F : Filter α} [F.NeBot] {v : α → Hsig}
    {ψ : Hsig} {K : ℝ} (hv : Tendsto v F (𝓝 ψ)) (hb : ∀ᶠ m in F, ‖v m‖ ≤ K) :
    ‖ψ‖ ≤ K := le_of_tendsto hv.norm hb

/-- Deterministic continuation from an infinite set of bounded Galerkin grids (I6). -/
theorem deterministic_continuation (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ K : ℝ, 1 ≤ K → ∀ (J : ℕ) (φ : Hsig) (𝒩 : Set ℕ), 𝒩.Infinite →
      (∀ m ∈ 𝒩, ∀ j : ℤ, |j| ≤ J →
        ‖galSol p L (2 ^ m) (j * localTime c₀ (localExponent p) K) φ‖ ≤ K) →
      ∃ u w, IsStrongSol p L Set.univ
          (Set.Icc (-(J * localTime c₀ (localExponent p) K)) (J * localTime c₀ (localExponent p) K))
          0 φ u w ∧
        ∀ j : ℤ, |j| ≤ J → ‖u (j * localTime c₀ (localExponent p) K)‖ ≤ K ∧
          Tendsto (fun m ↦ galSol p L (2 ^ m) (j * localTime c₀ (localExponent p) K) φ)
            (atTop ⊓ 𝓟 𝒩) (𝓝 (u (j * localTime c₀ (localExponent p) K))) := by
  obtain ⟨c₀, hc₀, hstep⟩ := exists_step_aux p hp3 hp5 L hL
  refine ⟨c₀, hc₀, fun K hK J φ 𝒩 hN hb ↦ ?_⟩
  let δ := localTime c₀ (localExponent p) K
  have hδ : 0 < δ := localTime_pos_aux hc₀ (by linarith only [hK])
  let F : Filter ℕ := atTop ⊓ 𝓟 𝒩
  have hne : F.NeBot := by
    change (atTop ⊓ 𝓟 𝒩).NeBot
    rw [← Nat.cofinite_eq_atTop]
    exact hN.cofinite_inf_principal_neBot
  have hmem : ∀ᶠ m in F, m ∈ 𝒩 := eventually_inf_principal.mpr
    (Filter.Eventually.of_forall fun _ hm ↦ hm)
  have hzero : ∀ m : ℕ, galSol p L (2 ^ m) 0 φ = hproj L (2 ^ m) φ :=
    fun m ↦ (isStrongSol_galSol p hp3 hp5 L hL (2 ^ m) φ).apply_initial
  have hc0 : Tendsto (fun m ↦ galSol p L (2 ^ m) 0 φ) F (𝓝 φ) := by
    simp_rw [hzero]
    exact (tendsto_hproj L hL φ).mono_left inf_le_left
  have hb0 : ∀ m ∈ 𝒩, ‖galSol p L (2 ^ m) 0 φ‖ ≤ K := by
    intro m hm
    simpa only [Int.cast_zero, zero_mul] using hb m hm (0 : ℤ) (by simp only [abs_zero]; omega)
  have hφ : ‖φ‖ ≤ K := bound_of_limit_aux hc0 (hmem.mono fun m hm ↦ hb0 m hm)
  have hind : ∀ n : ℕ, n ≤ J → ∃ u w,
      IsStrongSol p L Set.univ (Set.Icc (-((n : ℝ) * δ)) ((n : ℝ) * δ)) 0 φ u w ∧
        ∀ i : ℤ, |i| ≤ n → ‖u (i * δ)‖ ≤ K ∧
          Tendsto (fun m ↦ galSol p L (2 ^ m) (i * δ) φ) F (𝓝 (u (i * δ))) := by
    intro n
    induction n with
    | zero =>
        intro _
        obtain ⟨u, w, hu, _⟩ := hstep K hK φ 𝒩 0 φ hφ hc0 hb0
        have ht : (0 : ℝ) ∈ Set.Icc 0 0 := ⟨le_rfl, le_rfl⟩
        have hsub : Set.Icc (0 : ℝ) 0 ⊆ Set.Icc (0 - δ) (0 + δ) := by
          intro t ht
          exact ⟨by linarith only [ht.1, hδ], by linarith only [ht.2, hδ]⟩
        have hu0 := hu.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc hsub ht
        rw [hu.apply_initial] at hu0
        refine ⟨u, w, ?_, fun i hi ↦ ?_⟩
        · simpa only [Nat.cast_zero, zero_mul, neg_zero] using hu0
        · have hi0 : i = 0 := by have hh := abs_le.mp hi; omega
          rw [hi0, Int.cast_zero, zero_mul, hu.apply_initial]
          exact ⟨hφ, hc0⟩
    | succ n ih =>
        intro hnj
        obtain ⟨u, w, hu, hg⟩ := ih (by omega)
        let r := (n : ℝ) * δ
        let r' := ((n + 1 : ℕ) : ℝ) * δ
        have hr : 0 ≤ r := mul_nonneg (Nat.cast_nonneg _) hδ.le
        have hre : r' = r + δ := by dsimp [r', r]; push_cast; ring
        have hrr : r ≤ r' := by rw [hre]; linarith only [hδ]
        have hgr : ‖u r‖ ≤ K ∧
            Tendsto (fun m ↦ galSol p L (2 ^ m) r φ) F (𝓝 (u r)) := by
          simpa only [Int.cast_natCast] using hg (n : ℤ)
            (by rw [abs_of_nonneg (Int.natCast_nonneg n)])
        have hgl : ‖u (-r)‖ ≤ K ∧
            Tendsto (fun m ↦ galSol p L (2 ^ m) (-r) φ) F (𝓝 (u (-r))) := by
          simpa only [Int.cast_neg, Int.cast_natCast, neg_mul] using hg (-(n : ℤ))
            (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)])
        have hbr : ∀ m ∈ 𝒩, ‖galSol p L (2 ^ m) r φ‖ ≤ K := by
          intro m hm
          simpa only [Int.cast_natCast] using hb m hm (n : ℤ)
            (by rw [abs_of_nonneg (Int.natCast_nonneg n)]; omega)
        have hbl : ∀ m ∈ 𝒩, ‖galSol p L (2 ^ m) (-r) φ‖ ≤ K := by
          intro m hm
          simpa only [Int.cast_neg, Int.cast_natCast, neg_mul] using hb m hm (-(n : ℤ))
            (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg n)]; omega)
        obtain ⟨ur, wr, hur, hcr⟩ := hstep K hK φ 𝒩 r (u r) hgr.1 hgr.2 hbr
        obtain ⟨ul, wl, hul, hcl⟩ := hstep K hK φ 𝒩 (-r) (u (-r)) hgl.1 hgl.2 hbl
        have hIr : Set.Icc r r' ⊆ Set.Icc (r - δ) (r + δ) := by
          intro t ht
          exact ⟨by linarith only [ht.1, hδ], by linarith only [ht.2, hre]⟩
        have hIl : Set.Icc (-r') (-r) ⊆ Set.Icc (-r - δ) (-r + δ) := by
          intro t ht
          exact ⟨by linarith only [ht.1, hre], by linarith only [ht.2, hδ]⟩
        have hur' := hur.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc hIr
          (show r ∈ Set.Icc r r' from ⟨le_rfl, hrr⟩)
        rw [hur.apply_initial] at hur'
        have hul' := hul.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc hIl
          (show -r ∈ Set.Icc (-r') (-r) from ⟨neg_le_neg hrr, le_rfl⟩)
        rw [hul.apply_initial] at hul'
        obtain ⟨U, W, hU, he, her, hel⟩ := glue_three_aux hp3 hp5 hL (-r') (-r) r r'
          (neg_le_neg hrr) (by linarith only [hr]) hrr 0 φ u ur ul w wr wl hu hur' hul'
        have hcr' := hcr r' (hIr ⟨hrr, le_rfl⟩)
        have hcl' := hcl (-r') (hIl ⟨le_rfl, neg_le_neg hrr⟩)
        have hbr' : ∀ m ∈ 𝒩, ‖galSol p L (2 ^ m) r' φ‖ ≤ K := by
          intro m hm
          simpa only [Int.cast_natCast] using hb m hm ((n + 1 : ℕ) : ℤ)
            (by rw [abs_of_nonneg (Int.natCast_nonneg (n + 1))]; omega)
        have hbl' : ∀ m ∈ 𝒩, ‖galSol p L (2 ^ m) (-r') φ‖ ≤ K := by
          intro m hm
          simpa only [Int.cast_neg, Int.cast_natCast, neg_mul] using
            hb m hm (-((n + 1 : ℕ) : ℤ))
              (by rw [abs_neg, abs_of_nonneg (Int.natCast_nonneg (n + 1))]; omega)
        have hnr : ‖ur r'‖ ≤ K := bound_of_limit_aux hcr' (hmem.mono fun m hm ↦ hbr' m hm)
        have hnl : ‖ul (-r')‖ ≤ K := bound_of_limit_aux hcl' (hmem.mono fun m hm ↦ hbl' m hm)
        refine ⟨U, W, hU, fun i hi ↦ ?_⟩
        by_cases hiold : |i| ≤ n
        · have hlo : -(n : ℝ) ≤ (i : ℝ) := by exact_mod_cast (abs_le.mp hiold).1
          have hhi : (i : ℝ) ≤ n := by exact_mod_cast (abs_le.mp hiold).2
          have ht : (i : ℝ) * δ ∈ Set.Icc (-r) r :=
            ⟨by simpa only [neg_mul] using mul_le_mul_of_nonneg_right hlo hδ.le,
              mul_le_mul_of_nonneg_right hhi hδ.le⟩
          rw [he ht]
          exact hg i hiold
        · have hicase : i = ((n + 1 : ℕ) : ℤ) ∨ i = -((n + 1 : ℕ) : ℤ) := by
            have hhi := abs_le.mp hi
            have hh : ¬ (-(n : ℤ) ≤ i ∧ i ≤ n) := fun h ↦ hiold (abs_le.mpr h)
            omega
          rcases hicase with hir | hil
          · subst i
            change ‖U r'‖ ≤ K ∧ Tendsto (fun m ↦ galSol p L (2 ^ m) r' φ) F (𝓝 (U r'))
            rw [her ⟨hrr, le_rfl⟩]
            exact ⟨hnr, hcr'⟩
          · subst i
            simp only [Int.cast_neg, Int.cast_natCast, neg_mul]
            change ‖U (-r')‖ ≤ K ∧
              Tendsto (fun m ↦ galSol p L (2 ^ m) (-r') φ) F (𝓝 (U (-r')))
            rw [hel ⟨le_rfl, neg_le_neg hrr⟩]
            exact ⟨hnl, hcl'⟩
  exact hind J le_rfl

end InfiniteVolume.Periodic

end
