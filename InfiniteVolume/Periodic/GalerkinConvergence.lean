module

public import InfiniteVolume.Periodic.Stability

import Mathlib.Order.Interval.Set.Basic

/-!
# Deterministic convergence of the Galerkin solutions

The global convergence argument iterates local stability on a finite time grid.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace InfiniteVolume.Periodic

private theorem point_le_yNorm_galerkin_aux {a b : ℝ} (u : ℝ → Hsig)
    (w : ℝ → ℝ →ᵇ ℂ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    ‖u t‖ₑ ≤ yNorm (Set.Icc a b) u w := by
  apply le_add_right
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

private theorem yNorm_eq_galerkin_aux {L : ℝ} {I : Set ℝ} {u : ℝ → Hsig}
    {w z : ℝ → ℝ →ᵇ ℂ} (hL : 0 < L) (hw : IsYRep L I u w)
    (hz : IsYRep L I u z) : yNorm I u w = yNorm I u z := by
  have hae := hw.ae_eq hL hz
  unfold yNorm
  rw [eLpNorm_congr_ae hae]

private theorem yNorm_union_fixed_galerkin_aux {L a₁ b₁ a₂ b₂ : ℝ}
    {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (hL : 0 < L)
    (h1 : IsYRep L (Set.Icc a₁ b₁) u w) (h2 : IsYRep L (Set.Icc a₂ b₂) u w)
    (hUnion : IsYRep L (Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂) u w)
    (hne : (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂).Nonempty) :
    yNorm (Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂) u w ≤
      yNorm (Set.Icc a₁ b₁) u w + yNorm (Set.Icc a₂ b₂) u w := by
  obtain ⟨z, hz, hb⟩ := h1.union h2 hne
  have heq := yNorm_eq_galerkin_aux hL hUnion hz
  exact heq.trans_le hb

private abbrev StableAt_galerkin_aux (p L C c₀ : ℝ) : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∀ (m : ℕ) (t₀ a b : ℝ), t₀ ∈ Set.Icc a b →
    Set.Icc a b ⊆ Set.Icc (t₀ - localTime c₀ (localExponent p) K)
      (t₀ + localTime c₀ (localExponent p) K) →
    ∀ (u v : ℝ → Hsig) (w w' : ℝ → ℝ →ᵇ ℂ),
      IsStrongSol p L Set.univ (Set.Icc a b) t₀ (u t₀) u w →
      IsStrongSol p L ↑(modes L (2 ^ m)) (Set.Icc a b) t₀ (v t₀) v w' →
      ‖u t₀‖ ≤ K → ‖v t₀‖ ≤ K →
      yNorm (Set.Icc a b) u w ≤ ENNReal.ofReal (C * K) ∧
        yNorm (Set.Icc a b) v w' ≤ ENNReal.ofReal (C * K) ∧
        yNorm (Set.Icc a b) (u - v) (w - w') ≤ ENNReal.ofReal C *
          (‖u t₀ - v t₀‖ₑ + ∫⁻ s in Set.Icc a b,
            ‖nonlinH p L Set.univ (w s) -
              nonlinH p L ↑(modes L (2 ^ m)) (w s)‖ₑ)

private theorem local_galerkin_convergence_step_aux
    {p L T C c₀ K a b t₀ t₁ B : ℝ} {φ : Hsig} {u : ℝ → Hsig}
    {w : ℝ → ℝ →ᵇ ℂ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L)
    (_hT : 0 < T) (_hC : 0 < C) (_hc₀ : 0 < c₀) (hK : 1 ≤ K)
    (hstable : StableAt_galerkin_aux p L C c₀)
    (hwhole : Set.Icc a b ⊆ Set.Icc (-T) T) (hboundU : ∀ t ∈ Set.Icc (-T) T,
      ‖u t‖ ≤ B) (hB : B + 1 ≤ K) (hab : a ≤ b) (ht₀ : t₀ ∈ Set.Icc a b)
    (ht₁ : t₁ ∈ Set.Icc a b)
    (hwindow : Set.Icc a b ⊆ Set.Icc
      (t₀ - localTime c₀ (localExponent p) K)
      (t₀ + localTime c₀ (localExponent p) K))
    (hu : IsStrongSol p L Set.univ (Set.Icc (-T) T) 0 φ u w)
    (herr : Tendsto (fun m : ℕ ↦ ‖u t₀ - galSol p L (2 ^ m) t₀ φ‖ₑ)
      atTop (𝓝 0)) :
    Tendsto (fun m : ℕ ↦ yNorm (Set.Icc a b)
      (fun t ↦ u t - galSol p L (2 ^ m) t φ)
      (fun t ↦ w t - galRep p L (2 ^ m) t φ)) atTop (𝓝 0) ∧
    Tendsto (fun m : ℕ ↦ ‖u t₁ - galSol p L (2 ^ m) t₁ φ‖ₑ) atTop (𝓝 0) := by
  let err := fun m t ↦ ‖u t - galSol p L (2 ^ m) t φ‖ₑ
  let tail := fun m ↦ ∫⁻ s in Set.Icc a b,
    ‖nonlinH p L Set.univ (w s) -
      nonlinH p L ↑(modes L (2 ^ m)) (w s)‖ₑ
  let y := fun m ↦ yNorm (Set.Icc a b)
    (u - fun t ↦ galSol p L (2 ^ m) t φ)
    (w - fun t ↦ galRep p L (2 ^ m) t φ)
  have hrep : IsYRep L (Set.Icc a b) u w := by
    exact hu.2.1 a b hwhole
  have htail := tendsto_lintegral_nonlinH_sub_proj hp3 hp5 hL hab hrep
  have hsum : Tendsto (fun m ↦ err m t₀ + tail m) atTop (𝓝 0) := by
    apply ENNReal.tendsto_nhds_zero.2
    intro ε hε
    by_cases htop : ε = ⊤
    · filter_upwards [] with m
      simp only [htop, le_top]
    · have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
      filter_upwards [ENNReal.tendsto_nhds_zero.1 herr (ε / 2) hε2,
        ENNReal.tendsto_nhds_zero.1 htail (ε / 2) hε2] with m hm hm'
      calc
        _ ≤ ε / 2 + ε / 2 := add_le_add hm hm'
        _ = ε := ENNReal.add_halves ε
  have hright : Tendsto (fun m ↦ ENNReal.ofReal C * (err m t₀ + tail m))
      atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ≥0∞ ↦ ENNReal.ofReal C * x) :=
      ENNReal.continuous_const_mul ENNReal.ofReal_ne_top
    have hh := hcont.tendsto 0 |>.comp hsum
    change Tendsto (fun m ↦ ENNReal.ofReal C * (err m t₀ + tail m)) atTop
      (𝓝 (ENNReal.ofReal C * 0)) at hh
    simpa only [mul_zero] using hh
  have hboundY : ∀ᶠ m : ℕ in atTop, y m ≤ ENNReal.ofReal C * (err m t₀ + tail m) := by
    have hsmall : ∀ᶠ m : ℕ in atTop, err m t₀ < ENNReal.ofReal 1 :=
      herr.eventually (Iio_mem_nhds (by norm_num))
    filter_upwards [hsmall] with m hm
    have hgal := (isStrongSol_galSol p hp3 hp5 L hL (2 ^ m) φ).recenter
      hp3 hp5 hL Set.ordConnected_univ Set.ordConnected_Icc
      (Set.subset_univ (Set.Icc a b)) ht₀
    have huLoc := hu.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc
      hwhole ht₀
    have hnormGal : ‖galSol p L (2 ^ m) t₀ φ‖ ≤ K := by
      have hdiffE : ‖galSol p L (2 ^ m) t₀ φ - u t₀‖ₑ < ENNReal.ofReal 1 := by
        simpa only [err, enorm_sub_rev] using hm
      have hdiffE' : ENNReal.ofReal ‖galSol p L (2 ^ m) t₀ φ - u t₀‖ <
          ENNReal.ofReal 1 := by
        simpa only [ofReal_norm] using hdiffE
      have hdiff : ‖galSol p L (2 ^ m) t₀ φ - u t₀‖ < 1 :=
        (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hdiffE'
      calc
        _ = ‖(galSol p L (2 ^ m) t₀ φ - u t₀) + u t₀‖ := by congr 1; abel
        _ ≤ ‖galSol p L (2 ^ m) t₀ φ - u t₀‖ + ‖u t₀‖ := norm_add_le _ _
        _ ≤ 1 + B := add_le_add hdiff.le (hboundU t₀ (hwhole ht₀))
        _ ≤ K := by linarith
    have hnormU : ‖u t₀‖ ≤ K := (hboundU t₀ (hwhole ht₀)).trans (by linarith)
    have hlocal := hstable K hK m t₀ a b ht₀ hwindow u
      (galSol p L (2 ^ m) · φ) w (galRep p L (2 ^ m) · φ) huLoc hgal
      hnormU hnormGal
    simpa only [y, err, tail] using hlocal.2.2
  have hy : Tendsto y atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
      (Eventually.of_forall fun _ ↦ zero_le) hboundY
  have hpoint (m : ℕ) : err m t₁ ≤ y m := by
    have hU : u - (fun t ↦ galSol p L (2 ^ m) t φ) =
        (fun t ↦ u t - galSol p L (2 ^ m) t φ) := by
      funext t
      rfl
    have hW : w - (fun t ↦ galRep p L (2 ^ m) t φ) =
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
      funext t
      rfl
    have hh := point_le_yNorm_galerkin_aux
      (fun t ↦ u t - galSol p L (2 ^ m) t φ)
      (fun t ↦ w t - galRep p L (2 ^ m) t φ) ht₁
    rw [← hU, ← hW] at hh
    simpa only [err, y] using hh
  have herrEnd : Tendsto (fun m ↦ err m t₁) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hy
      (Eventually.of_forall fun _ ↦ zero_le)
    exact Eventually.of_forall hpoint
  have heqY : y = fun m ↦ yNorm (Set.Icc a b)
      (fun t ↦ u t - galSol p L (2 ^ m) t φ)
      (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
    funext m
    have hU : u - (fun t ↦ galSol p L (2 ^ m) t φ) =
        (fun t ↦ u t - galSol p L (2 ^ m) t φ) := by
      funext t
      rfl
    have hW : w - (fun t ↦ galRep p L (2 ^ m) t φ) =
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
      funext t
      rfl
    dsimp [y]
    rw [hU, hW]
  exact ⟨by simpa only [heqY] using hy,
    by simpa only [err] using herrEnd⟩

private lemma memℓp_finite_galerkin_aux (S : Finset ℤ) (f : ℤ → ℂ)
    (hf : ∀ k ∉ S, f k = 0) : Memℓp f 2 := by
  apply memℓp_gen
  have hs : Summable (fun k : ℤ ↦ ‖f k‖ ^ (2 : ℝ)) := by
    apply (hasSum_sum_of_ne_finset_zero (s := S) ?_).summable
    intro k hk
    rw [hf k hk]
    simp
  simpa only [ENNReal.toReal_ofNat] using hs

private lemma hcoeff_ofGal_galerkin_aux (L N : ℝ) (a : GalSpace L N) (k : ℤ) :
    hcoeff L (ofGal L N a) k = galExt L N a k := by
  have hmem : Memℓp
      (fun j : ℤ ↦ ((jp ((j : ℝ) / L) ^ sigma : ℝ) : ℂ) * galExt L N a j) 2 := by
    apply memℓp_finite_galerkin_aux (modes L N)
    intro j hj
    simp [galExt, hj]
  exact hcoeff_ofCoeff L (galExt L N a) hmem k

private lemma ofGal_toGal_galerkin_aux (L N : ℝ) (φ : Hsig) :
    ofGal L N (toGal L N (hcoeff L φ)) = hproj L N φ := by
  apply hsig_ext L
  intro k
  rw [hcoeff_ofGal_galerkin_aux, hcoeff_hproj]
  by_cases hk : k ∈ modes L N
  · simp [toGal, galExt, hk]
  · simp [galExt, hk]

private lemma galSol_initial_galerkin_aux (p L N : ℝ) (hp3 : 3 ≤ p) (hL : 0 < L)
    (φ : Hsig) : galSol p L N 0 φ = hproj L N φ := by
  have h0 := (galFlow_spec p hp3 L hL N (toGal L N (hcoeff L φ))).1
  calc
    galSol p L N 0 φ = ofGal L N (galFlow p L N 0 (toGal L N (hcoeff L φ))) := rfl
    _ = ofGal L N (toGal L N (hcoeff L φ)) := by rw [h0]
    _ = hproj L N φ := ofGal_toGal_galerkin_aux L N φ

private def galPositiveGrid_aux (δ T : ℝ) (j : ℕ) : ℝ := min ((j : ℝ) * δ) T

private lemma galPositiveGrid_start_aux {δ T : ℝ} (hT : 0 < T) :
    galPositiveGrid_aux δ T 0 = 0 := by
  simp only [galPositiveGrid_aux, Nat.cast_zero, zero_mul, min_eq_left hT.le]

private lemma galPositiveGrid_le_aux {δ T : ℝ} (hδ : 0 < δ) (j : ℕ) :
    galPositiveGrid_aux δ T j ≤ galPositiveGrid_aux δ T (j + 1) := by
  apply min_le_min_right T
  apply mul_le_mul_of_nonneg_right _ hδ.le
  rw [Nat.cast_succ]
  linarith

private lemma galPositiveGrid_step_aux {δ T : ℝ} (hδ : 0 < δ) (_hT : 0 < T) (j : ℕ) :
    galPositiveGrid_aux δ T (j + 1) - galPositiveGrid_aux δ T j ≤ δ := by
  by_cases hj : (j : ℝ) * δ ≤ T
  · have hj' : galPositiveGrid_aux δ T j = (j : ℝ) * δ :=
      min_eq_left hj
    have hnext : galPositiveGrid_aux δ T (j + 1) ≤ ((j : ℝ) + 1) * δ := by
      dsimp [galPositiveGrid_aux]
      rw [Nat.cast_add, Nat.cast_one]
      exact min_le_left _ _
    rw [galPositiveGrid_aux, hj']
    dsimp [galPositiveGrid_aux] at hnext ⊢
    rw [Nat.cast_add, Nat.cast_one] at hnext ⊢
    nlinarith [hnext]
  · have hj' : T < (j : ℝ) * δ := lt_of_not_ge hj
    have hjnext : T ≤ ((j : ℝ) + 1) * δ := by nlinarith [hj', hδ]
    dsimp [galPositiveGrid_aux]
    rw [Nat.cast_add, Nat.cast_one, min_eq_right hjnext, min_eq_right hj'.le]
    simpa only [sub_self] using hδ.le

private lemma galPositiveGrid_mem_aux {δ T : ℝ} (hδ : 0 < δ) (hT : 0 < T)
    (j : ℕ) : galPositiveGrid_aux δ T j ∈ Set.Icc 0 T := by
  constructor
  · exact le_min (by positivity) hT.le
  · exact min_le_right _ _

private lemma galPositiveGrid_end_aux {δ T : ℝ} {n : ℕ} (hTn : T ≤ (n : ℝ) * δ) :
    galPositiveGrid_aux δ T n = T := by
  exact min_eq_right hTn

private theorem tendsto_add_zero_galerkin_aux {f g : ℕ → ℝ≥0∞}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun m ↦ f m + g m) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.2
  intro ε hε
  by_cases htop : ε = ⊤
  · filter_upwards [] with m
    simp only [htop, le_top]
  · have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hf (ε / 2) hε2,
      ENNReal.tendsto_nhds_zero.1 hg (ε / 2) hε2] with m hm hm'
    calc
      _ ≤ ε / 2 + ε / 2 := add_le_add hm hm'
      _ = ε := ENNReal.add_halves ε

private theorem yNorm_neg_galerkin_aux (I : Set ℝ) (u : ℝ → Hsig)
    (w : ℝ → ℝ →ᵇ ℂ) : yNorm I (-u) (-w) = yNorm I u w := by
  unfold yNorm
  simp only [Pi.neg_apply, enorm_neg, eLpNorm_neg]

/-- Lemma 5.8: deterministic convergence of the Galerkin solutions in `Y([-T,T])`. -/
theorem tendsto_yNorm_galSol (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L)
    (T : ℝ) (hT : 0 < T) (φ : Hsig) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ)
    (hu : IsStrongSol p L Set.univ (Set.Icc (-T) T) 0 φ u w) :
    Tendsto (fun m : ℕ ↦ yNorm (Set.Icc (-T) T)
      (fun t ↦ galSol p L (2 ^ m) t φ - u t)
      (fun t ↦ galRep p L (2 ^ m) t φ - w t)) atTop (𝓝 0) := by
  obtain ⟨C, c₀, hC, hc₀, hstable⟩ := stability p hp3 hp5 L hL
  have hcontU : ContinuousOn u (Set.Icc (-T) T) :=
    (hu.2.1 (-T) T Set.Subset.rfl).1
  obtain ⟨B, hboundU⟩ := isCompact_Icc.exists_bound_of_continuousOn hcontU
  let K := 2 + max 0 B
  have hK : 1 ≤ K := by dsimp [K]; linarith [le_max_left (0 : ℝ) B]
  have hBK : B + 1 ≤ K := by dsimp [K]; linarith [le_max_right (0 : ℝ) B]
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let δ := localTime c₀ (localExponent p) K
  have hδ : 0 < δ := by
    dsimp [δ, localTime]
    apply lt_min one_pos
    exact mul_pos hc₀ (Real.rpow_pos_of_pos hK0 _)
  obtain ⟨n, hn⟩ := exists_nat_gt (T / δ)
  have hTn : T ≤ (n : ℝ) * δ := by
    have hh := (div_lt_iff₀ hδ).mp hn
    exact hh.le
  let τ := galPositiveGrid_aux δ T
  let epos := fun m j ↦ ‖u (τ j) - galSol p L (2 ^ m) (τ j) φ‖ₑ
  let eneg := fun m j ↦ ‖u (-τ j) - galSol p L (2 ^ m) (-τ j) φ‖ₑ
  let ypos := fun m j ↦ yNorm (Set.Icc (τ j) (τ (j + 1)))
    (fun t ↦ u t - galSol p L (2 ^ m) t φ)
    (fun t ↦ w t - galRep p L (2 ^ m) t φ)
  let yneg := fun m j ↦ yNorm (Set.Icc (-τ (j + 1)) (-τ j))
    (fun t ↦ u t - galSol p L (2 ^ m) t φ)
    (fun t ↦ w t - galRep p L (2 ^ m) t φ)
  let ppartial := fun j ↦ Set.Icc 0 (τ j)
  let npartial := fun j ↦ Set.Icc (-τ j) 0
  let yglobal := fun m ↦ yNorm (Set.Icc (-T) T)
    (fun t ↦ galSol p L (2 ^ m) t φ - u t)
    (fun t ↦ galRep p L (2 ^ m) t φ - w t)
  have hstart : Tendsto
      (fun m : ℕ ↦ ‖u 0 - galSol p L (2 ^ m) 0 φ‖ₑ) atTop (𝓝 0) := by
    simpa only [hu.apply_initial, galSol_initial_galerkin_aux p L _ hp3 hL φ,
      enorm_sub_rev, sub_self, enorm_zero] using
        (tendsto_hproj L hL φ).sub_const φ |>.enorm
  have hposstep (j : ℕ) (hj : j < n)
      (he : Tendsto (fun m ↦ epos m j) atTop (𝓝 0)) :
      Tendsto (fun m ↦ ypos m j) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ epos m (j + 1)) atTop (𝓝 0) := by
    have hmem := galPositiveGrid_mem_aux hδ hT
    have hmono : τ j ≤ τ (j + 1) := galPositiveGrid_le_aux hδ j
    have hstep := galPositiveGrid_step_aux hδ hT j
    have hab : τ j ≤ τ (j + 1) := hmono
    have ht₀ : τ j ∈ Set.Icc (τ j) (τ (j + 1)) := ⟨le_rfl, hmono⟩
    have ht₁ : τ (j + 1) ∈ Set.Icc (τ j) (τ (j + 1)) := ⟨hmono, le_rfl⟩
    have hwhole : Set.Icc (τ j) (τ (j + 1)) ⊆ Set.Icc (-T) T := by
      intro t ht
      constructor
      · exact le_trans (neg_nonpos.mpr hT.le) (le_trans (hmem j).1 ht.1)
      · exact le_trans ht.2 (hmem (j + 1)).2
    have hwindow : Set.Icc (τ j) (τ (j + 1)) ⊆
        Set.Icc (τ j - δ) (τ j + δ) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2, hstep]
    have hh := local_galerkin_convergence_step_aux hp3 hp5 hL hT hC hc₀ hK
      hstable hwhole hboundU hBK hab ht₀ ht₁ hwindow hu he
    simpa only [epos, ypos, τ, δ] using hh
  have hnegstep (j : ℕ) (hj : j < n)
      (he : Tendsto (fun m ↦ eneg m j) atTop (𝓝 0)) :
      Tendsto (fun m ↦ yneg m j) atTop (𝓝 0) ∧
        Tendsto (fun m ↦ eneg m (j + 1)) atTop (𝓝 0) := by
    have hmem := galPositiveGrid_mem_aux hδ hT
    have hmono : τ j ≤ τ (j + 1) := galPositiveGrid_le_aux hδ j
    have hstep := galPositiveGrid_step_aux hδ hT j
    have hab : -τ (j + 1) ≤ -τ j := neg_le_neg hmono
    have ht₀ : -τ j ∈ Set.Icc (-τ (j + 1)) (-τ j) := ⟨hab, le_rfl⟩
    have ht₁ : -τ (j + 1) ∈ Set.Icc (-τ (j + 1)) (-τ j) := ⟨le_rfl, hab⟩
    have hwhole : Set.Icc (-τ (j + 1)) (-τ j) ⊆ Set.Icc (-T) T := by
      intro t ht
      constructor
      · exact le_trans (neg_le_neg (hmem (j + 1)).2) ht.1
      · linarith [ht.2, (hmem j).1, hT]
    have hwindow : Set.Icc (-τ (j + 1)) (-τ j) ⊆
        Set.Icc (-τ j - δ) (-τ j + δ) := by
      intro t ht
      constructor <;> linarith [ht.1, ht.2, hstep]
    have hh := local_galerkin_convergence_step_aux hp3 hp5 hL hT hC hc₀ hK
      hstable hwhole hboundU hBK hab ht₀ ht₁ hwindow hu he
    simpa only [eneg, yneg, τ, δ] using hh
  have hposerr : ∀ j, j ≤ n → Tendsto (fun m ↦ epos m j) atTop (𝓝 0) := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa only [epos, τ, galPositiveGrid_start_aux hT] using hstart
    | succ j ih =>
        intro hj
        have hjlt : j < n := by omega
        exact (hposstep j hjlt (ih (by omega))).2
  have hnegerr : ∀ j, j ≤ n → Tendsto (fun m ↦ eneg m j) atTop (𝓝 0) := by
    intro j
    induction j with
    | zero =>
        intro _
        simpa only [eneg, τ, galPositiveGrid_start_aux hT, neg_zero] using hstart
    | succ j ih =>
        intro hj
        have hjlt : j < n := by omega
        exact (hnegstep j hjlt (ih (by omega))).2
  have hposY (j : ℕ) (hj : j < n) : Tendsto (fun m ↦ ypos m j) atTop (𝓝 0) :=
    (hposstep j hj (hposerr j (Nat.le_of_lt hj))).1
  have hnegY (j : ℕ) (hj : j < n) : Tendsto (fun m ↦ yneg m j) atTop (𝓝 0) :=
    (hnegstep j hj (hnegerr j (Nat.le_of_lt hj))).1
  have hgal (m : ℕ) : IsStrongSol p L ↑(modes L (2 ^ m)) Set.univ 0
      (hproj L (2 ^ m) φ) (fun t ↦ galSol p L (2 ^ m) t φ)
      (fun t ↦ galRep p L (2 ^ m) t φ) := isStrongSol_galSol p hp3 hp5 L hL (2 ^ m) φ
  have hglobalRep (m : ℕ) : IsYRep L (Set.Icc (-T) T)
      (fun t ↦ u t - galSol p L (2 ^ m) t φ)
      (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
    exact (hu.2.1 (-T) T Set.Subset.rfl).sub
      ((hgal m).2.1 (-T) T (Set.subset_univ (Set.Icc (-T) T)))
  have hposSubset (j : ℕ) : ppartial j ⊆ Set.Icc (-T) T := by
    intro t ht
    have hm := galPositiveGrid_mem_aux hδ hT j
    change 0 ≤ t ∧ t ≤ τ j at ht
    constructor
    · linarith [hT]
    · exact le_trans ht.2 hm.2
  have hnegSubset (j : ℕ) : npartial j ⊆ Set.Icc (-T) T := by
    intro t ht
    have hm := galPositiveGrid_mem_aux hδ hT j
    change -τ j ≤ t ∧ t ≤ 0 at ht
    constructor
    · have hneg : -T ≤ -τ j := neg_le_neg hm.2
      exact le_trans hneg ht.1
    · linarith [hT]
  have hposUnion (j : ℕ) : ppartial j ∪ Set.Icc (τ j) (τ (j + 1)) =
      ppartial (j + 1) := by
    dsimp [ppartial]
    exact Set.Icc_union_Icc_eq_Icc (by exact (galPositiveGrid_mem_aux hδ hT j).1)
      (galPositiveGrid_le_aux hδ j)
  have hnegUnion (j : ℕ) : Set.Icc (-τ (j + 1)) (-τ j) ∪ npartial j =
      npartial (j + 1) := by
    dsimp [npartial]
    exact Set.Icc_union_Icc_eq_Icc (neg_le_neg (galPositiveGrid_le_aux hδ j))
      (by have := (galPositiveGrid_mem_aux hδ hT j).1; linarith)
  have hposAcc : ∀ j, j ≤ n → ∀ m,
      yNorm (ppartial j) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) ≤
        epos m 0 + ∑ i ∈ Finset.range j, ypos m i := by
    intro j
    induction j with
    | zero =>
        intro _ m
        simp only [ppartial, τ, galPositiveGrid_start_aux hT,
          yNorm_Icc_self, epos, Finset.sum_range_zero, add_zero]
        exact le_rfl
    | succ j ih =>
        intro hj m
        have hjlt : j < n := by omega
        have hEq := hposUnion j
        have hrepj := (hglobalRep m).mono (hposSubset j)
        have hlocalSubset : Set.Icc (τ j) (τ (j + 1)) ⊆ Set.Icc (-T) T := by
          intro t ht
          have hwhole := (galPositiveGrid_mem_aux hδ hT j).1
          have hwhole' := (galPositiveGrid_mem_aux hδ hT (j + 1)).2
          constructor
          · linarith [ht.1, hwhole, hT]
          · exact le_trans ht.2 hwhole'
        have hreplocal := (hglobalRep m).mono hlocalSubset
        have hrepnext := (hglobalRep m).mono (hposSubset (j + 1))
        have hrepUnion : IsYRep L (ppartial j ∪ Set.Icc (τ j) (τ (j + 1)))
            (fun t ↦ u t - galSol p L (2 ^ m) t φ)
            (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
          rw [hEq]
          exact hrepnext
        have hne : (ppartial j ∩ Set.Icc (τ j) (τ (j + 1))).Nonempty := by
          refine ⟨τ j, ?_⟩
          constructor
          · exact ⟨(galPositiveGrid_mem_aux hδ hT j).1, le_rfl⟩
          · exact ⟨le_rfl, galPositiveGrid_le_aux hδ j⟩
        have hglue := yNorm_union_fixed_galerkin_aux hL hrepj hreplocal hrepUnion hne
        rw [hEq] at hglue
        calc
          _ ≤ yNorm (ppartial j) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
              (fun t ↦ w t - galRep p L (2 ^ m) t φ) + ypos m j := by
            simpa only [ypos] using hglue
          _ ≤ epos m 0 + (∑ i ∈ Finset.range j, ypos m i) + ypos m j :=
            add_le_add (ih (by omega) m) le_rfl
          _ = epos m 0 + ∑ i ∈ Finset.range (j + 1), ypos m i := by
            rw [Finset.sum_range_succ]
            ac_rfl
  have hnegAcc : ∀ j, j ≤ n → ∀ m,
      yNorm (npartial j) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) ≤
        eneg m 0 + ∑ i ∈ Finset.range j, yneg m i := by
    intro j
    induction j with
    | zero =>
        intro _ m
        simp only [npartial, τ, galPositiveGrid_start_aux hT, neg_zero,
          yNorm_Icc_self, eneg, Finset.sum_range_zero, add_zero]
        exact le_rfl
    | succ j ih =>
        intro hj m
        have hEq := hnegUnion j
        have hrepj := (hglobalRep m).mono (hnegSubset j)
        have hlocalSubset : Set.Icc (-τ (j + 1)) (-τ j) ⊆ Set.Icc (-T) T := by
          intro t ht
          have hwhole := (galPositiveGrid_mem_aux hδ hT j).1
          have hwhole' := (galPositiveGrid_mem_aux hδ hT (j + 1)).2
          constructor
          · exact le_trans (neg_le_neg hwhole') ht.1
          · linarith [ht.2, hwhole, hT]
        have hreplocal := (hglobalRep m).mono hlocalSubset
        have hrepnext := (hglobalRep m).mono (hnegSubset (j + 1))
        have hrepUnion : IsYRep L (Set.Icc (-τ (j + 1)) (-τ j) ∪ npartial j)
            (fun t ↦ u t - galSol p L (2 ^ m) t φ)
            (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
          rw [hEq]
          exact hrepnext
        have hne : (Set.Icc (-τ (j + 1)) (-τ j) ∩ npartial j).Nonempty := by
          refine ⟨-τ j, ?_⟩
          constructor
          · exact ⟨neg_le_neg (galPositiveGrid_le_aux hδ j), le_rfl⟩
          · exact ⟨le_rfl, by have := (galPositiveGrid_mem_aux hδ hT j).1; linarith⟩
        have hglue := yNorm_union_fixed_galerkin_aux hL hreplocal hrepj hrepUnion hne
        rw [hEq] at hglue
        calc
          _ ≤ yneg m j + yNorm (npartial j) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
              (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
            simpa only [yneg, add_comm] using hglue
          _ ≤ yneg m j + (eneg m 0 + ∑ i ∈ Finset.range j, yneg m i) :=
            add_le_add le_rfl (ih (by omega) m)
          _ = eneg m 0 + ∑ i ∈ Finset.range (j + 1), yneg m i := by
            rw [Finset.sum_range_succ]
            ac_rfl
  have hposSum : ∀ k, k ≤ n → Tendsto
      (fun m ↦ ∑ j ∈ Finset.range k, ypos m j) atTop (𝓝 0) := by
    intro k hk
    induction k with
    | zero =>
        simpa only [Finset.sum_range_zero, Finset.sum_empty] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))
    | succ k ih =>
        have hlocal := hposY k (by omega)
        simpa only [Finset.sum_range_succ, zero_add] using (ih (by omega)).add hlocal
  have hnegSum : ∀ k, k ≤ n → Tendsto
      (fun m ↦ ∑ j ∈ Finset.range k, yneg m j) atTop (𝓝 0) := by
    intro k hk
    induction k with
    | zero =>
        simpa only [Finset.sum_range_zero, Finset.sum_empty] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (𝓝 0))
    | succ k ih =>
        have hlocal := hnegY k (by omega)
        simpa only [Finset.sum_range_succ, zero_add] using (ih (by omega)).add hlocal
  have hposTotal := tendsto_add_zero_galerkin_aux
    (hposerr 0 (Nat.zero_le n)) (hposSum n le_rfl)
  have hnegTotal := tendsto_add_zero_galerkin_aux
    (hnegerr 0 (Nat.zero_le n)) (hnegSum n le_rfl)
  have hposLimit : Tendsto
      (fun m ↦ yNorm (ppartial n) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hposTotal
    · exact fun _ ↦ zero_le
    · exact fun m ↦ hposAcc n le_rfl m
  have hnegLimit : Tendsto
      (fun m ↦ yNorm (npartial n) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ)) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnegTotal
    · exact fun _ ↦ zero_le
    · exact fun m ↦ hnegAcc n le_rfl m
  have hwholeEq : npartial n ∪ ppartial n = Set.Icc (-T) T := by
    change Set.Icc (-galPositiveGrid_aux δ T n) 0 ∪
      Set.Icc 0 (galPositiveGrid_aux δ T n) = Set.Icc (-T) T
    rw [galPositiveGrid_end_aux hTn]
    exact Set.Icc_union_Icc_eq_Icc (by linarith) hT.le
  have hglobalBound (m : ℕ) : yglobal m ≤
      yNorm (npartial n) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) +
      yNorm (ppartial n) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
    have hrepN := (hglobalRep m).mono (hnegSubset n)
    have hrepP := (hglobalRep m).mono (hposSubset n)
    have hrepU : IsYRep L (npartial n ∪ ppartial n)
        (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
      rw [hwholeEq]
      exact hglobalRep m
    have hne : (npartial n ∩ ppartial n).Nonempty := by
      refine ⟨0, ?_⟩
      constructor
      · have hm := (galPositiveGrid_mem_aux hδ hT n).1
        exact ⟨by linarith, le_rfl⟩
      · have hm := (galPositiveGrid_mem_aux hδ hT n).1
        exact ⟨le_rfl, hm⟩
    have hbound := yNorm_union_fixed_galerkin_aux hL hrepN hrepP hrepU hne
    have hnegEq : yglobal m = yNorm (Set.Icc (-T) T)
        (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
      have huEq : (fun t ↦ galSol p L (2 ^ m) t φ - u t) =
          -(fun t ↦ u t - galSol p L (2 ^ m) t φ) := by
        funext t
        simp only [Pi.neg_apply]
        abel
      have hwEq : (fun t ↦ galRep p L (2 ^ m) t φ - w t) =
          -(fun t ↦ w t - galRep p L (2 ^ m) t φ) := by
        funext t
        simp only [Pi.neg_apply]
        abel
      change yNorm (Set.Icc (-T) T) (fun t ↦ galSol p L (2 ^ m) t φ - u t)
        (fun t ↦ galRep p L (2 ^ m) t φ - w t) = _
      rw [huEq, hwEq]
      exact yNorm_neg_galerkin_aux _ _ _
    rw [hwholeEq] at hbound
    rw [hnegEq]
    exact hbound
  have hright : Tendsto (fun m ↦
      yNorm (npartial n) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ) +
      yNorm (ppartial n) (fun t ↦ u t - galSol p L (2 ^ m) t φ)
        (fun t ↦ w t - galRep p L (2 ^ m) t φ)) atTop (𝓝 0) :=
    tendsto_add_zero_galerkin_aux hnegLimit hposLimit
  have hglobal : Tendsto yglobal atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hright
      (Eventually.of_forall fun _ ↦ zero_le)
      (Eventually.of_forall hglobalBound)
  simpa only [yglobal] using hglobal

end InfiniteVolume.Periodic

end

