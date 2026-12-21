module

public import InfiniteVolume.Stochastic.Langevin.Hamiltonian
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# The pathwise Langevin equation

The definitions are followed by existence, uniqueness, a priori bounds, and continuity
for the pathwise Langevin equation, using smooth cutoffs on finite time intervals (§7 of
`docs/notes/stochastic-heat-langevin.md`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- (7.1): `q(t) = q₀ + w(t) - ∫_0^t ∇U(q(s)) ds` for `t ≥ 0`, clamped for `t < 0`. -/
def IsLangevinSol (U : E → ℝ) (q₀ : E) (w q : C(ℝ, E)) : Prop :=
  (∀ t, q t = q (max t 0)) ∧ ∀ t, 0 ≤ t → q t = q₀ + w t - ∫ s in (0 : ℝ)..t, gradient U (q s)

/-- The pathwise solution map `Lan_U` (Lemma S7.6; junk `0` if there is no unique solution). -/
def langevinSol (U : E → ℝ) (q₀ : E) (w : C(ℝ, E)) : C(ℝ, E) := by
  classical
  exact if h : ∃! q, IsLangevinSol U q₀ w q then h.exists.choose else 0

end

end InfiniteVolume.Stochastic

public section

open Metric
open InnerProductSpace

namespace InfiniteVolume.Stochastic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem gradient_contDiff_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) : ContDiff ℝ 1 (gradient U) := by
  change ContDiff ℝ 1 ((toDual ℝ E).symm ∘ fun q => fderiv ℝ U q)
  exact (toDual ℝ E).symm.contDiff.comp
    (hU.contDiff.fderiv_right (by norm_num))

private theorem cutoff_inner_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (y w : E) (a : ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    2 * ⟪y, -a • gradient U (y + w)⟫_ℝ ≤
      (2 * KU + 1) * ‖y‖ ^ 2 + ‖gradient U w‖ ^ 2 := by
  have hm := hU.monotone.2 (y + w) w
  rw [add_sub_cancel_right, real_inner_comm] at hm
  have hc := real_inner_le_norm y (-gradient U w)
  rw [inner_neg_right, norm_neg] at hc
  have hK := hU.monotone.1
  have hd : ⟪y, -gradient U (y + w)⟫_ℝ ≤
      KU * ‖y‖ ^ 2 + ‖y‖ * ‖gradient U w‖ := by
    rw [inner_neg_right]
    rw [inner_sub_right] at hm
    nlinarith
  have hb0 : 0 ≤ KU * ‖y‖ ^ 2 + ‖y‖ * ‖gradient U w‖ := by
    positivity
  have hb : ⟪y, -a • gradient U (y + w)⟫_ℝ ≤
      KU * ‖y‖ ^ 2 + ‖y‖ * ‖gradient U w‖ := by
    rw [real_inner_smul_right, neg_mul]
    calc
      -(a * ⟪y, gradient U (y + w)⟫_ℝ) =
          a * ⟪y, -gradient U (y + w)⟫_ℝ := by rw [inner_neg_right]; ring
      _ ≤ a * (KU * ‖y‖ ^ 2 + ‖y‖ * ‖gradient U w‖) := mul_le_mul_of_nonneg_left hd ha0
      _ ≤ KU * ‖y‖ ^ 2 + ‖y‖ * ‖gradient U w‖ := mul_le_of_le_one_left hb0 ha1
  nlinarith [sq_nonneg (‖y‖ - ‖gradient U w‖)]

omit [FiniteDimensional ℝ E] in
private theorem square_bound_aux (y y' : ℝ → E) (q₀ : E) (T K B : ℝ)
    (hy0 : y 0 = q₀)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (y' t) (Icc 0 T) t)
    (hb : ∀ t ∈ Icc 0 T, 2 * ⟪y t, y' t⟫_ℝ ≤ K * ‖y t‖ ^ 2 + B) :
    ∀ t ∈ Icc 0 T, ‖y t‖ ^ 2 ≤ gronwallBound (‖q₀‖ ^ 2) K B t := by
  have hc : ContinuousOn (fun t => ‖y t‖ ^ 2) (Icc 0 T) :=
    (HasDerivWithinAt.continuousOn hy).norm.pow 2
  have hd : ∀ t ∈ Ico 0 T,
      HasDerivWithinAt (fun s => ‖y s‖ ^ 2) (2 * ⟪y t, y' t⟫_ℝ) (Ici t) t := by
    intro t ht
    exact ((hy t (Ico_subset_Icc_self ht)).norm_sq).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2)
        (Icc_subset_Icc ht.1 le_rfl))
  have hh := le_gronwallBound_of_liminf_deriv_right_le hc
    (fun t ht _ hr => (hd t ht).liminf_right_slope_le hr)
    (by rw [hy0]) (fun t ht => hb t (Ico_subset_Icc_self ht))
  simpa only [sub_zero] using hh

private theorem bounded_translated_aux (Y : E → E) (K : ℝ≥0)
    (hY : LipschitzWith K Y) (L : ℝ≥0) (hL : ∀ x, ‖Y x‖ ≤ L)
    (w : C(ℝ, E)) (q₀ : E) (T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → E, y 0 = q₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt y (Y (y t + w t)) (Icc 0 T) t := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let a : ℝ≥0 := ⟨L * T + 1, by positivity⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT.le⟩⟩
  have hp : IsPicardLindelof (fun t x => Y (x + w t)) t₀ q₀ a 0 L K := by
    refine ⟨fun t _ => ?_, fun x _ => ?_, fun t _ x _ => hL _, ?_⟩
    · apply LipschitzOnWith.of_dist_le_mul
      intro x _ y _
      simpa only [dist_add_right] using hY.dist_le_mul (x + w t) (y + w t)
    · exact (hY.continuous.comp (continuous_const.add w.continuous)).continuousOn
    · change (L : ℝ) * max (T - 0) (0 - 0) ≤ L * T + 1 - 0
      rw [sub_zero, sub_self, max_eq_left hT.le]
      linarith
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

private theorem finite_solution_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : E) (w : C(ℝ, E))
    (T : ℝ) (hT : 0 < T) :
    ∃ y : ℝ → E, y 0 = q₀ ∧ ∀ t ∈ Icc 0 T,
      HasDerivWithinAt y (-gradient U (y t + w t)) (Icc 0 T) t := by
  have hg := gradient_contDiff_aux U cU CU A m KU hU
  obtain ⟨W₀, hW₀⟩ := isCompact_Icc.exists_bound_of_continuousOn w.continuous.continuousOn
  obtain ⟨G₀, hG₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuous.comp w.continuous).continuousOn
  let W := max W₀ 0
  let G := max G₀ 0
  have hW : ∀ t ∈ Icc 0 T, ‖w t‖ ≤ W := fun t ht => (hW₀ t ht).trans (le_max_left _ _)
  have hG : ∀ t ∈ Icc 0 T, ‖gradient U (w t)‖ ≤ G :=
    fun t ht => (hG₀ t ht).trans (le_max_left _ _)
  let D := 2 * KU + 1
  let b := Real.sqrt |gronwallBound (‖q₀‖ ^ 2) D (G ^ 2) T|
  let η : ContDiffBump (0 : E) := ⟨b + W + 1, b + W + 2, by
    dsimp [b, W]
    positivity, by linarith⟩
  let Y := fun q => -η q • gradient U q
  have hd : ContDiff ℝ 1 Y := η.contDiff.neg.smul hg
  have hc : HasCompactSupport Y := η.hasCompactSupport.neg.smul_right
  obtain ⟨K, hK⟩ := hd.lipschitzWith_of_hasCompactSupport hc one_ne_zero
  obtain ⟨L₀, hL₀⟩ := hc.exists_bound_of_continuous hd.continuous
  let L : ℝ≥0 := ⟨max L₀ 0, le_max_right _ _⟩
  obtain ⟨y, hy0, hy⟩ := bounded_translated_aux Y K hK L
    (fun x => (hL₀ x).trans (le_max_left _ _)) w q₀ T hT
  have hsq : ∀ t ∈ Icc 0 T, ‖y t‖ ^ 2 ≤ gronwallBound (‖q₀‖ ^ 2) D (G ^ 2) t := by
    apply square_bound_aux y (fun t => Y (y t + w t)) q₀ T D (G ^ 2) hy0 hy
    intro t ht
    exact (cutoff_inner_aux U cU CU A m KU hU (y t) (w t) (η (y t + w t))
      η.nonneg η.le_one).trans (by
        dsimp [D]
        gcongr
        exact hG t ht)
  have hDb : 0 ≤ D := by dsimp [D]; linarith [hU.monotone.1]
  have hbound : ∀ t ∈ Icc 0 T, ‖y t‖ ≤ b := by
    intro t ht
    have hle := (hsq t ht).trans
      (gronwallBound_mono (sq_nonneg ‖q₀‖) (sq_nonneg G) hDb ht.2)
    have hsqb : b ^ 2 = |gronwallBound (‖q₀‖ ^ 2) D (G ^ 2) T| :=
      Real.sq_sqrt (abs_nonneg _)
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    nlinarith [le_abs_self (gronwallBound (‖q₀‖ ^ 2) D (G ^ 2) T), norm_nonneg (y t)]
  refine ⟨y, hy0, fun t ht => ?_⟩
  have hη : η (y t + w t) = 1 := η.one_of_mem_closedBall (by
    rw [mem_closedBall_zero_iff]
    exact (norm_add_le _ _).trans (by
      change ‖y t‖ + ‖w t‖ ≤ b + W + 1
      linarith [hbound t ht, hW t ht]))
  simpa only [Y, hη, neg_smul, one_smul] using hy t ht

private theorem finite_unique_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : E) (w : C(ℝ, E)) (T : ℝ)
    (y z : ℝ → E) (hy0 : y 0 = q₀) (hz0 : z 0 = q₀)
    (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (-gradient U (y t + w t)) (Icc 0 T) t)
    (hz : ∀ t ∈ Icc 0 T, HasDerivWithinAt z (-gradient U (z t + w t)) (Icc 0 T) t) :
    EqOn y z (Icc 0 T) := by
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt (fun s => y s - z s)
      (-gradient U (y t + w t) - -gradient U (z t + w t)) (Icc 0 T) t :=
    fun t ht => (hy t ht).sub (hz t ht)
  have hb := square_bound_aux (fun t => y t - z t)
    (fun t => -gradient U (y t + w t) - -gradient U (z t + w t)) 0 T (2 * KU) 0
    (by rw [hy0, hz0, sub_self]) hd (by
      intro t ht
      have hm := hU.monotone.2 (y t + w t) (z t + w t)
      rw [add_sub_add_right_eq_sub, real_inner_comm] at hm
      rw [inner_sub_right, inner_neg_right, inner_neg_right]
      rw [inner_sub_right] at hm
      simp only [add_zero]
      nlinarith)
  intro t ht
  have h := hb t ht
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    gronwallBound_ε0_δ0] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (y t - z t)]))

private theorem halfline_solution_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : E) (w : C(ℝ, E)) :
    ∃ y : ℝ → E, y 0 = q₀ ∧ ContinuousOn y (Ici 0) ∧
      ∀ t ∈ Ici 0, HasDerivWithinAt y (-gradient U (y t + w t)) (Ici 0) t := by
  choose β hβ0 hβ using fun s : ℝ =>
    finite_solution_aux U cU CU A m KU hU q₀ w (|s| + 1) (by positivity)
  let y := fun t => β t t
  have he : ∀ t, 0 ≤ t → y =ᶠ[𝓝[Ici 0] t] β t := by
    intro t ht
    have hn : ∀ᶠ s in 𝓝 t, s < |t| + 1 :=
      (isOpen_lt continuous_id continuous_const).mem_nhds (by dsimp; linarith [le_abs_self t])
    filter_upwards [self_mem_nhdsWithin,
      hn.filter_mono nhdsWithin_le_nhds] with s hs hsT
    have hs0 : 0 ≤ s := hs
    let R := min (|s| + 1) (|t| + 1)
    have hr : 0 < R := lt_min (by positivity) (by positivity)
    have hsub₁ : Icc 0 R ⊆ Icc 0 (|s| + 1) := Icc_subset_Icc_right (min_le_left _ _)
    have hsub₂ : Icc 0 R ⊆ Icc 0 (|t| + 1) := Icc_subset_Icc_right (min_le_right _ _)
    exact finite_unique_aux U cU CU A m KU hU q₀ w R (β s) (β t) (hβ0 s) (hβ0 t)
      (fun r hr => (hβ s r (hsub₁ hr)).mono hsub₁)
      (fun r hr => (hβ t r (hsub₂ hr)).mono hsub₂)
      ⟨hs0, le_min (by linarith [le_abs_self s]) hsT.le⟩
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt y (-gradient U (y t + w t)) (Ici 0) t := by
    intro t ht
    have htT : t < |t| + 1 := by linarith [le_abs_self t]
    have hmem : Icc 0 (|t| + 1) ∈ 𝓝[Ici 0] t := by
      rw [← Ici_inter_Iic]
      exact inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds htT))
    have hder := (hβ t t ⟨ht, htT.le⟩).mono_of_mem_nhdsWithin hmem
    have hyEq : y t = β t t := rfl
    rw [hyEq]
    exact hder.congr_of_eventuallyEq (he t ht) hyEq
  exact ⟨y, hβ0 0, HasDerivWithinAt.continuousOn hd, hd⟩

private theorem equation_derivative_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : E) (w q : C(ℝ, E))
    (hq : IsLangevinSol U q₀ w q) :
    q 0 - w 0 = q₀ ∧ ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun s => q s - w s) (-gradient U (q t)) (Ici 0) t := by
  have hg : Continuous (fun s => gradient U (q s)) :=
    (gradient_contDiff_aux U cU CU A m KU hU).continuous.comp q.continuous
  have he : ∀ s ∈ Ici (0 : ℝ), q s - w s = q₀ - ∫ r in (0 : ℝ)..s, gradient U (q r) := by
    intro s hs
    rw [hq.2 s hs]
    abel
  refine ⟨by simpa only [intervalIntegral.integral_same, sub_zero] using he 0 le_rfl, ?_⟩
  intro t ht
  have hd := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable 0 t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  exact (hd.const_sub q₀).hasDerivWithinAt.congr_of_mem he ht

/-- Lemma S7.6: global existence and uniqueness of (7.1). -/
theorem existsUnique_isLangevinSol (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : E) (w : C(ℝ, E)) :
    ∃! q, IsLangevinSol U q₀ w q := by
  obtain ⟨y, hy0, hyc, hy⟩ := halfline_solution_aux U cU CU A m KU hU q₀ w
  have hmax : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  have hymax : Continuous (fun t : ℝ => y (max t 0)) :=
    hyc.comp_continuous hmax (fun t => le_max_right t 0)
  let q : C(ℝ, E) := ⟨fun t => y (max t 0) + w (max t 0),
    hymax.add (w.continuous.comp hmax)⟩
  have hqeq : ∀ t, 0 ≤ t → q t = y t + w t := by
    intro t ht
    change y (max t 0) + w (max t 0) = _
    rw [max_eq_left ht]
  have hq : IsLangevinSol U q₀ w q := by
    refine ⟨fun t => ?_, fun t ht => ?_⟩
    · change y (max t 0) + w (max t 0) = y (max (max t 0) 0) + w (max (max t 0) 0)
      rw [max_assoc, max_self]
    · have hg : Continuous (fun s => gradient U (q s)) :=
        (gradient_contDiff_aux U cU CU A m KU hU).continuous.comp q.continuous
      have hftc : (∫ s in (0 : ℝ)..t, -gradient U (q s)) = y t - y 0 := by
        apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
          (hyc.mono (Icc_subset_Ici_self))
        · intro s hs
          rw [hqeq s hs.1.le]
          exact (hy s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        · exact hg.neg.intervalIntegrable 0 t
      rw [intervalIntegral.integral_neg, hy0] at hftc
      rw [hqeq t ht]
      rw [(sub_eq_iff_eq_add).mp hftc.symm]
      abel
  refine ⟨q, hq, fun p hp => ?_⟩
  obtain ⟨hp0, hpd⟩ := equation_derivative_aux U cU CU A m KU hU q₀ w p hp
  obtain ⟨hq0, hqd⟩ := equation_derivative_aux U cU CU A m KU hU q₀ w q hq
  have he : ∀ t, 0 ≤ t → p t = q t := by
    intro t ht
    have hd₁ : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r => p r - w r)
        (-gradient U ((p s - w s) + w s)) (Icc 0 t) s := by
      intro s hs
      simpa only [sub_add_cancel] using (hpd s hs.1).mono Icc_subset_Ici_self
    have hd₂ : ∀ s ∈ Icc 0 t, HasDerivWithinAt (fun r => q r - w r)
        (-gradient U ((q s - w s) + w s)) (Icc 0 t) s := by
      intro s hs
      simpa only [sub_add_cancel] using (hqd s hs.1).mono Icc_subset_Ici_self
    have hh := finite_unique_aux U cU CU A m KU hU q₀ w t
      (fun s => p s - w s) (fun s => q s - w s) hp0 hq0 hd₁ hd₂ ⟨ht, le_rfl⟩
    exact sub_left_injective hh
  ext t
  rw [hp.1 t, hq.1 t]
  exact he (max t 0) (le_max_right _ _)

theorem isLangevinSol_langevinSol (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : E) (w : C(ℝ, E)) :
    IsLangevinSol U q₀ w (langevinSol U q₀ w) := by
  have he := existsUnique_isLangevinSol U cU CU A m KU hU q₀ w
  rw [langevinSol, dite_eq_left he]
  exact he.exists.choose_spec

omit [FiniteDimensional ℝ E] in
private theorem inner_gronwall_aux (y y' : ℝ → E) (hyc : Continuous y) (K : ℝ)
    (hK : 0 ≤ K) (g : ℝ → ℝ) (hgc : Continuous g) (hg0 : ∀ s, 0 ≤ g s)
    (hy : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Ici 0) s)
    (hb : ∀ s ∈ Ici (0 : ℝ), ⟪y s, y' s⟫_ℝ ≤ K * ‖y s‖ ^ 2 + g s * ‖y s‖)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖y t‖ ≤ Real.exp (K * t) * ‖y 0‖ +
      ∫ s in (0 : ℝ)..t, Real.exp (K * (t - s)) * g s := by
  let J := fun x => ∫ s in (0 : ℝ)..x, Real.exp (-(K * s)) * g s
  have hc : Continuous (fun s => Real.exp (-(K * s)) * g s) := by fun_prop
  have hJ : ∀ x, HasDerivAt J (Real.exp (-(K * x)) * g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hreg : ∀ δ : ℝ, 0 < δ →
      ‖y t‖ ≤ Real.exp (K * t) * (Real.sqrt (‖y 0‖ ^ 2 + δ ^ 2) + J t) := by
    intro δ hδ
    let r := fun s => Real.sqrt (‖y s‖ ^ 2 + δ ^ 2)
    let B := fun s => Real.exp (K * s) * (r 0 + J s)
    have hrpos : ∀ s, 0 < r s := fun s => Real.sqrt_pos.2 (by positivity)
    have hrsq : ∀ s, r s ^ 2 = ‖y s‖ ^ 2 + δ ^ 2 := fun s =>
      Real.sq_sqrt (by positivity)
    have hyr : ∀ s, ‖y s‖ ≤ r s := by
      intro s
      nlinarith [hrsq s, hrpos s, norm_nonneg (y s), sq_nonneg δ]
    have hrd : ∀ s ∈ Ici (0 : ℝ),
        HasDerivWithinAt r (⟪y s, y' s⟫_ℝ / r s) (Ici 0) s := by
      intro s hs
      convert ((hy s hs).norm_sq.add_const (δ ^ 2)).sqrt (by positivity) using 1
      dsimp [r]
      field_simp
    have hBd : ∀ s, HasDerivAt B (K * B s + g s) s := by
      intro s
      have he : HasDerivAt (fun x : ℝ => Real.exp (K * x))
          (Real.exp (K * s) * K) s := by
        simpa only [mul_one, id_eq] using ((hasDerivAt_id s).const_mul K).exp
      convert he.mul ((hJ s).const_add (r 0)) using 1
      dsimp [B]
      have hexp : Real.exp (K * s) * Real.exp (-(K * s)) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [← mul_assoc (Real.exp (K * s)) (Real.exp (-(K * s))), hexp, one_mul]
      ring
    have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt (fun x => r x - B x)
        (⟪y s, y' s⟫_ℝ / r s - (K * B s + g s)) (Ici s) s := by
      intro s hs
      exact ((hrd s hs.1).mono (Ici_subset_Ici.mpr hs.1)).sub
        (hBd s).hasDerivWithinAt
    have hbound : ∀ s ∈ Ico 0 t,
        ⟪y s, y' s⟫_ℝ / r s - (K * B s + g s) ≤ K * (r s - B s) := by
      intro s hs
      have hi := hb s hs.1
      have hkr : K * ‖y s‖ ^ 2 ≤ K * r s ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith [hrsq s, sq_nonneg δ]) hK
      have hgr : g s * ‖y s‖ ≤ g s * r s := mul_le_mul_of_nonneg_left (hyr s) (hg0 s)
      have hh : ⟪y s, y' s⟫_ℝ / r s ≤ K * r s + g s := by
        apply (div_le_iff₀ (hrpos s)).2
        nlinarith
      linarith
    have hrc : Continuous r := by dsimp [r]; fun_prop
    have hhh := le_gronwallBound_of_liminf_deriv_right_le
      (hrc.sub (continuous_iff_continuousAt.mpr (fun s => (hBd s).continuousAt))).continuousOn
      (fun s hs _ h => (hd s hs).liminf_right_slope_le h)
      (δ := 0) (K := K) (ε := 0)
      (by simp [B, J])
      (by intro s hs; simpa only [add_zero, Pi.sub_apply] using hbound s hs) t ⟨ht, le_rfl⟩
    rw [gronwallBound_ε0_δ0] at hhh
    change r t - B t ≤ 0 at hhh
    exact (hyr t).trans (by change r t ≤ B t; linarith)
  have hlim : ‖y t‖ ≤ Real.exp (K * t) * (Real.sqrt (‖y 0‖ ^ 2 + (0 : ℝ) ^ 2) + J t) := by
    apply ContinuousWithinAt.closure_le (s := Ioi (0 : ℝ))
      (by rw [closure_Ioi]; exact le_rfl) continuousWithinAt_const
      (show ContinuousWithinAt (fun δ : ℝ =>
        Real.exp (K * t) * (Real.sqrt (‖y 0‖ ^ 2 + δ ^ 2) + J t)) (Ioi 0) 0 from
        (by fun_prop : Continuous (fun δ : ℝ =>
          Real.exp (K * t) * (Real.sqrt (‖y 0‖ ^ 2 + δ ^ 2) + J t))).continuousWithinAt)
    exact hreg
  simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero,
    Real.sqrt_sq (norm_nonneg _)] at hlim
  have hJt : Real.exp (K * t) * J t =
      ∫ s in (0 : ℝ)..t, Real.exp (K * (t - s)) * g s := by
    dsimp only [J]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    change Real.exp (K * t) * (Real.exp (-(K * s)) * g s) =
      Real.exp (K * (t - s)) * g s
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simpa only [mul_add, hJt] using hlim

/-- Lemma S7.6: the a priori bound `|q(t) - w(t)| ≤ e^{K_U t}|q₀| + ∫_0^t e^{K_U(t-s)}|∇U(w(s))|`
(for `w(0) = 0`). -/
theorem norm_langevinSol_sub_le (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ : E) (w : C(ℝ, E)) (hw : w 0 = 0) (t : ℝ)
    (ht : 0 ≤ t) :
    ‖langevinSol U q₀ w t - w t‖ ≤ Real.exp (KU * t) * ‖q₀‖ +
      ∫ s in (0 : ℝ)..t, Real.exp (KU * (t - s)) * ‖gradient U (w s)‖ := by
  let q := langevinSol U q₀ w
  have hq := isLangevinSol_langevinSol U cU CU A m KU hU q₀ w
  obtain ⟨hy0, hyd⟩ := equation_derivative_aux U cU CU A m KU hU q₀ w q hq
  have hi : ∀ s ∈ Ici (0 : ℝ), ⟪q s - w s, -gradient U (q s)⟫_ℝ ≤
      KU * ‖q s - w s‖ ^ 2 + ‖gradient U (w s)‖ * ‖q s - w s‖ := by
    intro s _
    have hm := hU.monotone.2 (q s) (w s)
    rw [real_inner_comm, inner_sub_right] at hm
    have hc := real_inner_le_norm (q s - w s) (-gradient U (w s))
    rw [inner_neg_right, norm_neg] at hc
    rw [inner_neg_right]
    nlinarith
  have hh := inner_gronwall_aux (fun s => q s - w s) (fun s => -gradient U (q s))
    (q.continuous.sub w.continuous) KU hU.monotone.1 (fun s => ‖gradient U (w s)‖)
    (((gradient_contDiff_aux U cU CU A m KU hU).continuous.comp w.continuous).norm)
    (fun s => norm_nonneg _) hyd hi t ht
  rw [hw, sub_zero] at hy0
  simpa only [hw, sub_zero, hy0] using hh

private theorem perturb_gradient_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (R δ : ℝ) (hR : 0 ≤ R)
    (_hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (q e : E) (hq : ‖q‖ ≤ R) (he : ‖e‖ ≤ δ) :
    ‖gradient U (q + e) - gradient U q‖ ≤ A * (2 + 2 * R) ^ (m - 1) * δ := by
  have hA := hU.lipschitz.1
  have hm := hU.lipschitz.2.1
  have hqe : ‖q + e‖ ≤ R + 1 := (norm_add_le _ _).trans (by linarith)
  have hp : (1 + ‖q + e‖ + ‖q‖) ^ (m - 1) ≤ (2 + 2 * R) ^ (m - 1) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  calc
    ‖gradient U (q + e) - gradient U q‖ ≤
        A * (1 + ‖q + e‖ + ‖q‖) ^ (m - 1) * ‖q + e - q‖ := hU.lipschitz.2.2 _ _
    _ ≤ A * (2 + 2 * R) ^ (m - 1) * δ := by
      rw [add_sub_cancel_left]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by linarith)) he
        (norm_nonneg e) (by positivity)

private theorem difference_inner_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q p w v : E) :
    ⟪(p - v) - (q - w), -gradient U p - -gradient U q⟫_ℝ ≤
      KU * ‖(p - v) - (q - w)‖ ^ 2 +
        ‖gradient U (q + (v - w)) - gradient U q‖ * ‖(p - v) - (q - w)‖ := by
  let d := (p - v) - (q - w)
  have hde : p - (q + (v - w)) = d := by dsimp [d]; abel
  have hm := hU.monotone.2 p (q + (v - w))
  rw [hde, real_inner_comm, inner_sub_right] at hm
  have hc := real_inner_le_norm d (-(gradient U (q + (v - w)) - gradient U q))
  rw [inner_neg_right, norm_neg, inner_sub_right] at hc
  change ⟪d, -gradient U p - -gradient U q⟫_ℝ ≤ _
  rw [inner_sub_right, inner_neg_right, inner_neg_right]
  dsimp only [d] at hm hc ⊢
  nlinarith

private theorem solution_square_difference_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (q₀ p₀ : E) (w v : C(ℝ, E))
    (q p : C(ℝ, E)) (hq : IsLangevinSol U q₀ w q) (hp : IsLangevinSol U p₀ v p)
    (T R δ : ℝ) (hR : 0 ≤ R) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hinit : ‖p₀ - q₀‖ ≤ δ) (hpath : ∀ t ∈ Icc 0 T, ‖v t - w t‖ ≤ δ)
    (hbound : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ R) :
    ∀ t ∈ Icc 0 T, ‖(p t - v t) - (q t - w t)‖ ^ 2 ≤
      gronwallBound (δ ^ 2) (2 * KU + 1) ((A * (2 + 2 * R) ^ (m - 1) * δ) ^ 2) t := by
  obtain ⟨hq0, hqd⟩ := equation_derivative_aux U cU CU A m KU hU q₀ w q hq
  obtain ⟨hp0, hpd⟩ := equation_derivative_aux U cU CU A m KU hU p₀ v p hp
  let d := fun t => (p t - v t) - (q t - w t)
  let F := A * (2 + 2 * R) ^ (m - 1) * δ
  have hF : 0 ≤ F := by dsimp [F]; have hA := hU.lipschitz.1; positivity
  have hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt d
      (-gradient U (p t) - -gradient U (q t)) (Icc 0 T) t :=
    fun t ht => ((hpd t ht.1).sub (hqd t ht.1)).mono Icc_subset_Ici_self
  have hdc : ContinuousOn (fun t => ‖d t‖ ^ 2) (Icc 0 T) :=
    (HasDerivWithinAt.continuousOn hd).norm.pow 2
  have hdr : ∀ t ∈ Ico 0 T, HasDerivWithinAt (fun s => ‖d s‖ ^ 2)
      (2 * ⟪d t, -gradient U (p t) - -gradient U (q t)⟫_ℝ) (Ici t) t := by
    intro t ht
    exact (hd t (Ico_subset_Icc_self ht)).norm_sq.mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc ht.1 le_rfl))
  have hb : ∀ t ∈ Ico 0 T, 2 * ⟪d t, -gradient U (p t) - -gradient U (q t)⟫_ℝ ≤
      (2 * KU + 1) * ‖d t‖ ^ 2 + F ^ 2 := by
    intro t ht
    have hpert := perturb_gradient_aux U cU CU A m KU hU R δ hR hδ0 hδ1
      (q t) (v t - w t) (hbound t (Ico_subset_Icc_self ht)) (hpath t (Ico_subset_Icc_self ht))
    have hi := difference_inner_aux U cU CU A m KU hU (q t) (p t) (w t) (v t)
    have hprod := mul_le_mul_of_nonneg_right hpert (norm_nonneg (d t))
    nlinarith [sq_nonneg (‖d t‖ - F)]
  simpa only [sub_zero] using le_gronwallBound_of_liminf_deriv_right_le hdc
    (fun t ht _ hr => (hdr t ht).liminf_right_slope_le hr)
    (δ := δ ^ 2) (K := 2 * KU + 1) (ε := F ^ 2)
    (by dsimp [d]; rw [hp0, hq0]; nlinarith [norm_nonneg (p₀ - q₀)]) hb

/-- Lemma S7.6: `Lan_U` is continuous (locally uniform topology). -/
theorem continuous_langevinSol (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) :
    Continuous fun x : E × C(ℝ, E) ↦ langevinSol U x.1 x.2 := by
  rw [continuous_iff_continuousAt]
  intro x
  apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr
  intro S hS
  obtain ⟨T₀, hT₀⟩ := hS.exists_bound_of_continuousOn continuous_id.continuousOn
  let T := |T₀| + 1
  have hT : 0 < T := by dsimp [T]; positivity
  let q := langevinSol U x.1 x.2
  have hq := isLangevinSol_langevinSol U cU CU A m KU hU x.1 x.2
  obtain ⟨R₀, hR₀⟩ := isCompact_Icc.exists_bound_of_continuousOn q.continuous.continuousOn
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hbound : ∀ t ∈ Icc 0 T, ‖q t‖ ≤ R := fun t ht => (hR₀ t ht).trans (le_max_left _ _)
  let D := 2 * KU + 1
  let L := A * (2 + 2 * R) ^ (m - 1)
  let F := fun δ : ℝ => Real.sqrt |gronwallBound (δ ^ 2) D ((L * δ) ^ 2) T| + δ
  have hD : 0 < D := by dsimp [D]; linarith [hU.monotone.1]
  have hFc : Continuous F := by
    dsimp [F]
    simp only [gronwallBound_of_K_ne_0 hD.ne']
    fun_prop
  have hF0 : F 0 = 0 := by simp [F, gronwallBound_ε0_δ0]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨η, hη, hηbound⟩ := Metric.continuousAt_iff.mp hFc.continuousAt ε hε
  let δ := min (η / 2) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδη : δ < η := (min_le_left _ _).trans_lt (by linarith)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hFδ : F δ < ε := by
    have hdist : dist δ 0 < η := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ]
      exact hδη
    have h := hηbound hdist
    rw [hF0, dist_zero_right, Real.norm_eq_abs] at h
    exact (le_abs_self _).trans_lt h
  have hinit : ∀ᶠ z : E × C(ℝ, E) in 𝓝 x, ‖z.1 - x.1‖ < δ := by
    simpa only [dist_eq_norm] using
      (Metric.tendsto_nhds.mp (continuous_fst.tendsto x) δ hδ)
  have hv := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    (continuous_snd.tendsto x) (Icc (0 : ℝ) T) isCompact_Icc
  have hpath := (Metric.tendstoUniformlyOn_iff.mp hv) δ hδ
  filter_upwards [hinit, hpath] with z hz0 hz
  intro t ht
  let p := langevinSol U z.1 z.2
  have hp := isLangevinSol_langevinSol U cU CU A m KU hU z.1 z.2
  have hpath' : ∀ s ∈ Icc 0 T, ‖z.2 s - x.2 s‖ ≤ δ := by
    intro s hs
    have h : ‖z.2 s - x.2 s‖ < δ := by
      rw [← dist_eq_norm, dist_comm]
      exact hz s hs
    exact h.le
  have htime : max t 0 ∈ Icc 0 T := by
    refine ⟨le_max_right _ _, max_le ?_ hT.le⟩
    have hh := hT₀ t ht
    simp only [id_eq, Real.norm_eq_abs] at hh
    dsimp [T]
    linarith [le_abs_self t, le_abs_self T₀]
  have hsq := solution_square_difference_aux U cU CU A m KU hU x.1 z.1 x.2 z.2 q p hq hp
    T R δ hR hδ.le hδ1 hz0.le hpath' hbound (max t 0) htime
  have hmono := gronwallBound_mono (sq_nonneg δ) (sq_nonneg (L * δ)) hD.le htime.2
  have hbsq : ‖(p (max t 0) - z.2 (max t 0)) -
      (q (max t 0) - x.2 (max t 0))‖ ≤ Real.sqrt |gronwallBound (δ ^ 2) D ((L * δ) ^ 2) T| := by
    have hle := hsq.trans hmono
    have hsqrt := Real.sq_sqrt (abs_nonneg (gronwallBound (δ ^ 2) D ((L * δ) ^ 2) T))
    have hsqrt0 := Real.sqrt_nonneg |gronwallBound (δ ^ 2) D ((L * δ) ^ 2) T|
    nlinarith [le_abs_self (gronwallBound (δ ^ 2) D ((L * δ) ^ 2) T),
      norm_nonneg ((p (max t 0) - z.2 (max t 0)) - (q (max t 0) - x.2 (max t 0)))]
  have he : p (max t 0) - q (max t 0) =
      ((p (max t 0) - z.2 (max t 0)) - (q (max t 0) - x.2 (max t 0))) +
        (z.2 (max t 0) - x.2 (max t 0)) := by abel
  change dist (q t) (p t) < ε
  rw [dist_comm, dist_eq_norm, hp.1 t, hq.1 t, he]
  exact ((norm_add_le _ _).trans (add_le_add hbsq (hpath' _ htime))).trans_lt hFδ

end InfiniteVolume.Stochastic
