module

public import InfiniteVolume.LittlewoodPaley.HolderNorm
public import InfiniteVolume.Probability.TailMoment
public import InfiniteVolume.NLS.WeakTime
public import InfiniteVolume.Uniform.Flow
public import InfiniteVolume.Uniform.Moments
import InfiniteVolume.Frozen.Prelim.Kolmogorov
import InfiniteVolume.Frozen.Prelim.MaximumTail
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Uniform time Hölder estimates with values in continuous spatial functions

Time-slice moments, increments, and the Banach-valued Kolmogorov argument on compact boxes.
-/

public section

open MeasureTheory Filter Topology
open scoped ENNReal

namespace InfiniteVolume

private theorem sqrt_log_dyadic_le (j : ℕ) :
    Real.sqrt (1 + Real.log (2 ^ j)) ≤ (1 + Real.log 2) * ((j : ℝ) + 1) := by
  rw [Real.log_pow]
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hs : Real.sqrt (1 + (j : ℝ) * Real.log 2) ≤ 1 + (j : ℝ) * Real.log 2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, by nlinarith only [mul_nonneg hj hl, sq_nonneg ((j : ℝ) * Real.log 2)]⟩
  exact hs.trans (by nlinarith only [hj, hl])

private theorem summable_dyadic_weight (e : ℝ) (he : e < 0) :
    Summable (fun j : ℕ ↦ (2 ^ j : ℝ) ^ e * Real.sqrt (1 + Real.log (2 ^ j))) := by
  let ρ := (2 : ℝ) ^ e
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) e
  have hρ1 : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) he
  have hρ : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hρ0]
  have hsum₁ : Summable (fun j : ℕ ↦ (j : ℝ) * ρ ^ j) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hρ
  have hsum₀ : Summable (fun j : ℕ ↦ ρ ^ j) := summable_geometric_of_norm_lt_one hρ
  have hsum : Summable (fun j : ℕ ↦ (1 + Real.log 2) * (((j : ℝ) + 1) * ρ ^ j)) := by
    simpa only [add_mul, one_mul] using (hsum₁.add hsum₀).mul_left (1 + Real.log 2)
  apply Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (Real.rpow_nonneg (by positivity) _) (by positivity))
    (fun j ↦ ?_) hsum
  rw [← Real.rpow_pow_comm (by norm_num : (0 : ℝ) ≤ 2) e j]
  exact (mul_le_mul_of_nonneg_left (sqrt_log_dyadic_le j) (pow_nonneg hρ0.le j)).trans_eq (by ring)

private theorem slice_measurable {p L : ℝ} {Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)}
    (hΦ : IsGibbsFlow p L Φ) (t : ℝ) : Measurable (fun φ ↦ (Φ φ).curry t) :=
  (((continuous_eval_const t).comp ContinuousMap.continuous_curry).measurable).comp hΦ.1

private theorem slice_observable_aemeasurable {p L : ℝ}
    {Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)} (hΦ : IsGibbsFlow p L Φ) (t : ℝ)
    (G : C(ℝ, ℂ) → ℝ≥0∞) (hG : AEMeasurable G (gibbs p L)) :
    AEMeasurable (fun φ ↦ G ((Φ φ).curry t)) (gibbs p L) := by
  have hmap : AEMeasurable G ((gibbs p L).map (fun φ ↦ (Φ φ).curry t)) := by
    rw [hΦ.2.2 t]
    exact hG
  exact hmap.comp_aemeasurable' (slice_measurable hΦ t).aemeasurable

/-- The time-slice moment bound on every unit spatial window. -/
theorem moment_time_slice_le (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 10 ≤ L → ∀ Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ), IsGibbsFlow p L Φ →
      ∀ t₀ x₀ r : ℝ, 1 ≤ r →
        (∫⁻ φ, holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (fun x ↦ Φ φ (t₀, x)) ^ r ∂gibbs p L) ^
            (1 / r) ≤ ENNReal.ofReal (C * Real.sqrt r) := by
  have hp : 1 < p := by linarith only [hp3, hp5]
  obtain ⟨C₀, hC₀, hm⟩ := moment_lpBlock_gibbs_le p hp
  let a := fun j : ℕ ↦ (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + Real.log (2 ^ j))
  have ha : Summable a := summable_dyadic_weight _ (by norm_num)
  have ha0 (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  let C := C₀ * (6 - p + ∑' j, a j)
  have hsum0 : 0 ≤ ∑' j, a j := tsum_nonneg ha0
  refine ⟨C, mul_pos hC₀ (by linarith only [hp5, hsum0]), ?_⟩
  intro L hL Φ hΦ t₀ x₀ r hr
  let I := Set.Icc (x₀ - 1) (x₀ + 1)
  let X := fun j φ ↦ holderNorm 0 I (lpBlock j ((Φ φ).curry t₀))
  have hX (j : ℕ) : AEMeasurable (X j) (gibbs p L) :=
    slice_observable_aemeasurable hΦ t₀ (fun ψ ↦ holderNorm 0 I (lpBlock j ψ))
      (aemeasurable_holderNorm_lpBlock_gibbs p L hp (by linarith) j (x₀ - 1) (x₀ + 1))
  have hb : ∀ᵐ φ ∂gibbs p L,
      holderNorm 0 I (fun x ↦ Φ φ (t₀, x)) ≤ ∑' j, X j φ := by
    filter_upwards [hΦ.2.1] with φ hsol
    obtain ⟨B, hB⟩ := exists_bound_of_periodic (Φ φ) (2 * Real.pi * L) (by positivity)
      hsol.1 |t₀|
    have hbounded : ∃ B, ∀ x, ‖(Φ φ).curry t₀ x‖ ≤ B :=
      ⟨B, hB t₀ ⟨neg_abs_le t₀, le_abs_self t₀⟩⟩
    have hh := holderNorm_highFreq_le_tsum 0 ((Φ φ).curry t₀) ((Φ φ).curry t₀).continuous
      hbounded I
    have heq : highFreq 0 ((Φ φ).curry t₀) = (Φ φ).curry t₀ := by
      funext x
      simp only [highFreq, lowFreq_zero, sub_zero]
    rw [heq] at hh
    have hs : ((Φ φ).curry t₀ : ℝ → ℂ) = fun x ↦ Φ φ (t₀, x) := by funext x; rfl
    simpa only [Nat.zero_add, X, hs] using hh
  have hj (j : ℕ) : (∫⁻ φ, X j φ ^ r ∂gibbs p L) ^ (1 / r) ≤
      ENNReal.ofReal (C₀ * Real.sqrt r * a j) := by
    have heq := hΦ.lintegral_slice_eq t₀
      (fun φ ↦ holderNorm 0 I (lpBlock j φ) ^ r)
      ((aemeasurable_holderNorm_lpBlock_gibbs p L hp (by linarith) j _ _).pow_const r)
    change (∫⁻ φ, holderNorm 0 I (lpBlock j ((Φ φ).curry t₀)) ^ r ∂gibbs p L) ^ (1 / r) ≤ _
    rw [heq]
    simpa only [a, mul_assoc, I] using hm L hL j r hr x₀
  have hmono := lintegral_mono_ae (hb.mono fun φ hφ ↦ ENNReal.rpow_le_rpow hφ (by linarith))
  calc
    _ ≤ (∫⁻ φ, (∑' j, X j φ) ^ r ∂gibbs p L) ^ (1 / r) :=
      ENNReal.rpow_le_rpow hmono (by positivity)
    _ ≤ ∑' j, (∫⁻ φ, X j φ ^ r ∂gibbs p L) ^ (1 / r) :=
      lintegral_tsum_rpow_le (gibbs p L) r hr X hX
    _ ≤ ∑' j, ENNReal.ofReal (C₀ * Real.sqrt r * a j) := tsum_le_tsum hj
    _ = ENNReal.ofReal ((C₀ * Real.sqrt r) * ∑' j, a j) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) (ha.mul_left _),
        tsum_mul_left]
    _ ≤ ENNReal.ofReal (C * Real.sqrt r) := by
      apply ENNReal.ofReal_le_ofReal
      dsimp [C]
      have hh := mul_le_mul_of_nonneg_left
        (show (∑' j, a j) ≤ 6 - p + ∑' j, a j by linarith only [hp5])
        (mul_nonneg hC₀.le (Real.sqrt_nonneg r))
      nlinarith only [hh]

private theorem measurable_block_eval (F : ℂ → ℂ) (hF : Continuous F) (k j : ℕ) :
    Measurable (fun z : C(ℝ, ℂ) × ℝ ↦ lpBlockD k j (fun y ↦ F (z.1 y)) z.2) := by
  have hlow (N : ℝ) :
      Measurable (fun z : C(ℝ, ℂ) × ℝ ↦ lowPassD k N (fun y ↦ F (z.1 y)) z.2) := by
    have hK : Continuous (lpKernelD k N) :=
      continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_lpKernelD k N x).continuousAt
    have hc : Continuous (fun z : (C(ℝ, ℂ) × ℝ) × ℝ ↦
        lpKernelD k N (z.1.2 - z.2) * F (z.1.1 z.2)) := by fun_prop
    exact hc.stronglyMeasurable.integral_prod_right'.measurable
  cases j with
  | zero => exact hlow 1
  | succ j => exact (hlow (2 ^ (j + 1))).sub (hlow (2 ^ j))

private theorem integrable_jp_weight : Integrable (fun x : ℝ ↦ jp x ^ (-2 : ℝ)) := by
  have heq (x : ℝ) : jp x ^ (-2 : ℝ) = (1 + x ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by unfold jp; positivity), Real.rpow_ofNat]
    simp only [jp, Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2)]
  exact integrable_inv_one_add_sq.congr (Eventually.of_forall fun x ↦ (heq x).symm)

private theorem weightedL1_finite_of_bound (f : ℝ → ℂ) (hf : Continuous f)
    (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) : weightedL1 2 f < ⊤ := by
  have hj (x : ℝ) : 0 < jp x := by unfold jp; positivity
  have hw : Continuous (fun x : ℝ ↦ jp x ^ (-2 : ℝ)) :=
    (show Continuous jp by unfold jp; fun_prop).rpow_const fun x ↦ Or.inl (hj x).ne'
  have hi : Integrable (fun x ↦ jp x ^ (-2 : ℝ) * ‖f x‖) :=
    (integrable_jp_weight.mul_const B).mono' (hw.mul hf.norm).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hj x).le _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_left (hb x) (Real.rpow_nonneg (hj x).le _))
  have heq : weightedL1 2 f = ∫⁻ x, ‖jp x ^ (-2 : ℝ) * ‖f x‖‖ₑ := by
    unfold weightedL1
    congr 1
    funext x
    rw [enorm_mul, Real.enorm_of_nonneg (Real.rpow_nonneg (hj x).le _), enorm_norm]
  rw [heq]
  exact hi.hasFiniteIntegral

private theorem continuous_block_of_bound (F : ℂ → ℂ) (hF : Continuous F)
    (f : C(ℝ, ℂ)) (B : ℝ) (hb : ∀ x, ‖F (f x)‖ ≤ B) (k j : ℕ) :
    Continuous (lpBlockD k j (fun x ↦ F (f x))) := by
  have hc : Continuous (fun x ↦ F (f x)) := hF.comp f.continuous
  have hw := weightedL1_finite_of_bound _ hc B hb
  have hh (N : ℝ) (hN : 0 < N) := continuous_lowPassD k N hN 2 _ hc.aestronglyMeasurable hw
  cases j with
  | zero => exact hh 1 (by norm_num)
  | succ j => exact (hh _ (by positivity)).sub (hh _ (by positivity))

/-- The zero modification ensures joint measurability without imposing any growth
condition on continuous functions outside the full-measure solution set. -/
private theorem measurable_patched_block (p L : ℝ) (hL : 0 < L)
    (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)) (hΦ : Measurable Φ)
    (A : Set C(ℝ, ℂ)) (hA : MeasurableSet A)
    (hsol : ∀ φ ∈ A, IsPeriodicNLSSolution p L φ (Φ φ))
    (F : ℂ → ℂ) (hF : Continuous F) (k j : ℕ) (a b : ℝ) :
    Measurable (fun z : ℝ × C(ℝ, ℂ) ↦ A.indicator (fun φ ↦
      holderNorm 0 (Set.Icc a b)
        (lpBlockD k j (fun y ↦ F (Φ φ (z.1, y))))) z.2) := by
  classical
  have hc (z : ℝ × C(ℝ, ℂ)) (hz : z.2 ∈ A) :
      Continuous (lpBlockD k j (fun y ↦ F (Φ z.2 (z.1, y)))) := by
    obtain ⟨B, hB⟩ := exists_bound_of_periodic (Φ z.2) (2 * Real.pi * L)
      (by positivity) (hsol z.2 hz).1 |z.1|
    have hcompact : IsCompact (Metric.closedBall (0 : ℂ) (max B 0)) := isCompact_closedBall _ _
    obtain ⟨D, hD⟩ := hcompact.exists_bound_of_continuousOn hF.continuousOn
    apply continuous_block_of_bound F hF ((Φ z.2).curry z.1) D
    intro x
    apply hD
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hB _ ⟨neg_abs_le _, le_abs_self _⟩ x).trans (le_max_left _ _)
  let G : (ℝ × C(ℝ, ℂ)) → C(Set.Icc a b, ℂ) := fun z ↦
    if hz : z.2 ∈ A then
      ⟨fun x ↦ lpBlockD k j (fun y ↦ F (Φ z.2 (z.1, y))) x,
        (hc z hz).comp continuous_subtype_val⟩ else 0
  have hslice : Measurable (fun z : ℝ × C(ℝ, ℂ) ↦ (Φ z.2).curry z.1) :=
    (show Continuous (fun z : C(ℝ, C(ℝ, ℂ)) × ℝ ↦ z.1 z.2) from
      continuous_eval).measurable.comp
      ((ContinuousMap.continuous_curry.measurable.comp (hΦ.comp measurable_snd)).prodMk
        measurable_fst)
  have hG : Measurable G := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    have heval := (measurable_block_eval F hF k j).comp
      (hslice.prodMk (measurable_const (a := (x : ℝ))))
    have hp : Measurable (fun z : ℝ × C(ℝ, ℂ) ↦ if z.2 ∈ A then
        lpBlockD k j (fun y ↦ F (Φ z.2 (z.1, y))) x else 0) :=
      Measurable.ite (hA.preimage measurable_snd) heval measurable_const
    convert hp using 1
    funext z
    by_cases hz : z.2 ∈ A
    · simp only [G, dite_eq_left hz, ite_eq_left hz, ContinuousMap.coe_mk]
    · simp only [G, dite_eq_right hz, ite_eq_right hz, ContinuousMap.zero_apply]
  have heq (z : ℝ × C(ℝ, ℂ)) :
      (if z.2 ∈ A then holderNorm 0 (Set.Icc a b)
        (lpBlockD k j (fun y ↦ F (Φ z.2 (z.1, y)))) else 0) = ‖G z‖ₑ := by
    rw [holderNorm_zero_eq]
    by_cases hz : z.2 ∈ A
    · simp only [hz, ↓reduceIte, G]
      rw [ContinuousMap.enorm_eq_iSup_enorm]
      exact (iSup_subtype'' _ _).symm
    · rw [ite_eq_right hz]
      rw [show G z = 0 from dite_eq_right hz]
      rw [← ofReal_norm, norm_zero, ENNReal.ofReal_zero]
  change Measurable (fun z : ℝ × C(ℝ, ℂ) ↦ if z.2 ∈ A then _ else 0)
  simp_rw [heq]
  exact hG.enorm

private theorem kernel_integrable (k : ℕ) (N : ℝ) (hN : 0 < N) :
    Integrable (lpKernelD k N) := by
  change Integrable (fun x : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * x))
  exact ((lpKernelDeriv k).integrable.comp_mul_left' hN.ne').const_mul _

private theorem continuous_lowPassD_time (k : ℕ) (N : ℝ) (hN : 0 < N)
    (v : ℝ × ℝ → ℂ) (hv : Continuous v)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x, ‖v (t, x)‖ ≤ B) (x : ℝ) :
    Continuous (fun t ↦ lowPassD k N (fun y ↦ v (t, y)) x) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let T := |t| + 1
  obtain ⟨B, hB⟩ := hb T
  have ht : t ∈ Set.Ioo (-T) T := by
    constructor <;> dsimp [T] <;> linarith only [neg_abs_le t, le_abs_self t]
  have hK : Continuous (fun y ↦ lpKernelD k N (x - y)) :=
    (continuous_iff_continuousAt.mpr fun z ↦
      (hasDerivAt_lpKernelD k N z).continuousAt).comp (by fun_prop)
  change ContinuousAt (fun t ↦ ∫ y, lpKernelD k N (x - y) * v (t, y)) t
  apply continuousAt_of_dominated (bound := fun y ↦ ‖lpKernelD k N (x - y)‖ * B)
  · exact Eventually.of_forall fun s ↦
      (hK.mul (hv.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact Eventually.of_forall fun y ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hB s ⟨hs.1.le, hs.2.le⟩ y) (norm_nonneg _)
  · exact ((volume.measurePreserving_sub_left x).integrable_comp_of_integrable
      (kernel_integrable k N hN)).norm.mul_const B
  · exact Eventually.of_forall fun y ↦
      (continuous_const.mul (hv.comp (continuous_id.prodMk continuous_const))).continuousAt

private theorem nonlin_slab_bound (p : ℝ) (hp : 1 ≤ p) (u : C(ℝ × ℝ, ℂ))
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x, ‖u (t, x)‖ ≤ B) :
    ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x, ‖nlsNonlin p (u (t, x))‖ ≤ B := by
  intro T
  obtain ⟨B, hB⟩ := hb T
  refine ⟨(max B 0) ^ p, fun t ht x ↦ ?_⟩
  rw [norm_nlsNonlin p hp]
  exact Real.rpow_le_rpow (norm_nonneg _) ((hB t ht x).trans (le_max_left _ _))
    (zero_le_one.trans hp)

private theorem block_hasDerivAt (p : ℝ) (hp : 1 ≤ p) (u : C(ℝ × ℝ, ℂ))
    (hu : IsDistributionalNLSSolution p u)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x, ‖u (t, x)‖ ≤ B)
    (j : ℕ) (x t : ℝ) : HasDerivAt (fun s ↦ lpBlock j (fun y ↦ u (s, y)) x)
      (Complex.I * lpBlockD 2 j (fun y ↦ u (t, y)) x -
        Complex.I * lpBlock j (fun y ↦ nlsNonlin p (u (t, y))) x) t := by
  cases j with
  | zero => exact hasDerivAt_lowPass_of_solution p hp u hu hb 1 (by norm_num) x t
  | succ j =>
    convert (hasDerivAt_lowPass_of_solution p hp u hu hb (2 ^ (j + 1))
      (by positivity) x t).sub
      (hasDerivAt_lowPass_of_solution p hp u hu hb (2 ^ j) (by positivity) x t) using 1
    · rfl
    · dsimp only [lpBlock, lpBlockD]
      ring

private theorem continuous_block_time (k j : ℕ) (v : ℝ × ℝ → ℂ) (hv : Continuous v)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x, ‖v (t, x)‖ ≤ B) (x : ℝ) :
    Continuous (fun t ↦ lpBlockD k j (fun y ↦ v (t, y)) x) := by
  cases j with
  | zero => exact continuous_lowPassD_time k 1 (by norm_num) v hv hb x
  | succ j =>
    exact (continuous_lowPassD_time k (2 ^ (j + 1)) (by positivity) v hv hb x).sub
      (continuous_lowPassD_time k (2 ^ j) (by positivity) v hv hb x)

private theorem block_increment_le (p : ℝ) (hp : 1 ≤ p) (u : C(ℝ × ℝ, ℂ))
    (hu : IsDistributionalNLSSolution p u)
    (hb : ∀ T : ℝ, ∃ B : ℝ, ∀ t ∈ Set.Icc (-T) T, ∀ x, ‖u (t, x)‖ ≤ B)
    (j : ℕ) (I : Set ℝ) (s t : ℝ) (hst : s ≤ t) :
    holderNorm 0 I (fun x ↦ lpBlock j (fun y ↦ u (t, y)) x -
      lpBlock j (fun y ↦ u (s, y)) x) ≤
      ∫⁻ τ in Set.Icc s t, (holderNorm 0 I (lpBlockD 2 j (fun y ↦ u (τ, y))) +
        holderNorm 0 I (lpBlock j (fun y ↦ nlsNonlin p (u (τ, y))))) := by
  rw [holderNorm_zero_eq]
  apply iSup_le
  intro x
  apply iSup_le
  intro hx
  let D := fun τ ↦ Complex.I * lpBlockD 2 j (fun y ↦ u (τ, y)) x -
    Complex.I * lpBlock j (fun y ↦ nlsNonlin p (u (τ, y))) x
  have hn := continuous_block_time 0 j _ ((continuous_nlsNonlin p hp).comp u.continuous)
    (nonlin_slab_bound p hp u hb) x
  have hz : (fun τ ↦ lpBlockD 0 j (fun y ↦ nlsNonlin p (u (τ, y))) x) =
      fun τ ↦ lpBlock j (fun y ↦ nlsNonlin p (u (τ, y))) x := by
    funext τ
    exact lpBlockD_zero _ _ _
  change Continuous (fun τ ↦ lpBlockD 0 j (fun y ↦ nlsNonlin p (u (τ, y))) x) at hn
  rw [hz] at hn
  have hD : Continuous D :=
    (continuous_const.mul (continuous_block_time 2 j u u.continuous hb x)).sub
      (continuous_const.mul hn)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ block_hasDerivAt p hp u hu hb j x τ) (hD.intervalIntegrable s t)
  rw [← heq, intervalIntegral.integral_of_le hst, restrict_Ioc_eq_restrict_Icc]
  apply (enorm_integral_le_lintegral_enorm _).trans
  apply setLIntegral_mono' measurableSet_Icc
  intro τ _
  have hnorm (z : ℂ) : ‖Complex.I * z‖ₑ = ‖z‖ₑ := by
    rw [← ofReal_norm, norm_mul, Complex.norm_I, one_mul, ofReal_norm]
  refine enorm_sub_le.trans ?_
  rw [hnorm, hnorm]
  exact add_le_add (by rw [holderNorm_zero_eq]; exact le_iSup_of_le x (le_iSup_of_le hx le_rfl))
    (by rw [holderNorm_zero_eq]; exact le_iSup_of_le x (le_iSup_of_le hx le_rfl))

private theorem lowPass_sub_bounded (N : ℝ) (hN : 0 < N) (f g : C(ℝ, ℂ))
    (B D : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x, ‖g x‖ ≤ D) (x : ℝ) :
    lowPass N (fun y ↦ f y - g y) x = lowPass N f x - lowPass N g x := by
  have hi (f : C(ℝ, ℂ)) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
      Integrable (fun y ↦ lpKernelD 0 N (x - y) * f y) :=
    ((volume.measurePreserving_sub_left x).integrable_comp_of_integrable
      (kernel_integrable 0 N hN)).mul_bdd f.continuous.aestronglyMeasurable
      (Eventually.of_forall hb)
  simp only [← lowPassD_zero N, lowPassD]
  simp_rw [mul_sub]
  exact integral_sub (hi f B hB) (hi g D hD)

private theorem lpBlock_sub_bounded (j : ℕ) (f g : C(ℝ, ℂ))
    (B D : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x, ‖g x‖ ≤ D) :
    lpBlock j (fun y ↦ f y - g y) = fun x ↦ lpBlock j f x - lpBlock j g x := by
  funext x
  cases j with
  | zero => exact lowPass_sub_bounded 1 (by norm_num) f g B D hB hD x
  | succ j =>
    simp only [lpBlock]
    rw [lowPass_sub_bounded _ (by positivity) f g B D hB hD,
      lowPass_sub_bounded _ (by positivity) f g B D hB hD]
    ring

private theorem min_frequency_le (N h γ : ℝ) (hN : 0 < N) (hh : 0 < h)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    min (N ^ (-(1 / 2 : ℝ))) (h * N ^ (3 / 2 : ℝ)) ≤
      h ^ γ * N ^ (-(1 / 2 : ℝ) + 2 * γ) := by
  have hmin : min 1 (h * N ^ (2 : ℝ)) ≤ (h * N ^ (2 : ℝ)) ^ γ := by
    by_cases hz : h * N ^ (2 : ℝ) ≤ 1
    · exact (min_le_right _ _).trans (Real.self_le_rpow_of_le_one (by positivity) hz hγ1)
    · exact (min_le_left _ _).trans (Real.one_le_rpow (le_of_not_ge hz) hγ0)
  have heq : h * N ^ (3 / 2 : ℝ) = N ^ (-(1 / 2 : ℝ)) * (h * N ^ (2 : ℝ)) := by
    rw [mul_left_comm, ← Real.rpow_add hN]
    congr 1
    norm_num
  rw [heq]
  have hfac : min (N ^ (-(1 / 2 : ℝ)))
      (N ^ (-(1 / 2 : ℝ)) * (h * N ^ (2 : ℝ))) =
      N ^ (-(1 / 2 : ℝ)) * min 1 (h * N ^ (2 : ℝ)) := by
    rw [mul_min_of_nonneg _ _ (Real.rpow_nonneg hN.le _), mul_one]
  rw [hfac]
  apply (mul_le_mul_of_nonneg_left hmin (Real.rpow_nonneg hN.le _)).trans_eq
  rw [Real.mul_rpow hh.le (Real.rpow_nonneg hN.le _), ← Real.rpow_mul hN.le]
  rw [mul_left_comm, ← Real.rpow_add hN]

private theorem patched_slice_moment_eq {p L : ℝ}
    {Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)} (hΦ : IsGibbsFlow p L Φ)
    (A : Set C(ℝ, ℂ)) (hAc : gibbs p L Aᶜ = 0) (τ r : ℝ)
    (G : C(ℝ, ℂ) → ℝ≥0∞) (hG : AEMeasurable G (gibbs p L)) :
    (∫⁻ φ, (A.indicator (fun φ ↦ G ((Φ φ).curry τ)) φ) ^ r ∂gibbs p L) =
      ∫⁻ φ, G φ ^ r ∂gibbs p L := by
  have hfull : ∀ᵐ φ ∂gibbs p L, φ ∈ A := ae_iff.mpr hAc
  calc
    _ = ∫⁻ φ, G ((Φ φ).curry τ) ^ r ∂gibbs p L := by
      apply lintegral_congr_ae
      filter_upwards [hfull] with φ hφ
      rw [Set.indicator_of_mem hφ]
    _ = _ := hΦ.lintegral_slice_eq τ _ (hG.pow_const r)

private theorem block_scalar_bounds (p r N C₀ C₂ Cₙ : ℝ) (hp : 3 ≤ p)
    (hr : 1 ≤ r) (hN : 1 ≤ N) (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hCₙ : 0 ≤ Cₙ) :
    let K := 2 * C₀ + C₂ + Cₙ
    let l := Real.sqrt (1 + Real.log N)
    2 * (C₀ * Real.sqrt r * N ^ (-(1 / 2 : ℝ)) * l) ≤
        K * r ^ 2 * l * N ^ (-(1 / 2 : ℝ)) ∧
      C₂ * Real.sqrt r * N ^ (3 / 2 : ℝ) * l + Cₙ * r ^ (2 * p / (p + 3)) ≤
        K * r ^ 2 * l * N ^ (3 / 2 : ℝ) := by
  dsimp only
  have hs : Real.sqrt r ≤ r ^ 2 := by
    have hh : Real.sqrt r ≤ r := (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    exact hh.trans (by nlinarith)
  have he : r ^ (2 * p / (p + 3)) ≤ r ^ (2 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le hr
    apply (div_le_iff₀ (by linarith : 0 < p + 3)).mpr
    linarith
  rw [Real.rpow_two] at he
  have hl : 1 ≤ Real.sqrt (1 + Real.log N) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt
      (show 1 ≤ 1 + Real.log N by linarith [Real.log_nonneg hN])
  have hn : 1 ≤ N ^ (3 / 2 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have h₂ := mul_le_mul_of_nonneg_left hs hC₂
  have h₀ := mul_le_mul_of_nonneg_left hs hC₀
  have hₙ := mul_le_mul_of_nonneg_left he hCₙ
  have hterm : Cₙ * r ^ 2 ≤ Cₙ * r ^ 2 * Real.sqrt (1 + Real.log N) *
      N ^ (3 / 2 : ℝ) := by
    calc
      _ ≤ Cₙ * r ^ 2 * Real.sqrt (1 + Real.log N) := le_mul_of_one_le_right (by positivity) hl
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hn
  constructor
  · have hmul := mul_le_mul_of_nonneg_right h₀
      (show 0 ≤ N ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + Real.log N) by positivity)
    have hx := mul_nonneg (add_nonneg hC₂ hCₙ)
      (show 0 ≤ r ^ 2 * Real.sqrt (1 + Real.log N) * N ^ (-(1 / 2 : ℝ)) by positivity)
    nlinarith only [hmul, hx]
  · have hmul := mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ N ^ (3 / 2 : ℝ) * Real.sqrt (1 + Real.log N) by positivity)
    have hx := mul_nonneg hC₀
      (show 0 ≤ r ^ 2 * Real.sqrt (1 + Real.log N) * N ^ (3 / 2 : ℝ) by positivity)
    nlinarith only [hmul, hterm, hₙ, hx]

private theorem lpBlockD_zero_fun (j : ℕ) (f : ℝ → ℂ) : lpBlockD 0 j f = lpBlock j f :=
  funext (lpBlockD_zero j f)

/-- Time increments on a unit spatial window, summed over dyadic blocks. -/
theorem moment_time_increment_le (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (γ : ℝ) (hγ0 : 0 < γ)
    (hγ : γ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 10 ≤ L → ∀ Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ), IsGibbsFlow p L Φ →
      ∀ x₀ s t r : ℝ, s < t → t ≤ s + 1 → 1 ≤ r →
        (∫⁻ φ, holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1))
            (fun x ↦ Φ φ (t, x) - Φ φ (s, x)) ^ r ∂gibbs p L) ^ (1 / r) ≤
          ENNReal.ofReal (C * r ^ 2 * (t - s) ^ γ) := by
  classical
  have hp : 1 < p := by linarith
  obtain ⟨C₀, hC₀, hm₀⟩ := moment_lpBlock_gibbs_le p hp
  obtain ⟨C₂, hC₂, hm₂⟩ := moment_lpBlockD_two_gibbs_le p hp
  obtain ⟨Cₙ, hCₙ, hmₙ⟩ := moment_lpBlock_nonlin_gibbs_le p hp
  let K := 2 * C₀ + C₂ + Cₙ
  have hK : 0 < K := by dsimp [K]; positivity
  let a := fun j : ℕ ↦ (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ) + 2 * γ) *
    Real.sqrt (1 + Real.log (2 ^ j))
  have ha : Summable a := summable_dyadic_weight _ (by linarith)
  have ha0 (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  have hsum0 : 0 ≤ ∑' j, a j := tsum_nonneg ha0
  refine ⟨K * (6 - p + ∑' j, a j), mul_pos hK (by linarith), ?_⟩
  intro L hL Φ hΦ x₀ s t r hst ht hr
  have hr0 : 0 < r := by linarith
  have hgap : 0 < t - s ∧ t - s ≤ 1 := by constructor <;> linarith
  let : IsZeroOrProbabilityMeasure (gibbs p L) := by unfold gibbs; infer_instance
  obtain ⟨A, hA, hAc, _, hsol, _⟩ := (isGibbsFlow_iff p L Φ).mp hΦ
  have hfull : ∀ᵐ φ ∂gibbs p L, φ ∈ A := ae_iff.mpr hAc
  let I := Set.Icc (x₀ - 1) (x₀ + 1)
  let Y := fun k (F : ℂ → ℂ) j τ ↦ A.indicator (fun φ ↦
    holderNorm 0 I (lpBlockD k j (fun y ↦ F (Φ φ (τ, y)))))
  let Z := fun j τ ↦ Y 0 id j τ
  let D := fun j τ ↦ Y 2 id j τ
  let V := fun j τ ↦ Y 0 (nlsNonlin p) j τ
  have hY (k j : ℕ) (F : ℂ → ℂ) (hF : Continuous F) :
      Measurable (Function.uncurry (Y k F j)) :=
    measurable_patched_block p L (by linarith) Φ hΦ.1 A hA hsol F hF k j _ _
  have hZ (j : ℕ) := hY 0 j id continuous_id
  have hD (j : ℕ) := hY 2 j id continuous_id
  have hV (j : ℕ) := hY 0 j (nlsNonlin p) (continuous_nlsNonlin p hp.le)
  have hZm (j : ℕ) (τ : ℝ) : AEMeasurable (Z j τ) (gibbs p L) :=
    ((hZ j).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hDm (j : ℕ) (τ : ℝ) : AEMeasurable (D j τ) (gibbs p L) :=
    ((hD j).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hVm (j : ℕ) (τ : ℝ) : AEMeasurable (V j τ) (gibbs p L) :=
    ((hV j).comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hmoment₀ (j : ℕ) (τ : ℝ) :
      (∫⁻ φ, Z j τ φ ^ r ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (C₀ * Real.sqrt r * (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (1 + Real.log (2 ^ j))) := by
    have heq := patched_slice_moment_eq hΦ A hAc τ r
      (fun φ ↦ holderNorm 0 I (lpBlock j φ))
      (aemeasurable_holderNorm_lpBlock_gibbs p L hp (by linarith) j _ _)
    have hz : Z j τ = A.indicator (fun φ ↦ holderNorm 0 I (lpBlock j ((Φ φ).curry τ))) := by
      funext φ
      simp only [Z, Y, id_eq, Set.indicator]
      simp only [lpBlockD_zero_fun]
      rfl
    rw [hz, heq]
    exact hm₀ L hL j r hr x₀
  have hmoment₂ (j : ℕ) (τ : ℝ) :
      (∫⁻ φ, D j τ φ ^ r ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (C₂ * Real.sqrt r * (2 ^ j : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt (1 + Real.log (2 ^ j))) := by
    change (∫⁻ φ, (A.indicator
      (fun φ ↦ holderNorm 0 I (lpBlockD 2 j ((Φ φ).curry τ))) φ) ^ r ∂gibbs p L) ^ _ ≤ _
    rw [patched_slice_moment_eq hΦ A hAc τ r _
      (aemeasurable_holderNorm_lpBlockD_two_gibbs p L hp (by linarith) j _ _)]
    exact hm₂ L hL j r hr x₀
  have hmomentₙ (j : ℕ) (τ : ℝ) :
      (∫⁻ φ, V j τ φ ^ r ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (Cₙ * r ^ (2 * p / (p + 3))) := by
    have heq := patched_slice_moment_eq hΦ A hAc τ r
      (fun φ ↦ holderNorm 0 I (lpBlock j (fun y ↦ nlsNonlin p (φ y))))
      (aemeasurable_holderNorm_lpBlock_nonlin_gibbs p L hp (by linarith) j _ _)
    have hz : V j τ = A.indicator (fun φ ↦ holderNorm 0 I
        (lpBlock j (fun y ↦ nlsNonlin p (((Φ φ).curry τ) y)))) := by
      funext φ
      simp only [V, Y, Set.indicator]
      simp only [lpBlockD_zero_fun]
      rfl
    rw [hz, heq]
    exact hmₙ L hL j r hr x₀
  let W := fun j φ ↦ ∫⁻ τ in Set.Icc s t, (D j τ φ + V j τ φ)
  let X := fun j φ ↦ min (Z j t φ + Z j s φ) (W j φ)
  have hW (j : ℕ) : Measurable (W j) :=
    (((hD j).add (hV j)).comp measurable_swap).lintegral_prod_right'
  have hX (j : ℕ) : AEMeasurable (X j) (gibbs p L) :=
    ((hZm j t).add (hZm j s)).min (hW j).aemeasurable
  have hstat (j : ℕ) : (∫⁻ φ, X j φ ^ r ∂gibbs p L) ^ (1 / r) ≤
      ENNReal.ofReal (2 * (C₀ * Real.sqrt r * (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (1 + Real.log (2 ^ j)))) := by
    calc
      _ ≤ (∫⁻ φ, (Z j t φ + Z j s φ) ^ r ∂gibbs p L) ^ (1 / r) := by
        gcongr with φ
        exact min_le_left _ _
      _ ≤ _ := (ENNReal.lintegral_Lp_add_le (hZm j t) (hZm j s) hr).trans
        ((add_le_add (hmoment₀ j t) (hmoment₀ j s)).trans_eq (by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          ring))
  have heqn (j : ℕ) : (∫⁻ φ, X j φ ^ r ∂gibbs p L) ^ (1 / r) ≤
      ENNReal.ofReal ((t - s) * (C₂ * Real.sqrt r * (2 ^ j : ℝ) ^ (3 / 2 : ℝ) *
        Real.sqrt (1 + Real.log (2 ^ j)) + Cₙ * r ^ (2 * p / (p + 3)))) := by
    let M := C₂ * Real.sqrt r * (2 ^ j : ℝ) ^ (3 / 2 : ℝ) *
      Real.sqrt (1 + Real.log (2 ^ j)) + Cₙ * r ^ (2 * p / (p + 3))
    have hM (τ : ℝ) (_ : τ ∈ Set.Icc s t) :
        ∫⁻ φ, (D j τ φ + V j τ φ) ^ r ∂gibbs p L ≤ ENNReal.ofReal M ^ r := by
      apply (ENNReal.rpow_inv_le_iff hr0).mp
      have hh := (ENNReal.lintegral_Lp_add_le (hDm j τ) (hVm j τ) hr).trans
        (add_le_add (hmoment₂ j τ) (hmomentₙ j τ))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)] at hh
      simpa only [one_div, Pi.add_apply, M] using hh
    calc
      _ ≤ (∫⁻ φ, W j φ ^ r ∂gibbs p L) ^ (1 / r) := by
        gcongr with φ
        exact min_le_right _ _
      _ ≤ ENNReal.ofReal (t - s) * ENNReal.ofReal M :=
        lintegral_rpow_setLIntegral_le (gibbs p L) r hr s t (fun τ φ ↦ D j τ φ + V j τ φ)
          (((hD j).add (hV j)).aemeasurable) _ hM
      _ = _ := (ENNReal.ofReal_mul (by linarith : 0 ≤ t - s)).symm
  have hbound (j : ℕ) : (∫⁻ φ, X j φ ^ r ∂gibbs p L) ^ (1 / r) ≤
      ENNReal.ofReal (K * r ^ 2 * (t - s) ^ γ * a j) := by
    have hN : 1 ≤ (2 ^ j : ℝ) := one_le_pow₀ (by norm_num)
    obtain ⟨h₁, h₂⟩ := block_scalar_bounds p r (2 ^ j) C₀ C₂ Cₙ hp3 hr hN
      hC₀.le hC₂.le hCₙ.le
    have hs' := hstat j |>.trans (ENNReal.ofReal_le_ofReal h₁)
    have he' := heqn j |>.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ t - s)))
    have hh : (∫⁻ φ, X j φ ^ r ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (K * r ^ 2 * Real.sqrt (1 + Real.log (2 ^ j)) *
          min ((2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)))
            ((t - s) * (2 ^ j : ℝ) ^ (3 / 2 : ℝ))) := by
      have he'' : (t - s) * (K * r ^ 2 * Real.sqrt (1 + Real.log (2 ^ j)) *
          (2 ^ j : ℝ) ^ (3 / 2 : ℝ)) =
          K * r ^ 2 * Real.sqrt (1 + Real.log (2 ^ j)) *
            ((t - s) * (2 ^ j : ℝ) ^ (3 / 2 : ℝ)) := by ring
      rw [he''] at he'
      exact (le_min hs' he').trans_eq (by
        rw [← ENNReal.ofReal_min, mul_min_of_nonneg _ _ (by positivity)])
    apply hh.trans
    apply ENNReal.ofReal_le_ofReal
    have hm := mul_le_mul_of_nonneg_left
      (min_frequency_le (2 ^ j) (t - s) γ (by positivity) hgap.1 hγ0.le
        (by linarith)) (show 0 ≤ K * r ^ 2 * Real.sqrt (1 + Real.log (2 ^ j)) by positivity)
    exact hm.trans_eq (by dsimp [a]; ring)
  have hmajor : ∀ᵐ φ ∂gibbs p L, holderNorm 0 I
      (fun x ↦ Φ φ (t, x) - Φ φ (s, x)) ≤ ∑' j, X j φ := by
    filter_upwards [hfull] with φ hφ
    have hb := exists_bound_of_periodic (Φ φ) (2 * Real.pi * L) (by positivity) (hsol φ hφ).1
    obtain ⟨B, hB⟩ := hb (max |s| |t|)
    have hs' : s ∈ Set.Icc (-(max |s| |t|)) (max |s| |t|) := by
      constructor <;> linarith [neg_abs_le s, le_abs_self s, le_max_left |s| |t|]
    have ht' : t ∈ Set.Icc (-(max |s| |t|)) (max |s| |t|) := by
      constructor <;> linarith [neg_abs_le t, le_abs_self t, le_max_right |s| |t|]
    let f := (Φ φ).curry t
    let g := (Φ φ).curry s
    have hbounded : ∃ D, ∀ x, ‖f x - g x‖ ≤ D :=
      ⟨2 * B, fun x ↦ (norm_sub_le _ _).trans (by
        have h₁ := hB t ht' x
        have h₂ := hB s hs' x
        change ‖Φ φ (t, x)‖ + ‖Φ φ (s, x)‖ ≤ _
        linarith)⟩
    have hrec := holderNorm_highFreq_le_tsum 0 (fun x ↦ f x - g x)
      (f.continuous.sub g.continuous) hbounded I
    have hz : highFreq 0 (fun x ↦ f x - g x) = fun x ↦ f x - g x := by
      funext x
      simp only [highFreq, lowFreq_zero, sub_zero]
    rw [hz] at hrec
    apply hrec.trans
    apply tsum_le_tsum
    intro j
    simp only [Nat.zero_add]
    change holderNorm 0 I (lpBlock j (fun x ↦ f x - g x)) ≤ X j φ
    rw [lpBlock_sub_bounded j f g B B (hB t ht') (hB s hs')]
    apply le_min
    · simp only [Z, Y, Set.indicator_of_mem hφ, id_eq, lpBlockD_zero_fun]
      rw [holderNorm_zero_eq, holderNorm_zero_eq, holderNorm_zero_eq]
      exact iSup_le fun x ↦ iSup_le fun hx ↦ enorm_sub_le.trans
        (add_le_add (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
          (le_iSup_of_le x (le_iSup_of_le hx le_rfl)))
    · have hft : (f : ℝ → ℂ) = fun x ↦ Φ φ (t, x) := by funext x; rfl
      have hgs : (g : ℝ → ℂ) = fun x ↦ Φ φ (s, x) := by funext x; rfl
      have hh := block_increment_le p hp.le (Φ φ) (hsol φ hφ).2.2 hb j I s t hst.le
      simpa only [W, D, V, Y, Set.indicator_of_mem hφ, id_eq, lpBlockD_zero_fun, hft, hgs] using hh
  calc
    _ ≤ (∫⁻ φ, (∑' j, X j φ) ^ r ∂gibbs p L) ^ (1 / r) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae
        (hmajor.mono fun φ hφ ↦ ENNReal.rpow_le_rpow hφ hr0.le)) (by positivity)
    _ ≤ ∑' j, (∫⁻ φ, X j φ ^ r ∂gibbs p L) ^ (1 / r) :=
      lintegral_tsum_rpow_le _ r hr X hX
    _ ≤ ∑' j, ENNReal.ofReal (K * r ^ 2 * (t - s) ^ γ * a j) := tsum_le_tsum hbound
    _ = ENNReal.ofReal (K * r ^ 2 * (t - s) ^ γ * ∑' j, a j) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) (ha.mul_left _),
        tsum_mul_left]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hh := mul_le_mul_of_nonneg_left
        (show (∑' j, a j) ≤ 6 - p + ∑' j, a j by linarith)
        (show 0 ≤ K * r ^ 2 * (t - s) ^ γ by positivity)
      nlinarith only [hh]

private noncomputable def windowPath (u : C(ℝ × ℝ, ℂ)) (t₀ x₀ : ℝ) :
    C(unitInterval, C(Set.Icc (x₀ - 1) (x₀ + 1), ℂ)) :=
  ContinuousMap.curry ⟨fun z ↦ u (t₀ + (z.1 : ℝ), (z.2 : ℝ)), by fun_prop⟩

private theorem windowPath_norm (u : C(ℝ × ℝ, ℂ)) (t₀ x₀ : ℝ) (t : unitInterval) :
    ‖windowPath u t₀ x₀ t‖ₑ =
      holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (fun x ↦ u (t₀ + t, x)) := by
  rw [ContinuousMap.enorm_eq_iSup_enorm, holderNorm_zero_eq]
  exact iSup_subtype'' _ (fun x ↦ ‖u (t₀ + t, x)‖ₑ)

private theorem windowPath_sub_norm (u : C(ℝ × ℝ, ℂ)) (t₀ x₀ : ℝ)
    (s t : unitInterval) : ‖windowPath u t₀ x₀ t - windowPath u t₀ x₀ s‖ₑ =
      holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1))
        (fun x ↦ u (t₀ + t, x) - u (t₀ + s, x)) := by
  rw [ContinuousMap.enorm_eq_iSup_enorm, holderNorm_zero_eq]
  exact iSup_subtype'' _ (fun x ↦ ‖u (t₀ + t, x) - u (t₀ + s, x)‖ₑ)

private noncomputable def pathSeminorm (α : ℝ) {E : Type*} [NormedAddCommGroup E]
    (X : unitInterval → E) : ℝ≥0∞ :=
  ⨆ (s : unitInterval) (t : unitInterval) (_ : s < t),
    ‖X t - X s‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α)

private theorem pathSeminorm_pair (α : ℝ) {E : Type*} [NormedAddCommGroup E]
    (X : unitInterval → E) (s t : unitInterval) (hst : s ≠ t) :
    ‖X t - X s‖ₑ / ENNReal.ofReal (|(t : ℝ) - s| ^ α) ≤ pathSeminorm α X := by
  rcases lt_or_gt_of_ne hst with hst | hts
  · rw [abs_of_pos (sub_pos.mpr (show (s : ℝ) < t from hst))]
    exact le_iSup_of_le s (le_iSup_of_le t (le_iSup_of_le hst le_rfl))
  · rw [enorm_sub_rev, abs_sub_comm, abs_of_pos (sub_pos.mpr (show (t : ℝ) < s from hts))]
    exact le_iSup_of_le t (le_iSup_of_le s (le_iSup_of_le hts le_rfl))

private theorem mixedHolderNorm_window_le (α : ℝ) (hα : 0 < α)
    (u : C(ℝ × ℝ, ℂ)) (t₀ x₀ : ℝ) :
    mixedHolderNorm α 0 (Set.Icc t₀ (t₀ + 1)) (Set.Icc (x₀ - 1) (x₀ + 1)) u ≤
      ‖windowPath u t₀ x₀ 0‖ₑ + 2 * pathSeminorm α (windowPath u t₀ x₀) := by
  let X := windowPath u t₀ x₀
  let H := pathSeminorm α X
  have hpair (s t : unitInterval) (hst : s ≠ t) := pathSeminorm_pair α X s t hst
  have hbase (t : unitInterval) : ‖X t‖ₑ ≤ ‖X 0‖ₑ + H := by
    by_cases ht : t = 0
    · simpa only [ht] using le_add_right (le_refl ‖X 0‖ₑ)
    have hden : ENNReal.ofReal (|(t : ℝ) - (0 : unitInterval)| ^ α) ≤ 1 := by
      apply (ENNReal.ofReal_le_ofReal (Real.rpow_le_one (by positivity)
        (by simpa only [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero,
          abs_of_nonneg t.2.1] using t.2.2)
        hα.le)).trans_eq
      exact ENNReal.ofReal_one
    have hn : ‖X t - X 0‖ₑ ≤ H := by
      have hd0 : ENNReal.ofReal (|(t : ℝ) - (0 : unitInterval)| ^ α) ≠ 0 := by
        apply ENNReal.ofReal_ne_zero_iff.mpr
        apply Real.rpow_pos_of_pos
        simpa only [show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, abs_pos] using
          (show (t : ℝ) ≠ 0 from fun h ↦ ht (Subtype.ext h))
      have hh := (ENNReal.div_le_iff hd0 ENNReal.ofReal_ne_top).mp (hpair 0 t (Ne.symm ht))
      apply hh.trans
      simpa only [mul_one] using (show H * _ ≤ H * 1 by gcongr)
    calc
      ‖X t‖ₑ = ‖X 0 + (X t - X 0)‖ₑ := by congr 1; abel
      _ ≤ ‖X 0‖ₑ + ‖X t - X 0‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_add_le _ _)
      _ ≤ _ := add_le_add le_rfl hn
  unfold mixedHolderNorm
  rw [ite_eq_right hα.ne']
  have hh : (⨆ t ∈ Set.Icc t₀ (t₀ + 1), holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1))
      (fun x ↦ u (t, x))) ≤ ‖X 0‖ₑ + H := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    let τ : unitInterval := ⟨t - t₀, by constructor <;> linarith [ht.1, ht.2]⟩
    have he : t₀ + (τ : ℝ) = t := by dsimp [τ]; ring
    simpa only [X, windowPath_norm, he] using hbase τ
  have hk : (⨆ (t ∈ Set.Icc t₀ (t₀ + 1)) (s ∈ Set.Icc t₀ (t₀ + 1))
      (_ : 0 < |t - s| ∧ |t - s| ≤ 1),
      holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (fun x ↦ u (t, x) - u (s, x)) /
        ENNReal.ofReal (|t - s| ^ α)) ≤ H := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    apply iSup_le
    intro s
    apply iSup_le
    intro hs
    apply iSup_le
    intro hst
    let τ : unitInterval := ⟨t - t₀, by constructor <;> linarith [ht.1, ht.2]⟩
    let σ : unitInterval := ⟨s - t₀, by constructor <;> linarith [hs.1, hs.2]⟩
    have hne : σ ≠ τ := by
      intro he
      have he' := congrArg (fun q : unitInterval ↦ (q : ℝ)) he
      have hh : t - s = 0 := by dsimp [σ, τ] at he'; linarith
      simpa only [hh, abs_zero, lt_self_iff_false] using hst.1
    have he₁ : t₀ + (τ : ℝ) = t := by dsimp [τ]; ring
    have he₂ : t₀ + (σ : ℝ) = s := by dsimp [σ]; ring
    have he₃ : (τ : ℝ) - σ = t - s := by dsimp [τ, σ]; ring
    simpa only [X, windowPath_sub_norm, he₁, he₂, he₃] using hpair σ τ hne
  exact (add_le_add hh hk).trans_eq (by rw [two_mul, add_assoc])

private theorem moment_mul_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ℝ) (hr : 0 < r) (c : ℝ≥0∞) (hc : c ≠ ⊤) (f : Ω → ℝ≥0∞) :
    (∫⁻ ω, (c * f ω) ^ r ∂μ) ^ (1 / r) = c * (∫⁻ ω, f ω ^ r ∂μ) ^ (1 / r) := by
  simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr.le]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hr.le hc),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul]
  rw [mul_one_div_cancel hr.ne', ENNReal.rpow_one]

/-- A coarse triangle bound requiring measurability only of the first summand. This
keeps the uncountable Kolmogorov supremum inside its supplied lower integral. -/
private theorem moment_add_coarse {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (r : ℝ) (hr : 1 ≤ r) (f g : Ω → ℝ≥0∞) (hf : AEMeasurable f μ) :
    (∫⁻ ω, (f ω + g ω) ^ r ∂μ) ^ (1 / r) ≤
      2 * ((∫⁻ ω, f ω ^ r ∂μ) ^ (1 / r) + (∫⁻ ω, g ω ^ r ∂μ) ^ (1 / r)) := by
  have hr0 : 0 < r := by linarith
  calc
    _ ≤ (∫⁻ ω, (2 * (f ω ^ r + g ω ^ r) ^ (1 / r)) ^ r ∂μ) ^ (1 / r) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      apply lintegral_mono
      intro ω
      change (f ω + g ω) ^ r ≤ (2 * (f ω ^ r + g ω ^ r) ^ (1 / r)) ^ r
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le, ← ENNReal.rpow_mul,
        one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
      exact ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ hr0.le
    _ = 2 * (∫⁻ ω, f ω ^ r + g ω ^ r ∂μ) ^ (1 / r) := by
      rw [moment_mul_const μ r hr0 2 (by norm_num)]
      congr 1
      simp_rw [← ENNReal.rpow_mul, one_div_mul_cancel hr0.ne', ENNReal.rpow_one]
    _ = 2 * ((∫⁻ ω, f ω ^ r ∂μ) + ∫⁻ ω, g ω ^ r ∂μ) ^ (1 / r) := by
      rw [lintegral_add_left' (hf.pow_const r)]
    _ ≤ _ := by
      have hh := ENNReal.rpow_add_le_add_rpow (∫⁻ ω, f ω ^ r ∂μ)
        (∫⁻ ω, g ω ^ r ∂μ) (by positivity : 0 ≤ 1 / r) ((div_le_one hr0).mpr hr)
      gcongr

/-- Kolmogorov applied directly to paths with values in the spatial continuous-map space. -/
theorem moment_box_le (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (α : ℝ) (hα0 : 0 < α)
    (hα : α < 1 / 4) :
    ∃ C r₀ : ℝ, 0 < C ∧ 1 ≤ r₀ ∧ ∀ L : ℝ, 10 ≤ L → ∀ Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ),
      IsGibbsFlow p L Φ → ∀ t₀ x₀ r : ℝ, r₀ ≤ r →
        (∫⁻ φ, mixedHolderNorm α 0 (Set.Icc t₀ (t₀ + 1)) (Set.Icc (x₀ - 1) (x₀ + 1)) (Φ φ) ^ r
            ∂gibbs p L) ^ (1 / r) ≤ ENNReal.ofReal (C * r ^ 2) := by
  let γ := (α + 1 / 4) / 2
  let θ := (α + γ) / 2
  have hαγ : α < γ := by dsimp [γ]; linarith
  have hγ0 : 0 < γ := hα0.trans hαγ
  have hγ : γ < 1 / 4 := by dsimp [γ]; linarith
  have hαθ : α < θ := by dsimp [θ]; linarith
  have hθ : θ < 1 := by dsimp [θ]; linarith
  obtain ⟨C₀, hC₀, hm₀⟩ := moment_time_slice_le p hp3 hp5
  obtain ⟨Cᵢ, hCᵢ, hmᵢ⟩ := moment_time_increment_le p hp3 hp5 γ hγ0 hγ
  obtain ⟨Cₖ, hCₖ, hk⟩ := kolmogorov_continuity_estimate α θ hα0 hαθ hθ
  let r₀ := max 1 (2 / (γ - α))
  refine ⟨2 * C₀ + 4 * (Cₖ * Cᵢ), r₀, by positivity, le_max_left _ _, ?_⟩
  intro L hL Φ hΦ t₀ x₀ r hr
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hexp : θ + 1 / r ≤ γ := by
    have hh : 2 / (γ - α) ≤ r := (le_max_right _ _).trans hr
    have hh' := (div_le_iff₀ (sub_pos.mpr hαγ)).mp hh
    have hi : 1 / r ≤ (γ - α) / 2 := by
      apply (div_le_iff₀ hr0).mpr
      nlinarith
    dsimp [θ]
    linarith
  let : IsZeroOrProbabilityMeasure (gibbs p L) := by unfold gibbs; infer_instance
  rcases eq_zero_or_isProbabilityMeasure (gibbs p L) with hzero | hprob
  · rw [hzero, lintegral_zero_measure, ENNReal.zero_rpow_of_pos (by positivity : 0 < 1 / r)]
    exact zero_le
  let : IsProbabilityMeasure (gibbs p L) := hprob
  let E := C(Set.Icc (x₀ - 1) (x₀ + 1), ℂ)
  let X : unitInterval → C(ℝ, ℂ) → E := fun τ φ ↦ windowPath (Φ φ) t₀ x₀ τ
  have hX (τ : unitInterval) : Measurable (X τ) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro x
    exact (ContinuousMap.measurable_eval (t₀ + τ, (x : ℝ))).comp hΦ.1
  have hnorm (s t : unitInterval) (hst : s < t) :
      (∫⁻ φ, ‖X t φ - X s φ‖ₑ ^ r ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (Cᵢ * r ^ 2 * ((t : ℝ) - s) ^ γ) := by
    have hh := hmᵢ L hL Φ hΦ x₀ (t₀ + s) (t₀ + t) r
      (by linarith [show (s : ℝ) < t from hst])
      (by linarith [s.2.1, t.2.2]) hr1
    have heq : t₀ + (t : ℝ) - (t₀ + s) = t - s := by ring
    have heval (φ : C(ℝ, ℂ)) : ‖X t φ - X s φ‖ₑ =
        holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1))
          (fun x ↦ Φ φ (t₀ + t, x) - Φ φ (t₀ + s, x)) := by
      exact windowPath_sub_norm (Φ φ) t₀ x₀ s t
    simp_rw [heval]
    simpa only [heq] using hh
  have hnormalized (s t : unitInterval) (hst : s < t) :
      (∫⁻ φ, (‖X t φ - X s φ‖ₑ /
        ENNReal.ofReal (((t : ℝ) - s) ^ (θ + 1 / r))) ^ r ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (Cᵢ * r ^ 2) := by
    let d := ENNReal.ofReal (((t : ℝ) - s) ^ (θ + 1 / r))
    have hgap : 0 < (t : ℝ) - s := sub_pos.mpr hst
    have hgap1 : (t : ℝ) - s ≤ 1 := by linarith [s.2.1, t.2.2]
    have hd0 : d ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hgap _)
    have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
    have heq : (∫⁻ φ, (‖X t φ - X s φ‖ₑ / d) ^ r ∂gibbs p L) ^ (1 / r) =
        (∫⁻ φ, ‖X t φ - X s φ‖ₑ ^ r ∂gibbs p L) ^ (1 / r) / d := by
      simpa only [div_eq_mul_inv, mul_comm _ d⁻¹] using
        moment_mul_const (gibbs p L) r hr0 d⁻¹ (ENNReal.inv_ne_top.mpr hd0)
          (fun φ ↦ ‖X t φ - X s φ‖ₑ)
    rw [heq]
    apply (ENNReal.div_le_iff hd0 hdt).mpr
    apply (hnorm s t hst).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hgap hgap1 hexp) (by positivity)
  have hkol := hk r hr1 E _ (gibbs p L) X (Cᵢ * r ^ 2) (by positivity)
    (fun φ ↦ (windowPath (Φ φ) t₀ x₀).continuous)
    (fun τ ↦ (hX τ).aestronglyMeasurable) hnormalized
  let H := fun φ ↦ pathSeminorm α (fun τ ↦ X τ φ)
  have hH : (∫⁻ φ, H φ ^ r ∂gibbs p L) ^ (1 / r) ≤
      ENNReal.ofReal (Cₖ * (Cᵢ * r ^ 2)) := by
    simpa only [H, pathSeminorm, ENNReal.iSup_rpow_of_pos hr0] using hkol
  have hbase : (∫⁻ φ, ‖X 0 φ‖ₑ ^ r ∂gibbs p L) ^ (1 / r) ≤
      ENNReal.ofReal (C₀ * Real.sqrt r) := by
    have heval (φ : C(ℝ, ℂ)) : ‖X 0 φ‖ₑ =
        holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (fun x ↦ Φ φ (t₀, x)) := by
      simpa only [show ((0 : unitInterval) : ℝ) = 0 from rfl, add_zero] using
        windowPath_norm (Φ φ) t₀ x₀ 0
    simp_rw [heval]
    exact hm₀ L hL Φ hΦ t₀ x₀ r hr1
  calc
    _ ≤ (∫⁻ φ, (‖X 0 φ‖ₑ + 2 * H φ) ^ r ∂gibbs p L) ^ (1 / r) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact lintegral_mono fun φ ↦ ENNReal.rpow_le_rpow
        (mixedHolderNorm_window_le α hα0 (Φ φ) t₀ x₀) hr0.le
    _ ≤ 2 * ((∫⁻ φ, ‖X 0 φ‖ₑ ^ r ∂gibbs p L) ^ (1 / r) +
        (∫⁻ φ, (2 * H φ) ^ r ∂gibbs p L) ^ (1 / r)) :=
      moment_add_coarse _ r hr1 _ _ (hX 0).enorm.aemeasurable
    _ = 2 * ((∫⁻ φ, ‖X 0 φ‖ₑ ^ r ∂gibbs p L) ^ (1 / r) +
        2 * (∫⁻ φ, H φ ^ r ∂gibbs p L) ^ (1 / r)) := by
      rw [moment_mul_const _ r hr0 2 (by norm_num)]
    _ ≤ 2 * (ENNReal.ofReal (C₀ * Real.sqrt r) +
        2 * ENNReal.ofReal (Cₖ * (Cᵢ * r ^ 2))) := by gcongr
    _ ≤ _ := by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hsr : Real.sqrt r ≤ r := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hs : Real.sqrt r ≤ r ^ 2 := hsr.trans (by nlinarith)
      nlinarith [mul_le_mul_of_nonneg_left hs hC₀.le]

private theorem grid_time_cover (T s t : ℝ)
    (hs : s ∈ Set.Icc (-T) T) (ht : t ∈ Set.Icc (-T) T) (hst : |t - s| ≤ 1 / 2) :
    ∃ k : Fin (⌊4 * T⌋₊ + 2),
      s ∈ Set.Icc ((k : ℝ) / 2 - T) ((k : ℝ) / 2 - T + 1) ∧
      t ∈ Set.Icc ((k : ℝ) / 2 - T) ((k : ℝ) / 2 - T + 1) := by
  let q := min s t
  have hq : -T ≤ q ∧ q ≤ T := ⟨le_min hs.1 ht.1, (min_le_left _ _).trans hs.2⟩
  have hk : ⌊2 * (q + T)⌋₊ < ⌊4 * T⌋₊ + 2 := by
    have hh := Nat.floor_mono (show 2 * (q + T) ≤ 4 * T by linarith [hq.2])
    omega
  refine ⟨⟨⌊2 * (q + T)⌋₊, hk⟩, ?_⟩
  have hfloor := Nat.floor_le (show 0 ≤ 2 * (q + T) by linarith [hq.1])
  have hnext := Nat.lt_floor_add_one (2 * (q + T))
  have h₁ := (abs_le.mp hst).1
  have h₂ := (abs_le.mp hst).2
  change s ∈ Set.Icc _ _ ∧ t ∈ Set.Icc _ _
  dsimp only [Set.mem_Icc, Fin.val_mk, Nat.cast_add, Nat.cast_one] at *
  rcases le_total s t with h | h
  · have he : q = s := min_eq_left h
    rw [he] at hfloor hnext ⊢
    constructor <;> constructor <;> linarith
  · have he : q = t := min_eq_right h
    rw [he] at hfloor hnext ⊢
    constructor <;> constructor <;> linarith

private theorem grid_space_cover (R x : ℝ) (hx : x ∈ Set.Icc (-R) R) :
    ∃ m : Fin (⌊2 * R⌋₊ + 2), x ∈ Set.Icc ((m : ℝ) - R - 1) ((m : ℝ) - R + 1) := by
  have hm : ⌊x + R⌋₊ < ⌊2 * R⌋₊ + 2 := by
    have hh := Nat.floor_mono (show x + R ≤ 2 * R by linarith [hx.2])
    omega
  refine ⟨⟨⌊x + R⌋₊, hm⟩, ?_⟩
  have hf := Nat.floor_le (show 0 ≤ x + R by linarith [hx.1])
  have hn := Nat.lt_floor_add_one (x + R)
  constructor <;> linarith

private theorem grid_card_le (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) :
    ((⌊4 * T⌋₊ + 2 : ℕ) : ℝ) * ((⌊2 * R⌋₊ + 2 : ℕ) : ℝ) ≤ (T + R) ^ 4 := by
  have ht := Nat.floor_le (show 0 ≤ 4 * T by linarith)
  have hr := Nat.floor_le (show 0 ≤ 2 * R by linarith)
  have ht' : ((⌊4 * T⌋₊ + 2 : ℕ) : ℝ) ≤ 6 * (T + R) := by push_cast; linarith
  have hr' : ((⌊2 * R⌋₊ + 2 : ℕ) : ℝ) ≤ 4 * (T + R) := by push_cast; linarith
  have hh := mul_le_mul ht' hr' (by positivity) (by linarith : 0 ≤ 6 * (T + R))
  have hS : 11 ≤ T + R := by linarith
  have hs : 0 ≤ (T + R) ^ 2 - 24 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg (T + R)) hs]

private theorem local_boxes_control {J : Type*} (α β T R B : ℝ)
    (hα1 : α ≤ 1) (hβ : 0 < β) (hαβ : α ≤ β) (hB : 0 ≤ B)
    (a b : J → ℝ) (u : ℝ × ℝ → ℂ)
    (hpoint : ∀ t ∈ Set.Icc (-T) T, ∀ x ∈ Set.Icc (-R) R,
      ∃ j, t ∈ Set.Icc (a j) (a j + 1) ∧ x ∈ Set.Icc (b j - 1) (b j + 1))
    (hpair : ∀ s ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T,
      |t - s| ≤ 1 / 2 → ∀ x ∈ Set.Icc (-R) R,
      ∃ j, s ∈ Set.Icc (a j) (a j + 1) ∧ t ∈ Set.Icc (a j) (a j + 1) ∧
        x ∈ Set.Icc (b j - 1) (b j + 1))
    (hlocal : ∀ j, mixedHolderNorm β 0 (Set.Icc (a j) (a j + 1))
      (Set.Icc (b j - 1) (b j + 1)) u ≤ ENNReal.ofReal B) :
    mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-R) R) u ≤ ENNReal.ofReal (5 * B) := by
  have hvalue (t : ℝ) (ht : t ∈ Set.Icc (-T) T) (x : ℝ) (hx : x ∈ Set.Icc (-R) R) :
      ‖u (t, x)‖ ≤ B := by
    obtain ⟨j, hjt, hjx⟩ := hpoint t ht x hx
    have hh : ‖u (t, x)‖ₑ ≤ mixedHolderNorm β 0 (Set.Icc (a j) (a j + 1))
        (Set.Icc (b j - 1) (b j + 1)) u := by
      unfold mixedHolderNorm
      apply le_add_right
      apply le_iSup_of_le t
      apply le_iSup_of_le hjt
      rw [holderNorm_zero_eq]
      exact le_iSup_of_le x (le_iSup_of_le hjx le_rfl)
    rw [← ofReal_norm] at hh
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp (hh.trans (hlocal j))
  have hincrement (s t : ℝ) (hs : s ∈ Set.Icc (-T) T) (ht : t ∈ Set.Icc (-T) T)
      (hst : 0 < |t - s| ∧ |t - s| ≤ 1) (x : ℝ) (hx : x ∈ Set.Icc (-R) R) :
      ‖u (t, x) - u (s, x)‖ ≤ 4 * B * |t - s| ^ α := by
    by_cases hh : |t - s| ≤ 1 / 2
    · obtain ⟨j, hjs, hjt, hjx⟩ := hpair s hs t ht hh x hx
      have hd0 : ENNReal.ofReal (|t - s| ^ β) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hst.1 _)
      have hk : ‖u (t, x) - u (s, x)‖ₑ / ENNReal.ofReal (|t - s| ^ β) ≤
          mixedHolderNorm β 0 (Set.Icc (a j) (a j + 1))
            (Set.Icc (b j - 1) (b j + 1)) u := by
        unfold mixedHolderNorm
        rw [ite_eq_right hβ.ne']
        apply le_add_left
        apply le_iSup_of_le t
        apply le_iSup_of_le hjt
        apply le_iSup_of_le s
        apply le_iSup_of_le hjs
        apply le_iSup_of_le hst
        apply ENNReal.div_le_div_right
        rw [holderNorm_zero_eq]
        exact le_iSup_of_le x (le_iSup_of_le hjx le_rfl)
      have hk' := (ENNReal.div_le_iff hd0 ENNReal.ofReal_ne_top).mp (hk.trans (hlocal j))
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hB] at hk'
      have hb := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hk'
      have hp := Real.rpow_le_rpow_of_exponent_ge hst.1 hst.2 hαβ
      have hmul := mul_le_mul_of_nonneg_left hp hB
      have hpos : 0 ≤ B * |t - s| ^ α := by positivity
      nlinarith
    · have hv := (norm_sub_le (u (t, x)) (u (s, x))).trans
        (add_le_add (hvalue t ht x hx) (hvalue s hs x hx))
      have hd := Real.self_le_rpow_of_le_one hst.1.le hst.2 hα1
      have hg : 1 / 2 < |t - s| := lt_of_not_ge hh
      nlinarith [mul_le_mul_of_nonneg_left hd hB,
        mul_le_mul_of_nonneg_left hg.le hB]
  have hhead : (⨆ t ∈ Set.Icc (-T) T, holderNorm 0 (Set.Icc (-R) R)
      (fun x ↦ u (t, x))) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    rw [holderNorm_zero_eq]
    exact iSup_le fun x ↦ iSup_le fun hx ↦ by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hvalue t ht x hx)
  unfold mixedHolderNorm
  by_cases hzero : α = 0
  · rw [ite_eq_left hzero, add_zero]
    exact hhead.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
  rw [ite_eq_right hzero]
  have hsemi : (⨆ (t ∈ Set.Icc (-T) T) (s ∈ Set.Icc (-T) T)
      (_ : 0 < |t - s| ∧ |t - s| ≤ 1),
      holderNorm 0 (Set.Icc (-R) R) (fun x ↦ u (t, x) - u (s, x)) /
        ENNReal.ofReal (|t - s| ^ α)) ≤ ENNReal.ofReal (4 * B) := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    apply iSup_le
    intro s
    apply iSup_le
    intro hs
    apply iSup_le
    intro hst
    apply (ENNReal.div_le_iff
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hst.1 _))
      ENNReal.ofReal_ne_top).mpr
    rw [← ENNReal.ofReal_mul (by positivity), holderNorm_zero_eq]
    apply iSup_le
    intro x
    apply iSup_le
    intro hx
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hincrement s t hs ht hst x hx)
  exact (add_le_add hhead hsemi).trans_eq (by
    rw [← ENNReal.ofReal_add hB (by positivity)]
    congr 1
    ring)

/-- Uniform time Hölder tails on arbitrary compact boxes. -/
theorem uniform_hoelder_tail (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (α : ℝ) (hα0 : 0 ≤ α)
    (hα : α < 1 / 4) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ L : ℝ, 10 ≤ L → ∀ Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ),
      IsGibbsFlow p L Φ → ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R → ∀ lam : ℝ, 0 < lam →
        gibbs p L {φ | ENNReal.ofReal (C * (Real.log (T + R) + lam) ^ 2) <
            mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-R) R) (Φ φ)} ≤
          ENNReal.ofReal (C * Real.exp (-c * lam)) := by
  classical
  let β := (α + 1 / 4) / 2
  have hαβ : α < β := by dsimp [β]; linarith
  have hβ : 0 < β := hα0.trans_lt hαβ
  have hβ1 : β < 1 / 4 := by dsimp [β]; linarith
  obtain ⟨M, r₀, hM, hr₀, hm⟩ := moment_box_le p hp3 hp5 β hβ hβ1
  obtain ⟨D, hD, hd⟩ := tail_of_lintegral_rpow_le 2 M r₀ (by norm_num) hM hr₀
  have hD0 : 0 < D := by linarith
  refine ⟨160 * D, 1, by linarith, by norm_num, ?_⟩
  intro L hL Φ hΦ T hT R hR lam hlam
  let : IsZeroOrProbabilityMeasure (gibbs p L) := by unfold gibbs; infer_instance
  rcases eq_zero_or_isProbabilityMeasure (gibbs p L) with hzero | hprob
  · simp [hzero]
  let : IsProbabilityMeasure (gibbs p L) := hprob
  let J := Fin (⌊4 * T⌋₊ + 2) × Fin (⌊2 * R⌋₊ + 2)
  let a : J → ℝ := fun j ↦ (j.1 : ℝ) / 2 - T
  let b : J → ℝ := fun j ↦ (j.2 : ℝ) - R
  let Z : J → C(ℝ, ℂ) → ℝ≥0∞ := fun j φ ↦
    mixedHolderNorm β 0 (Set.Icc (a j) (a j + 1)) (Set.Icc (b j - 1) (b j + 1)) (Φ φ)
  have hZ (j : J) : Measurable (Z j) :=
    (measurable_mixedHolderNorm β 0 _ _ _ _).comp hΦ.1
  have htail (j : J) (v : ℝ) (hv : 0 < v) :
      gibbs p L {φ | ENNReal.ofReal (D * v ^ 2) < Z j φ} ≤
        ENNReal.ofReal (D * Real.exp (-v)) := by
    simpa only [Real.rpow_two] using hd _ (gibbs p L) (Z j) (hZ j).aemeasurable
      (fun r hr ↦ by simpa only [Real.rpow_two] using hm L hL Φ hΦ (a j) (b j) r hr) v hv
  have hfinite (j : J) : ∀ᵐ φ ∂gibbs p L, Z j φ ≠ ⊤ := by
    have hrpos : 0 < r₀ := by linarith
    have hroot := hm L hL Φ hΦ (a j) (b j) r₀ le_rfl
    have hraw : ∫⁻ φ, Z j φ ^ r₀ ∂gibbs p L ≤ ENNReal.ofReal (M * r₀ ^ 2) ^ r₀ := by
      apply (ENNReal.rpow_inv_le_iff hrpos).mp
      simpa only [one_div, Real.rpow_two] using hroot
    have hint : (∫⁻ φ, Z j φ ^ r₀ ∂gibbs p L) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.rpow_ne_top_of_nonneg hrpos.le ENNReal.ofReal_ne_top) hraw
    filter_upwards [ae_lt_top ((hZ j).pow_const r₀) hint] with φ hφ
    exact ((ENNReal.rpow_lt_top_iff_of_pos hrpos).mp hφ).ne
  let X : J → C(ℝ, ℂ) → ℝ := fun j φ ↦ (Z j φ).toReal / (2 * D)
  have hX0 (j : J) (φ : C(ℝ, ℂ)) : 0 ≤ X j φ := by dsimp [X]; positivity
  have hmax := maximum_tail_estimate (gibbs p L) X 0 D 1 1 (1 / 2)
    le_rfl hD0 (by norm_num) (by norm_num) (by norm_num)
  have hinput (v : ℝ) (hv : 0 ≤ v) (j : J) :
      gibbs p L {φ | (1 : ℝ) ^ (-(1 : ℝ) / (1 / 2)) * (0 + v) ^ ((1 : ℝ) / (1 / 2)) ≤ |X j φ|} ≤
        ENNReal.ofReal (D * Real.exp (-(1 : ℝ) * v)) := by
    simp only [Real.one_rpow, one_mul, zero_add, one_div_div, div_one, Real.rpow_two, neg_mul]
    by_cases hv0 : v = 0
    · subst v
      simp only [neg_zero, Real.exp_zero, mul_one]
      exact prob_le_one.trans (by
        simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hD)
    have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    apply (measure_mono ?_).trans (htail j v hvpos)
    intro φ hφ
    rw [Set.mem_ofPred_eq, abs_of_nonneg (hX0 j φ)] at hφ
    have hh : D * v ^ 2 < (Z j φ).toReal := by
      have hx : v ^ 2 * (2 * D) ≤ (Z j φ).toReal := (le_div_iff₀ (by positivity)).mp hφ
      linarith only [hx, mul_pos hD0 (sq_pos_of_pos hvpos)]
    exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mpr hh
      |>.trans_le ENNReal.ofReal_toReal_le
  have hmaximum := hmax hinput lam hlam
  have hcard : (Fintype.card J : ℝ) ≤ (T + R) ^ 4 := by
    simpa only [J, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul] using grid_card_le T R hT hR
  have hcardpos : 0 < (Fintype.card J : ℝ) := by exact_mod_cast Fintype.card_pos
  have hlog : Real.log (Fintype.card J) ≤ 4 * Real.log (T + R) := by
    have hh := Real.log_le_log hcardpos hcard
    rw [Real.log_pow] at hh
    exact hh
  have hlog0 : 0 ≤ Real.log (T + R) := Real.log_nonneg (by linarith)
  have hpoint : ∀ t ∈ Set.Icc (-T) T, ∀ x ∈ Set.Icc (-R) R,
      ∃ j : J, t ∈ Set.Icc (a j) (a j + 1) ∧ x ∈ Set.Icc (b j - 1) (b j + 1) := by
    intro t ht x hx
    obtain ⟨k, hk, _⟩ := grid_time_cover T t t ht ht (by norm_num)
    obtain ⟨m, hm⟩ := grid_space_cover R x hx
    exact ⟨(k, m), hk, hm⟩
  have hpair : ∀ s ∈ Set.Icc (-T) T, ∀ t ∈ Set.Icc (-T) T,
      |t - s| ≤ 1 / 2 → ∀ x ∈ Set.Icc (-R) R,
      ∃ j : J, s ∈ Set.Icc (a j) (a j + 1) ∧ t ∈ Set.Icc (a j) (a j + 1) ∧
        x ∈ Set.Icc (b j - 1) (b j + 1) := by
    intro s hs t ht hst x hx
    obtain ⟨k, hks, hkt⟩ := grid_time_cover T s t hs ht hst
    obtain ⟨m, hm⟩ := grid_space_cover R x hx
    exact ⟨(k, m), hks, hkt, hm⟩
  have hsubset : {φ | ENNReal.ofReal (160 * D * (Real.log (T + R) + lam) ^ 2) <
      mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-R) R) (Φ φ)} ≤ᵐ[gibbs p L]
      {φ | (Real.log (Fintype.card J) + lam) ^ 2 ≤ ⨆ j : J, |X j φ|} := by
    filter_upwards [ae_all_iff.mpr hfinite] with φ hφ
    intro hlarge
    let B := 2 * D * (⨆ j : J, |X j φ|)
    have hsup0 : 0 ≤ ⨆ j : J, |X j φ| :=
      le_ciSup_of_le (Finite.bddAbove_range _) (Classical.arbitrary J) (abs_nonneg _)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have hlocal (j : J) : Z j φ ≤ ENNReal.ofReal B := by
      rw [← ENNReal.ofReal_toReal (hφ j)]
      apply ENNReal.ofReal_le_ofReal
      have hj : |X j φ| ≤ ⨆ j : J, |X j φ| :=
        le_ciSup (Finite.bddAbove_range (fun j : J ↦ |X j φ|)) j
      rw [abs_of_nonneg (hX0 j φ)] at hj
      dsimp [X] at hj
      have hh := (div_le_iff₀ (by positivity : 0 < 2 * D)).mp hj
      dsimp [B]
      linarith only [hh]
    have hglobal := local_boxes_control α β T R B (by linarith) hβ hαβ.le hB a b
      (Φ φ) hpoint hpair hlocal
    have hreal : 160 * D * (Real.log (T + R) + lam) ^ 2 < 5 * B :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp (hlarge.trans_le hglobal)
    have hbound : (Real.log (Fintype.card J) + lam) ^ 2 ≤
        16 * (Real.log (T + R) + lam) ^ 2 := by
      have hlogcard : 0 ≤ Real.log (Fintype.card J) :=
        Real.log_nonneg (by exact_mod_cast Fintype.card_pos)
      linarith only [mul_nonneg (show 0 ≤ 4 * (Real.log (T + R) + lam) -
          (Real.log (Fintype.card J) + lam) by linarith)
          (show 0 ≤ 4 * (Real.log (T + R) + lam) +
            (Real.log (Fintype.card J) + lam) by positivity)]
    dsimp [B] at hreal
    have h16 : 16 * (Real.log (T + R) + lam) ^ 2 < ⨆ j : J, |X j φ| := by
      have h10 : 16 * (Real.log (T + R) + lam) ^ 2 * (10 * D) <
          (⨆ j : J, |X j φ|) * (10 * D) := by linarith only [hreal]
      exact lt_of_mul_lt_mul_right h10 (by positivity)
    exact hbound.trans h16.le
  apply (measure_mono_ae hsubset).trans
  have hh : gibbs p L {φ | (Real.log (Fintype.card J) + lam) ^ 2 ≤ ⨆ j : J, |X j φ|} ≤
      ENNReal.ofReal (D * Real.exp (-lam)) := by
    simpa only [Real.one_rpow, one_mul, zero_add, inv_one, one_div_div, div_one,
      Real.rpow_two, neg_mul] using hmaximum
  apply hh.trans
  apply ENNReal.ofReal_le_ofReal
  simp only [neg_mul, one_mul]
  have he : 0 ≤ Real.exp (-lam) := (Real.exp_pos _).le
  linarith only [mul_nonneg hD0.le he]

end InfiniteVolume
