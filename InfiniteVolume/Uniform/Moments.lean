module

public import InfiniteVolume.LittlewoodPaley.Derivatives
public import InfiniteVolume.LittlewoodPaley.HolderEstimates
public import InfiniteVolume.NLS.Nonlinearity
public import InfiniteVolume.Uniform.Flow

import InfiniteVolume.LittlewoodPaley.Reproducing
import InfiniteVolume.Measure.HighFrequency
import InfiniteVolume.Measure.Translation
import InfiniteVolume.Probability.TailMoment
import InfiniteVolume.Frozen.Main.Measures
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Gibbs moments of Littlewood–Paley observables

The moments of Corollary 3.10 (`measure:cor-Gaussian`) and the moment of the nonlinear input
used in the proof of Proposition 4.2.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private def periodicSet (T : ℝ) : Set C(ℝ, ℂ) :=
  {φ | Function.Periodic (⇑φ) T}

private theorem measurableSet_periodicSet (T : ℝ) : MeasurableSet (periodicSet T) := by
  have hc : IsClosed (periodicSet T) := by
    simpa only [periodicSet, Function.Periodic, Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ ↦
        isClosed_eq (continuous_eval_const (x + T)) (continuous_eval_const x))
  exact hc.measurableSet

private theorem exists_bound_of_periodic (f : ℝ → ℂ) (hf : Continuous f) (T : ℝ)
    (hT : 0 < T) (hper : Function.Periodic f T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  have hbounded : Bornology.IsBounded (Set.range f) :=
    Function.Periodic.isBounded_of_continuous hper hT.ne' hf
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hbounded
  have hB0 : ‖f 0‖ ≤ B := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hB ⟨0, rfl⟩
  refine ⟨B, le_trans (norm_nonneg (f 0)) hB0, ?_⟩
  intro x
  have hx : f x ∈ Set.range f := ⟨x, rfl⟩
  have hx' := hB hx
  simpa [Metric.mem_closedBall, dist_eq_norm] using hx'

private theorem weightedL1_lt_top_of_bound (f : ℝ → ℂ) (B : ℝ)
    (hf : ∀ x, ‖f x‖ ≤ B) : weightedL1 2 f < ⊤ := by
  have hweightEq (x : ℝ) : jp x ^ (-2 : ℝ) = (1 + x ^ 2)⁻¹ := by
    have hjp : 0 < jp x := by unfold jp; positivity
    rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hjp.le]
    rw [Real.rpow_two, jp, Real.sq_sqrt (by positivity)]
  have hweight : Integrable fun x : ℝ ↦ jp x ^ (-2 : ℝ) := by
    have hweightFn : (fun x : ℝ ↦ jp x ^ (-2 : ℝ)) = fun x ↦ (1 + x ^ 2)⁻¹ :=
      funext hweightEq
    rw [hweightFn]
    exact integrable_inv_one_add_sq
  have hweightNonneg : ∀ x : ℝ, 0 ≤ jp x ^ (-2 : ℝ) := by
    intro x
    have hjp : 0 < jp x := by unfold jp; positivity
    exact Real.rpow_nonneg hjp.le _
  have hweightMeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (jp x ^ (-2 : ℝ))) := by
    have hc : Continuous fun x : ℝ ↦ (1 + x ^ 2)⁻¹ := by
      apply Continuous.inv₀ (continuous_const.add (continuous_id.pow 2))
      intro x
      change 1 + x ^ 2 ≠ 0
      nlinarith [sq_nonneg x]
    have hm := ENNReal.measurable_ofReal.comp hc.measurable
    convert hm using 1
    funext x
    exact congrArg ENNReal.ofReal (hweightEq x)
  have hweightL :
      ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-2 : ℝ)) =
        ENNReal.ofReal (∫ x : ℝ, jp x ^ (-2 : ℝ)) := by
    symm
    exact ofReal_integral_eq_lintegral_ofReal hweight
      (Filter.Eventually.of_forall hweightNonneg)
  have hweightTop : (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-2 : ℝ))) < ⊤ := by
    rw [hweightL]
    exact ENNReal.ofReal_lt_top
  have hpoint (x : ℝ) :
      ENNReal.ofReal (jp x ^ (-2 : ℝ)) * ‖f x‖ₑ ≤
        ENNReal.ofReal B * ENNReal.ofReal (jp x ^ (-2 : ℝ)) := by
    have hnorm : ‖f x‖ₑ ≤ ENNReal.ofReal B := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hf x)
    calc
      ENNReal.ofReal (jp x ^ (-2 : ℝ)) * ‖f x‖ₑ =
          ‖f x‖ₑ * ENNReal.ofReal (jp x ^ (-2 : ℝ)) := mul_comm _ _
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (jp x ^ (-2 : ℝ)) :=
        mul_le_mul_left hnorm _
  rw [weightedL1]
  calc
    (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-2 : ℝ)) * ‖f x‖ₑ) ≤
        ∫⁻ x : ℝ, ENNReal.ofReal B * ENNReal.ofReal (jp x ^ (-2 : ℝ)) :=
      lintegral_mono hpoint
    _ = ENNReal.ofReal B * ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-2 : ℝ)) := by
      rw [lintegral_const_mul _ hweightMeas]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hweightTop

private theorem lpBlock_comp_add (j : ℕ) (a : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    lpBlock j (fun y ↦ f (y + a)) x = lpBlock j f (x + a) := by
  cases j with
  | zero => simpa [lpBlock] using lowPass_comp_add 1 a f x
  | succ j =>
      simp only [lpBlock]
      rw [lowPass_comp_add, lowPass_comp_add]

private theorem holderNorm0_translate (a : ℝ) (f : ℝ → ℂ) :
    holderNorm 0 (Set.Icc (a - 1) (a + 1)) f =
      holderNorm 0 (Set.Icc (-1) 1) (fun y ↦ f (y + a)) := by
  rw [holderNorm_zero_eq, holderNorm_zero_eq]
  apply le_antisymm
  · refine iSup₂_le fun x hx ↦ ?_
    let y := x - a
    have hy : y ∈ Set.Icc (-1 : ℝ) 1 := by
      rcases hx with ⟨hlo, hhi⟩
      constructor <;> dsimp [y] <;> linarith
    calc
      ‖f x‖ₑ = ‖f (y + a)‖ₑ := by congr 2; dsimp [y]; ring
      _ ≤ ⨆ y ∈ Set.Icc (-1 : ℝ) 1, ‖f (y + a)‖ₑ :=
        le_iSup_of_le y (le_iSup_of_le hy le_rfl)
  · refine iSup₂_le fun y hy ↦ ?_
    let x := y + a
    have hx : x ∈ Set.Icc (a - 1) (a + 1) := by
      rcases hy with ⟨hlo, hhi⟩
      constructor <;> dsimp [x] <;> linarith
    calc
      ‖f (y + a)‖ₑ = ‖f x‖ₑ := rfl
      _ ≤ ⨆ x ∈ Set.Icc (a - 1) (a + 1), ‖f x‖ₑ :=
        le_iSup_of_le x (le_iSup_of_le hx le_rfl)

private noncomputable def translateCM (a : ℝ) : C(ℝ, ℂ) → C(ℝ, ℂ) :=
  fun φ ↦ φ.comp (ContinuousMap.addRight a)

private theorem continuous_translateCM (a : ℝ) : Continuous (translateCM a) :=
  ContinuousMap.continuous_precomp (ContinuousMap.addRight a)

private theorem measurePreserving_translate_gibbs (p L : ℝ) (hp : 1 < p)
    (hL : 0 < L) (a : ℝ) :
    MeasurePreserving (translateCM a) (gibbs p L) (gibbs p L) := by
  refine ⟨(continuous_translateCM a).measurable, ?_⟩
  change Measure.map (fun φ : C(ℝ, ℂ) ↦ φ.comp (ContinuousMap.addRight a))
      (gibbs p L) = gibbs p L
  exact map_translate_gibbs p L hp hL a

private theorem continuous_lpBlock_of_periodic (j : ℕ) (f : ℝ → ℂ) (T : ℝ)
    (hT : 0 < T) (hf : Continuous f) (hper : Function.Periodic f T) :
    Continuous (lpBlock j f) := by
  obtain ⟨B, _, hbound⟩ := exists_bound_of_periodic f hf T hT hper
  have hw := weightedL1_lt_top_of_bound f B hbound
  have hfm := hf.aestronglyMeasurable (μ := volume)
  cases j with
  | zero =>
      change Continuous (lowPass 1 f)
      have h := continuous_lowPassD 0 1 one_pos 2 f hfm hw
      have heq : lowPassD 0 1 f = lowPass 1 f := funext (lowPassD_zero 1 f)
      rw [heq] at h
      exact h
  | succ j =>
      change Continuous (fun x ↦ lowPass (2 ^ (j + 1)) f x - lowPass (2 ^ j) f x)
      have h₁ := continuous_lowPassD 0 (2 ^ (j + 1)) (by positivity) 2 f hfm hw
      have h₂ := continuous_lowPassD 0 (2 ^ j) (by positivity) 2 f hfm hw
      have heq₁ : lowPassD 0 (2 ^ (j + 1)) f = lowPass (2 ^ (j + 1)) f :=
        funext (lowPassD_zero (2 ^ (j + 1)) f)
      have heq₂ : lowPassD 0 (2 ^ j) f = lowPass (2 ^ j) f :=
        funext (lowPassD_zero (2 ^ j) f)
      rw [heq₁] at h₁
      rw [heq₂] at h₂
      exact h₁.sub h₂

private theorem continuous_lpBlockD_two_of_periodic (j : ℕ) (f : ℝ → ℂ) (T : ℝ)
    (hT : 0 < T) (hf : Continuous f) (hper : Function.Periodic f T) :
    Continuous (lpBlockD 2 j f) := by
  obtain ⟨B, _, hbound⟩ := exists_bound_of_periodic f hf T hT hper
  have hw := weightedL1_lt_top_of_bound f B hbound
  have hfm := hf.aestronglyMeasurable (μ := volume)
  cases j with
  | zero =>
      change Continuous (lowPassD 2 1 f)
      exact continuous_lowPassD 2 1 one_pos 2 f hfm hw
  | succ j =>
      change Continuous
        (fun x ↦ lowPassD 2 (2 ^ (j + 1)) f x - lowPassD 2 (2 ^ j) f x)
      exact (continuous_lowPassD 2 (2 ^ (j + 1)) (by positivity) 2 f hfm hw).sub
        (continuous_lowPassD 2 (2 ^ j) (by positivity) 2 f hfm hw)

private theorem measurable_lowPassD_apply (k : ℕ) (N x : ℝ) :
    Measurable (fun φ : C(ℝ, ℂ) ↦ lowPassD k N φ x) := by
  have hk : Continuous (fun y : ℝ ↦ lpKernelD k N y) := by
    change Continuous (fun y : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * y))
    fun_prop
  have hcont : Continuous (fun z : C(ℝ, ℂ) × ℝ ↦
      lpKernelD k N (x - z.2) * z.1 z.2) := by
    have harg : Continuous (fun z : C(ℝ, ℂ) × ℝ ↦ x - z.2) :=
      continuous_const.sub continuous_snd
    exact (hk.comp harg).mul continuous_eval
  change Measurable (fun φ : C(ℝ, ℂ) ↦ ∫ y : ℝ, lpKernelD k N (x - y) * φ y)
  exact hcont.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_lpBlockD_apply (k j : ℕ) (x : ℝ) :
    Measurable (fun φ : C(ℝ, ℂ) ↦ lpBlockD k j φ x) := by
  cases j with
  | zero => simpa [lpBlockD] using measurable_lowPassD_apply k 1 x
  | succ j =>
      change Measurable
        (fun φ : C(ℝ, ℂ) ↦ lowPassD k (2 ^ (j + 1)) φ x - lowPassD k (2 ^ j) φ x)
      exact (measurable_lowPassD_apply k (2 ^ (j + 1)) x).sub
        (measurable_lowPassD_apply k (2 ^ j) x)

private theorem measurable_lpBlock_nonlin_apply (p : ℝ) (hp : 1 ≤ p) (j : ℕ) (x : ℝ) :
    Measurable (fun φ : C(ℝ, ℂ) ↦ lpBlock j (fun y ↦ nlsNonlin p (φ y)) x) := by
  let N : C(ℂ, ℂ) := ⟨nlsNonlin p, continuous_nlsNonlin p hp⟩
  have hcomp : Continuous (fun φ : C(ℝ, ℂ) ↦ N.comp φ) :=
    ContinuousMap.continuous_postcomp N
  have hmeas := (measurable_lpBlock_apply j x).comp hcomp.measurable
  convert hmeas using 1
  funext φ
  rfl

private noncomputable def lpBlockContinuousRepresentative (T : ℝ) (hT : 0 < T)
    (j : ℕ) : C(ℝ, ℂ) → C(ℝ, ℂ) := by
  classical
  exact fun φ ↦
    if hφ : Function.Periodic (⇑φ) T then
      ⟨lpBlock j (⇑φ), continuous_lpBlock_of_periodic j φ T hT φ.continuous hφ⟩
    else 0

private noncomputable def lpBlockDTwoContinuousRepresentative (T : ℝ) (hT : 0 < T)
    (j : ℕ) : C(ℝ, ℂ) → C(ℝ, ℂ) := by
  classical
  exact fun φ ↦
    if hφ : Function.Periodic (⇑φ) T then
      ⟨lpBlockD 2 j (⇑φ), continuous_lpBlockD_two_of_periodic j φ T hT φ.continuous hφ⟩
    else 0

private noncomputable def lpBlockNonlinContinuousRepresentative (p : ℝ) (hp : 1 ≤ p)
    (T : ℝ) (hT : 0 < T) (j : ℕ) : C(ℝ, ℂ) → C(ℝ, ℂ) := by
  classical
  exact fun φ ↦
    if hφ : Function.Periodic (⇑φ) T then
      let f : ℝ → ℂ := fun y ↦ nlsNonlin p (φ y)
      ⟨lpBlock j f,
        continuous_lpBlock_of_periodic j f T hT
          ((continuous_nlsNonlin p hp).comp φ.continuous) (by
            intro x
            simp only [f, hφ x])⟩
    else 0

private theorem measurable_lpBlockContinuousRepresentative (T : ℝ) (hT : 0 < T)
    (j : ℕ) : Measurable (lpBlockContinuousRepresentative T hT j) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  have heq : (fun φ : C(ℝ, ℂ) ↦ lpBlockContinuousRepresentative T hT j φ x) =
      fun φ : C(ℝ, ℂ) ↦ if Function.Periodic (⇑φ) T then lpBlock j (⇑φ) x else 0 := by
    funext φ
    by_cases hφ : Function.Periodic (⇑φ) T
    · rw [lpBlockContinuousRepresentative, dite_eq_left hφ, ite_eq_left hφ]
      rfl
    · rw [lpBlockContinuousRepresentative, dite_eq_right hφ, ite_eq_right hφ]
      rfl
  rw [heq]
  exact Measurable.ite (measurableSet_periodicSet T) (measurable_lpBlock_apply j x)
    measurable_const

private theorem measurable_lpBlockDTwoContinuousRepresentative (T : ℝ) (hT : 0 < T)
    (j : ℕ) : Measurable (lpBlockDTwoContinuousRepresentative T hT j) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  have heq : (fun φ : C(ℝ, ℂ) ↦ lpBlockDTwoContinuousRepresentative T hT j φ x) =
      fun φ : C(ℝ, ℂ) ↦ if Function.Periodic (⇑φ) T then
        lpBlockD 2 j (⇑φ) x else 0 := by
    funext φ
    by_cases hφ : Function.Periodic (⇑φ) T
    · rw [lpBlockDTwoContinuousRepresentative, dite_eq_left hφ, ite_eq_left hφ]
      rfl
    · rw [lpBlockDTwoContinuousRepresentative, dite_eq_right hφ, ite_eq_right hφ]
      rfl
  rw [heq]
  exact Measurable.ite (measurableSet_periodicSet T) (measurable_lpBlockD_apply 2 j x)
    measurable_const

private theorem measurable_lpBlockNonlinContinuousRepresentative (p : ℝ) (hp : 1 ≤ p)
    (T : ℝ) (hT : 0 < T) (j : ℕ) :
    Measurable (lpBlockNonlinContinuousRepresentative p hp T hT j) := by
  classical
  apply ContinuousMap.measurable_iff_eval.2
  intro x
  have heq : (fun φ : C(ℝ, ℂ) ↦ lpBlockNonlinContinuousRepresentative p hp T hT j φ x) =
      fun φ : C(ℝ, ℂ) ↦ if Function.Periodic (⇑φ) T then
        lpBlock j (fun y ↦ nlsNonlin p (φ y)) x else 0 := by
    funext φ
    by_cases hφ : Function.Periodic (⇑φ) T
    · rw [lpBlockNonlinContinuousRepresentative, dite_eq_left hφ, ite_eq_left hφ]
      rfl
    · rw [lpBlockNonlinContinuousRepresentative, dite_eq_right hφ, ite_eq_right hφ]
      rfl
  rw [heq]
  exact Measurable.ite (measurableSet_periodicSet T)
    (measurable_lpBlock_nonlin_apply p hp j x) measurable_const

/-- AEMeasurability of the local Hölder norm of a Littlewood–Paley block under `gibbs p L`. -/
theorem aemeasurable_holderNorm_lpBlock_gibbs (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (j : ℕ) (a b : ℝ) :
    AEMeasurable (fun φ : C(ℝ, ℂ) ↦ holderNorm 0 (Set.Icc a b) (lpBlock j φ))
      (gibbs p L) := by
  let T : ℝ := 2 * Real.pi * L
  have hT : 0 < T := by dsimp [T]; positivity
  let G := lpBlockContinuousRepresentative T hT j
  have hG : Measurable G := measurable_lpBlockContinuousRepresentative T hT j
  have hEq : (fun φ : C(ℝ, ℂ) ↦ holderNorm 0 (Set.Icc a b) (lpBlock j φ)) =ᵐ[gibbs p L]
      fun φ ↦ holderNorm 0 (Set.Icc a b) (G φ) := by
    filter_upwards [ae_periodic_gibbs p L hp hL] with φ hφ
    rw [show G = lpBlockContinuousRepresentative T hT j by rfl,
      lpBlockContinuousRepresentative, dite_eq_left hφ]
    rfl
  apply (aemeasurable_congr hEq).2
  exact ((measurable_holderNorm 0 a b).comp hG).aemeasurable

/-- AEMeasurability of the local Hölder norm of the second derivative block under `gibbs p L`. -/
theorem aemeasurable_holderNorm_lpBlockD_two_gibbs (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (j : ℕ) (a b : ℝ) :
    AEMeasurable (fun φ : C(ℝ, ℂ) ↦ holderNorm 0 (Set.Icc a b) (lpBlockD 2 j φ))
      (gibbs p L) := by
  let T : ℝ := 2 * Real.pi * L
  have hT : 0 < T := by dsimp [T]; positivity
  let G := lpBlockDTwoContinuousRepresentative T hT j
  have hG : Measurable G := measurable_lpBlockDTwoContinuousRepresentative T hT j
  have hEq : (fun φ : C(ℝ, ℂ) ↦ holderNorm 0 (Set.Icc a b) (lpBlockD 2 j φ)) =ᵐ[gibbs p L]
      fun φ ↦ holderNorm 0 (Set.Icc a b) (G φ) := by
    filter_upwards [ae_periodic_gibbs p L hp hL] with φ hφ
    rw [show G = lpBlockDTwoContinuousRepresentative T hT j by rfl,
      lpBlockDTwoContinuousRepresentative, dite_eq_left hφ]
    rfl
  apply (aemeasurable_congr hEq).2
  exact ((measurable_holderNorm 0 a b).comp hG).aemeasurable

/-- AEMeasurability of the local Hölder norm of the nonlinear block under `gibbs p L`. -/
theorem aemeasurable_holderNorm_lpBlock_nonlin_gibbs (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (j : ℕ) (a b : ℝ) :
    AEMeasurable
      (fun φ : C(ℝ, ℂ) ↦ holderNorm 0 (Set.Icc a b)
        (lpBlock j fun y ↦ nlsNonlin p (φ y))) (gibbs p L) := by
  let T : ℝ := 2 * Real.pi * L
  have hT : 0 < T := by dsimp [T]; positivity
  let G := lpBlockNonlinContinuousRepresentative p (by linarith) T hT j
  have hG : Measurable G :=
    measurable_lpBlockNonlinContinuousRepresentative p (by linarith) T hT j
  have hEq :
      (fun φ : C(ℝ, ℂ) ↦ holderNorm 0 (Set.Icc a b)
        (lpBlock j fun y ↦ nlsNonlin p (φ y))) =ᵐ[gibbs p L]
      fun φ ↦ holderNorm 0 (Set.Icc a b) (G φ) := by
    filter_upwards [ae_periodic_gibbs p L hp hL] with φ hφ
    rw [show G = lpBlockNonlinContinuousRepresentative p (by linarith) T hT j by rfl,
      lpBlockNonlinContinuousRepresentative, dite_eq_left hφ]
    rfl
  apply (aemeasurable_congr hEq).2
  exact ((measurable_holderNorm 0 a b).comp hG).aemeasurable

private theorem log_dyadic_tail_bound (N t : ℝ) (hN : 1 ≤ N) (ht : 1 ≤ t) :
    Real.log (10 * N) + t ≤ 16 * (1 + Real.log N) * t := by
  have hNpos : 0 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hlog10 : Real.log 10 ≤ 9 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)
    linarith
  rw [Real.log_mul (by norm_num) hNpos.ne']
  have hcoef : 0 ≤ 16 * t - 1 := by linarith
  nlinarith [mul_nonneg hlogN hcoef]

private theorem lpBlock_tail_threshold_lt (C N t : ℝ) (hC : 0 < C)
    (hN : 1 ≤ N) (ht : 1 ≤ t) :
    C * N ^ (-(1 / 2 : ℝ)) *
        (Real.log (10 * N) + t) ^ (1 / 2 : ℝ) <
      (5 * C * N ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + Real.log N)) *
        t ^ (1 / 2 : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN
  have hsum : 0 ≤ Real.log (10 * N) + t := by
    have hlog10 : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    rw [Real.log_mul (by norm_num) hNpos.ne']
    positivity
  have htpos : 0 < t := by linarith
  have hroot :
      Real.sqrt (Real.log (10 * N) + t) ≤
        4 * Real.sqrt (1 + Real.log N) * Real.sqrt t := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hsq :
          (4 * Real.sqrt (1 + Real.log N) * Real.sqrt t) ^ 2 =
            16 * (1 + Real.log N) * t := by
        calc
          _ = 16 * (Real.sqrt (1 + Real.log N)) ^ 2 * (Real.sqrt t) ^ 2 := by ring
          _ = 16 * (1 + Real.log N) * t := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt htpos.le]
      rw [hsq]
      exact log_dyadic_tail_bound N t hN ht
  have hfactor : 0 < C * N ^ (-(1 / 2 : ℝ)) := by
    exact mul_pos hC (Real.rpow_pos_of_pos hNpos _)
  have hbase :
      C * N ^ (-(1 / 2 : ℝ)) * Real.sqrt (Real.log (10 * N) + t) ≤
        4 * C * N ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + Real.log N) * Real.sqrt t := by
    calc
      _ ≤ C * N ^ (-(1 / 2 : ℝ)) *
          (4 * Real.sqrt (1 + Real.log N) * Real.sqrt t) :=
        mul_le_mul_of_nonneg_left hroot hfactor.le
      _ = _ := by ring
  have hstrict :
      4 * C * N ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + Real.log N) * Real.sqrt t <
        5 * C * N ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + Real.log N) * Real.sqrt t := by
    have hpos : 0 < C * N ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + Real.log N) * Real.sqrt t :=
      by positivity
    nlinarith
  have hreal := lt_of_le_of_lt hbase hstrict
  simpa only [Real.sqrt_eq_rpow] using hreal

/-- `measure:cor-Gaussian` (e1), with the source's every-window convention. -/
theorem moment_lpBlock_gibbs_le (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 10 ≤ L → ∀ j : ℕ, ∀ r : ℝ,
      1 ≤ r → ∀ x₀ : ℝ,
      (∫⁻ φ, holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (lpBlock j φ) ^ r ∂gibbs p L) ^
          (1 / r) ≤
        ENNReal.ofReal (C * Real.sqrt r * (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (1 + Real.log (2 ^ j))) := by
  obtain ⟨Ctail, ctail, hCtail, hctail, htail⟩ := gibbs_lpBlock_tail p hp
  obtain ⟨Cmoment, hCmoment, hmom⟩ :=
    lintegral_rpow_le_of_tail (1 / 2) Ctail ctail (by norm_num) hCtail hctail
  let C : ℝ := 5 * Cmoment * Ctail
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro L hL j r hr x₀
  have hLpos : 0 < L := by linarith
  let N : ℝ := (2 : ℝ) ^ j
  let X : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦
    holderNorm 0 (Set.Icc (-10) 10) (lpBlock j φ)
  let A : ℝ := 5 * Ctail * N ^ (-(1 / 2 : ℝ)) * Real.sqrt (1 + Real.log N)
  have hN : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
  have hA : 0 < A := by
    dsimp [A]
    have hlog : 0 < 1 + Real.log N := by linarith [Real.log_nonneg hN]
    positivity
  have hprob : IsProbabilityMeasure (gibbs p L) :=
    (gibbs_characterization p L hp hLpos).1
  have hX : AEMeasurable X (gibbs p L) := by
    dsimp [X]
    exact aemeasurable_holderNorm_lpBlock_gibbs p L hp hLpos j (-10) 10
  have htail' : ∀ t : ℝ, 1 ≤ t →
      gibbs p L {φ | ENNReal.ofReal (A * t ^ (1 / 2 : ℝ)) ≤ X φ} ≤
        ENNReal.ofReal (Ctail * Real.exp (-ctail * t)) := by
    intro t ht
    have hthreshold := lpBlock_tail_threshold_lt Ctail N t hCtail hN ht
    have hXevent :
        {φ | ENNReal.ofReal (A * t ^ (1 / 2 : ℝ)) ≤ X φ} ⊆
          {φ | ENNReal.ofReal (Ctail * N ^ (-(1 / 2 : ℝ)) *
            (Real.log (10 * N) + t) ^ (1 / 2 : ℝ)) < X φ} := by
      intro φ hφ
      have hreal :
          Ctail * N ^ (-(1 / 2 : ℝ)) * (Real.log (10 * N) + t) ^ (1 / 2 : ℝ) <
            A * t ^ (1 / 2 : ℝ) := by
        simpa [A, N] using hthreshold
      have hpos : 0 < A * t ^ (1 / 2 : ℝ) := by
        exact mul_pos hA (Real.rpow_pos_of_pos (by linarith) _)
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 hreal |>.trans_le hφ
    exact (measure_mono hXevent).trans
      (htail L hL j 10 (by norm_num) t (lt_of_lt_of_le zero_lt_one ht))
  have hmoment := @hmom (C(ℝ, ℂ)) (by infer_instance) (gibbs p L) hprob X hX A hA
    htail' r hr
  have hXpow : AEMeasurable (fun φ ↦ X φ ^ r) (gibbs p L) := hX.pow_const r
  let τ := translateCM x₀
  have hMP := measurePreserving_translate_gibbs p L hp hLpos x₀
  let Y : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦
    holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (lpBlock j φ)
  have hYle (φ : C(ℝ, ℂ)) : Y φ ≤ X (τ φ) := by
    have hblock :
        (fun y ↦ lpBlock j (⇑φ) (y + x₀)) = lpBlock j (⇑(τ φ)) := by
      funext y
      change lpBlock j (⇑φ) (y + x₀) = lpBlock j (fun z ↦ φ (z + x₀)) y
      exact (lpBlock_comp_add j x₀ (⇑φ) y).symm
    dsimp [Y, X]
    rw [holderNorm0_translate x₀]
    rw [hblock]
    have hsubset : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-10) 10 := by
      intro y hy
      rcases hy with ⟨hlo, hhi⟩
      constructor <;> norm_num at * <;> linarith
    exact holderNorm_mono_set 0 hsubset _
  have hlin :
      (∫⁻ φ, Y φ ^ r ∂gibbs p L) ≤
        ∫⁻ φ, (X (τ φ)) ^ r ∂gibbs p L := by
    apply lintegral_mono
    intro φ
    exact ENNReal.rpow_le_rpow (hYle φ) (le_trans zero_le_one hr)
  have hcomp := hMP.lintegral_comp' hXpow
  have hroot :
      (∫⁻ φ, (X (τ φ)) ^ r ∂gibbs p L) ^ (1 / r) =
        (∫⁻ φ, X φ ^ r ∂gibbs p L) ^ (1 / r) := by
    exact congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / r)) hcomp
  have hbound := calc
      (∫⁻ φ, Y φ ^ r ∂gibbs p L) ^ (1 / r) ≤
          (∫⁻ φ, (X (τ φ)) ^ r ∂gibbs p L) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hlin (by positivity)
      _ = (∫⁻ φ, X φ ^ r ∂gibbs p L) ^ (1 / r) := hroot
      _ ≤ ENNReal.ofReal (Cmoment * A * r ^ (1 / 2 : ℝ)) := hmoment
  have hbound' :
      ENNReal.ofReal (Cmoment * A * r ^ (1 / 2 : ℝ)) ≤
        ENNReal.ofReal (C * Real.sqrt r * N ^ (-(1 / 2 : ℝ)) *
          Real.sqrt (1 + Real.log N)) := by
    apply ENNReal.ofReal_le_ofReal
    dsimp [A, C]
    rw [Real.sqrt_eq_rpow r]
    exact le_of_eq (by ring)
  simpa [Y, N, one_div] using hbound.trans hbound'

private theorem integrable_lpKernelD_local (k : ℕ) (N : ℝ) (hN : 0 < N) :
    Integrable (lpKernelD k N) volume := by
  change Integrable
    (fun x : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * x)) volume
  exact ((lpKernelDeriv k).integrable.comp_mul_left' hN.ne').const_mul
    ((N : ℂ) ^ (k + 1))

private theorem integrable_lpKernelD_mul_bounded (k : ℕ) (N x : ℝ) (hN : 0 < N)
    (f : ℝ → ℂ) (hf : Continuous f) (B : ℝ) (hB : ∀ y, ‖f y‖ ≤ B) :
    Integrable (fun y ↦ lpKernelD k N (x - y) * f y) volume := by
  exact ((integrable_lpKernelD_local k N hN).comp_sub_left x).mul_bdd
    hf.aestronglyMeasurable (Filter.Eventually.of_forall hB)

private theorem lowPassD_sub_of_bounded (k : ℕ) (N : ℝ) (hN : 0 < N)
    (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) (Bf Bg : ℝ)
    (hBf : ∀ y, ‖f y‖ ≤ Bf) (hBg : ∀ y, ‖g y‖ ≤ Bg) (x : ℝ) :
    lowPassD k N (fun y ↦ f y - g y) x = lowPassD k N f x - lowPassD k N g x := by
  unfold lowPassD
  rw [show (fun y : ℝ ↦ lpKernelD k N (x - y) * (f y - g y)) =
      fun y ↦ lpKernelD k N (x - y) * f y - lpKernelD k N (x - y) * g y by
    funext y
    exact mul_sub _ _ _]
  exact integral_sub
    (integrable_lpKernelD_mul_bounded k N x hN f hf Bf hBf)
    (integrable_lpKernelD_mul_bounded k N x hN g hg Bg hBg)

private theorem periodic_lowPass (N : ℝ) (a : ℝ) (f : ℝ → ℂ)
    (hper : Function.Periodic f a) :
    Function.Periodic (lowPass N f) a := by
  intro y
  calc
    lowPass N f (y + a) = lowPass N (fun z ↦ f (z + a)) y :=
      (lowPass_comp_add N a f y).symm
    _ = lowPass N f y := by congr 1; funext z; exact hper z

private theorem continuous_lowPass_of_periodic (N : ℝ) (hN : 0 < N)
    (f : ℝ → ℂ) (T : ℝ) (hT : 0 < T) (hf : Continuous f)
    (hper : Function.Periodic f T) : Continuous (lowPass N f) := by
  obtain ⟨B, _, hB⟩ := exists_bound_of_periodic f hf T hT hper
  have hw := weightedL1_lt_top_of_bound f B hB
  have hfm := hf.aestronglyMeasurable (μ := volume)
  have h := continuous_lowPassD 0 N hN 2 f hfm hw
  have heq : lowPassD 0 N f = lowPass N f := funext (lowPassD_zero N f)
  rw [heq] at h
  exact h

private theorem lpBlockD_two_fattened (j : ℕ) (f : ℝ → ℂ) (T : ℝ)
    (hT : 0 < T) (hf : Continuous f) (hper : Function.Periodic f T)
    (x : ℝ) :
    lpBlockD 2 j f x = lowPassD 2 (2 ^ (j + 2)) (lpBlock j f) x := by
  obtain ⟨B, _, hB⟩ := exists_bound_of_periodic f hf T hT hper
  have hw := weightedL1_lt_top_of_bound f B hB
  have hfm := hf.aestronglyMeasurable (μ := volume)
  cases j with
  | zero =>
      change lowPassD 2 1 f x = lowPassD 2 (2 ^ (0 + 2)) (lowPass 1 f) x
      have h := lowPassD_lowPass_of_le 2 1 4 one_pos (by norm_num) 2 f hfm hw x
      rw [show (2 : ℝ) ^ (0 + 2) = 4 by norm_num]
      exact h.symm
  | succ j =>
      let N : ℝ := 2 ^ (j + 1)
      let M : ℝ := 2 ^ j
      let N' : ℝ := 2 ^ (j + 3)
      have hM : 0 < M := by dsimp [M]; positivity
      have hN : 0 < N := by dsimp [N]; positivity
      have hN' : 0 < N' := by dsimp [N']; positivity
      have hrelN : N' = 4 * N := by
        dsimp [N, N']
        rw [show j + 3 = (j + 1) + 2 by omega, pow_add]
        norm_num
        ring
      have hrelM : N' = 8 * M := by
        dsimp [M, N']
        rw [show j + 3 = j + 3 by rfl, pow_add]
        norm_num
        ring
      have hscaleN : 9 / 8 * N ≤ N' := by
        rw [hrelN]
        nlinarith [hN]
      have hscaleM : 9 / 8 * M ≤ N' := by
        rw [hrelM]
        nlinarith [hM]
      have hlowN := lowPassD_lowPass_of_le 2 N N' hN hscaleN 2 f hfm hw x
      have hlowM := lowPassD_lowPass_of_le 2 M N' hM hscaleM 2 f hfm hw x
      have hcontN := continuous_lowPass_of_periodic N hN f T hT hf hper
      have hcontM := continuous_lowPass_of_periodic M hM f T hT hf hper
      have hperN := periodic_lowPass N T f hper
      have hperM := periodic_lowPass M T f hper
      obtain ⟨BN, _, hBN⟩ := exists_bound_of_periodic (lowPass N f) hcontN T hT hperN
      obtain ⟨BM, _, hBM⟩ := exists_bound_of_periodic (lowPass M f) hcontM T hT hperM
      have hsub := lowPassD_sub_of_bounded 2 N' hN' (lowPass N f) (lowPass M f)
        hcontN hcontM BN BM hBN hBM x
      have htarget : lowPassD 2 N' (lpBlock (j + 1) f) x =
          lowPassD 2 N f x - lowPassD 2 M f x := by
        rw [show lpBlock (j + 1) f = fun y ↦ lowPass N f y - lowPass M f y by
          funext y
          simp [lpBlock, N, M]]
        rw [hsub, hlowN, hlowM]
      change lowPassD 2 N f x - lowPassD 2 M f x = _
      rw [← htarget]

private noncomputable def baseCellWeight (m : ℤ) : ℝ :=
  (1 + |(m : ℝ)|) ^ (-2 : ℝ)

private noncomputable def windowCellWeight (x₀ : ℝ) (m : ℤ) : ℝ :=
  4 * (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ)

private theorem summable_baseCellWeight : Summable baseCellWeight := by
  have hsum : Summable (fun m : ℤ ↦ 1 / |(m : ℝ) + (1 / 2 : ℝ)| ^ (2 : ℝ)) :=
    (Real.summable_one_div_int_add_rpow (1 / 2) 2).2 (by norm_num)
  have hcompare (m : ℤ) : baseCellWeight m ≤
      1 / |(m : ℝ) + (1 / 2 : ℝ)| ^ (2 : ℝ) := by
    have hne : (m : ℝ) + (1 / 2 : ℝ) ≠ 0 := by
      intro hm
      have hm' : (2 * m : ℝ) = -1 := by norm_num at hm ⊢; linarith
      have hm'' : (2 * m : ℤ) = -1 := by exact_mod_cast hm'
      omega
    have habs : 0 < |(m : ℝ) + (1 / 2 : ℝ)| := abs_pos.mpr hne
    have hle : |(m : ℝ) + (1 / 2 : ℝ)| ≤ 1 + |(m : ℝ)| := by
      calc
        |(m : ℝ) + (1 / 2 : ℝ)| ≤ |(m : ℝ)| + |(1 / 2 : ℝ)| := abs_add_le _ _
        _ ≤ 1 + |(m : ℝ)| := by norm_num; linarith [abs_nonneg (m : ℝ)]
    have hpow := Real.rpow_le_rpow_of_nonpos habs hle (by norm_num : (-2 : ℝ) ≤ 0)
    rw [show baseCellWeight m = (1 + |(m : ℝ)|) ^ (-2 : ℝ) by rfl]
    calc
      (1 + |(m : ℝ)|) ^ (-2 : ℝ) ≤ |(m : ℝ) + (1 / 2 : ℝ)| ^ (-2 : ℝ) := hpow
      _ = 1 / |(m : ℝ) + (1 / 2 : ℝ)| ^ (2 : ℝ) := by
        rw [Real.rpow_neg (abs_nonneg _) (2 : ℝ)]
        simp [one_div]
  exact Summable.of_nonneg_of_le (fun m ↦ Real.rpow_nonneg (by positivity) _) hcompare hsum

private theorem windowCellWeight_le_shift (x₀ : ℝ) (k : ℤ)
    (hk : |x₀ - (k : ℝ)| ≤ 1) (m : ℤ) :
    windowCellWeight x₀ m ≤ 16 * baseCellWeight (m - k) := by
  have hu : 0 < 1 + |((m - k : ℤ) : ℝ)| := by positivity
  have hdist : |((m - k : ℤ) : ℝ)| ≤ |x₀ - (m : ℝ)| + 1 := by
    calc
      |((m - k : ℤ) : ℝ)| = |((m : ℝ) - (k : ℝ))| := by norm_num
      _ = |((m : ℝ) - x₀ + (x₀ - (k : ℝ)))| := by congr 1; ring
      _ ≤ |(m : ℝ) - x₀| + |x₀ - (k : ℝ)| := abs_add_le _ _
      _ ≤ |x₀ - (m : ℝ)| + 1 := by rw [abs_sub_comm]; linarith
  have hscale : 1 + |((m - k : ℤ) : ℝ)| ≤ 2 * (1 + |x₀ - (m : ℝ)|) := by
    linarith [abs_nonneg (x₀ - (m : ℝ))]
  have hpow := Real.rpow_le_rpow_of_nonpos hu hscale (by norm_num : (-2 : ℝ) ≤ 0)
  have hpow2 : (2 * (1 + |x₀ - (m : ℝ)|)) ^ (-2 : ℝ) =
      (1 / 4 : ℝ) * (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by positivity) (2 : ℝ), Real.rpow_two,
      Real.rpow_neg (by positivity) (2 : ℝ), Real.rpow_two]
    field_simp
    norm_num
  have hscaled : (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ) ≤
      4 * (1 + |((m - k : ℤ) : ℝ)|) ^ (-2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)
    rw [hpow2] at h
    calc
      (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ) =
          4 * ((1 / 4 : ℝ) * (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ)) := by ring
      _ ≤ 4 * (1 + |((m - k : ℤ) : ℝ)|) ^ (-2 : ℝ) := h
  change 4 * (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ) ≤
    16 * (1 + |((m - k : ℤ) : ℝ)|) ^ (-2 : ℝ)
  calc
    4 * (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ) ≤
        4 * (4 * (1 + |((m - k : ℤ) : ℝ)|) ^ (-2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hscaled (by norm_num)
    _ = 16 * (1 + |((m - k : ℤ) : ℝ)|) ^ (-2 : ℝ) := by ring

private theorem summable_shifted_baseCellWeight (k : ℤ) :
    Summable (fun m : ℤ ↦ baseCellWeight (m - k)) := by
  convert (summable_baseCellWeight.comp_injective (Equiv.addRight (-k)).injective)
    using 1
  funext m
  simp [Equiv.addRight, sub_eq_add_neg]

private theorem windowCellWeight_summable (x₀ : ℝ) :
    Summable (windowCellWeight x₀) := by
  let k : ℤ := ⌊x₀⌋
  have hklo : (k : ℝ) ≤ x₀ := by dsimp [k]; exact Int.floor_le x₀
  have hkhi : x₀ < (k : ℝ) + 1 := by dsimp [k]; exact Int.lt_floor_add_one x₀
  have hdelta : |x₀ - (k : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  exact Summable.of_nonneg_of_le
    (fun m ↦ by dsimp [windowCellWeight]; positivity)
    (fun m ↦ windowCellWeight_le_shift x₀ k hdelta m)
    ((summable_shifted_baseCellWeight k).mul_left 16)

private theorem windowCellWeight_tsum_le (x₀ : ℝ) :
    ∑' m : ℤ, windowCellWeight x₀ m ≤ 16 * ∑' m : ℤ, baseCellWeight m := by
  let k : ℤ := ⌊x₀⌋
  have hklo : (k : ℝ) ≤ x₀ := by dsimp [k]; exact Int.floor_le x₀
  have hkhi : x₀ < (k : ℝ) + 1 := by dsimp [k]; exact Int.lt_floor_add_one x₀
  have hdelta : |x₀ - (k : ℝ)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hsum := (windowCellWeight_summable x₀).tsum_le_tsum
    (fun m ↦ windowCellWeight_le_shift x₀ k hdelta m)
    ((summable_shifted_baseCellWeight k).mul_left 16)
  have hshiftSum :
      (∑' m : ℤ, baseCellWeight (m - k)) = ∑' m : ℤ, baseCellWeight m := by
    simpa [Equiv.addRight, sub_eq_add_neg] using
      (Equiv.addRight (-k)).tsum_eq baseCellWeight
  calc
    ∑' m : ℤ, windowCellWeight x₀ m ≤ ∑' m : ℤ, 16 * baseCellWeight (m - k) := hsum
    _ = 16 * ∑' m : ℤ, baseCellWeight (m - k) := tsum_mul_left
    _ = 16 * ∑' m : ℤ, baseCellWeight m := by rw [hshiftSum]

private noncomputable def cellWeightSum : ℝ :=
  1 + 16 * ∑' m : ℤ, baseCellWeight m

private theorem cellWeightSum_pos : 0 < cellWeightSum := by
  dsimp [cellWeightSum]
  have hnonneg : 0 ≤ ∑' m : ℤ, baseCellWeight m := by
    apply tsum_nonneg
    intro m
    exact Real.rpow_nonneg (by positivity) _
  positivity

private theorem windowCellWeight_ennreal_tsum_le (x₀ : ℝ) :
    ∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m) ≤ ENNReal.ofReal cellWeightSum := by
  have hsumReal := windowCellWeight_tsum_le x₀
  have hnonneg (m : ℤ) : 0 ≤ windowCellWeight x₀ m := by
    dsimp [windowCellWeight]
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg (windowCellWeight_summable x₀)]
  apply ENNReal.ofReal_le_ofReal
  dsimp [cellWeightSum]
  linarith

private theorem moment_of_weighted_cell_tsum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (r : ℝ) (hr : 1 ≤ r) (H : ℤ → Ω → ℝ≥0∞)
    (hHmeas : ∀ m, AEMeasurable (H m) P) (B : ℝ) (hB : 0 ≤ B)
    (hHmoment : ∀ m, (∫⁻ ω, H m ω ^ r ∂P) ^ (1 / r) ≤ ENNReal.ofReal B)
    (x₀ : ℝ) (Y : Ω → ℝ≥0∞) (D : ℝ≥0∞)
    (hY : ∀ᵐ ω ∂P, Y ω ≤
      D * ∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m) * H m ω) :
    (∫⁻ ω, Y ω ^ r ∂P) ^ (1 / r) ≤ D * ENNReal.ofReal (B * cellWeightSum) := by
  let Z : ℕ → Ω → ℝ≥0∞ := fun n ω =>
    ENNReal.ofReal (windowCellWeight x₀ (Equiv.intEquivNat.symm n)) *
      H (Equiv.intEquivNat.symm n) ω
  have hZmeas (n : ℕ) : AEMeasurable (Z n) P := by
    dsimp [Z]
    exact (hHmeas (Equiv.intEquivNat.symm n)).const_mul _
  have hZsum (ω : Ω) : (∑' n, Z n ω) =
      ∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m) * H m ω := by
    exact (Equiv.intEquivNat.symm).tsum_eq
      (fun m ↦ ENNReal.ofReal (windowCellWeight x₀ m) * H m ω)
  have hrootZ :
      (∫⁻ ω, (∑' n, Z n ω) ^ r ∂P) ^ (1 / r) ≤
        ENNReal.ofReal (B * cellWeightSum) := by
    have hMink := lintegral_tsum_rpow_le P r hr Z hZmeas
    have hterm (n : ℕ) :
        (∫⁻ ω, Z n ω ^ r ∂P) ^ (1 / r) ≤
          ENNReal.ofReal (windowCellWeight x₀ (Equiv.intEquivNat.symm n)) *
            ENNReal.ofReal B := by
      let m := Equiv.intEquivNat.symm n
      have hscale : eLpNorm' (Z n) r P =
          ENNReal.ofReal (windowCellWeight x₀ m) * eLpNorm' (H m) r P := by
        dsimp [Z, m]
        exact eLpNorm'_const_mul_ennreal (by linarith : 0 < r)
          (hHmeas m).aestronglyMeasurable
      have hHlp : eLpNorm' (H m) r P ≤ ENNReal.ofReal B := by
        simpa [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using hHmoment m
      calc
        (∫⁻ ω, Z n ω ^ r ∂P) ^ (1 / r) = eLpNorm' (Z n) r P := by
          simp [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
        _ = ENNReal.ofReal (windowCellWeight x₀ m) * eLpNorm' (H m) r P := hscale
        _ ≤ ENNReal.ofReal (windowCellWeight x₀ m) * ENNReal.ofReal B :=
          mul_le_mul_of_nonneg_left hHlp (by positivity)
    have htermSum :
        (∑' n, (∫⁻ ω, Z n ω ^ r ∂P) ^ (1 / r)) ≤
          ENNReal.ofReal (B * cellWeightSum) := by
      calc
        _ ≤ ∑' n, ENNReal.ofReal (windowCellWeight x₀ (Equiv.intEquivNat.symm n)) *
            ENNReal.ofReal B := by
          apply tsum_le_tsum
          intro n
          exact hterm n
        _ = (∑' n, ENNReal.ofReal
            (windowCellWeight x₀ (Equiv.intEquivNat.symm n))) * ENNReal.ofReal B := by
          rw [← ENNReal.tsum_mul_right]
        _ = (∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m)) * ENNReal.ofReal B := by
          congr 1
          exact (Equiv.intEquivNat.symm).tsum_eq
            (fun m ↦ ENNReal.ofReal (windowCellWeight x₀ m))
        _ ≤ ENNReal.ofReal cellWeightSum * ENNReal.ofReal B :=
          mul_le_mul_of_nonneg_right (windowCellWeight_ennreal_tsum_le x₀) (by positivity)
        _ = ENNReal.ofReal (B * cellWeightSum) := by
          rw [ENNReal.ofReal_mul hB]
          ring
    exact hMink.trans htermSum
  have hZmeasSum : AEMeasurable (fun ω ↦ ∑' n, Z n ω) P := AEMeasurable.tsum hZmeas
  have hscale :
      eLpNorm' (fun ω ↦ D * (∑' n, Z n ω)) r P =
        D * eLpNorm' (fun ω ↦ ∑' n, Z n ω) r P :=
    eLpNorm'_const_mul_ennreal (by linarith : 0 < r) hZmeasSum.aestronglyMeasurable
  have hscaleRoot :
      (∫⁻ ω, (D * (∑' n, Z n ω)) ^ r ∂P) ^ (1 / r) =
        D * (∫⁻ ω, (∑' n, Z n ω) ^ r ∂P) ^ (1 / r) := by
    simpa [eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using hscale
  have hpoint : ∀ᵐ ω ∂P, Y ω ^ r ≤ (D * (∑' n, Z n ω)) ^ r := by
    filter_upwards [hY] with ω hω
    rw [hZsum]
    exact ENNReal.rpow_le_rpow hω (le_trans zero_le_one hr)
  calc
    (∫⁻ ω, Y ω ^ r ∂P) ^ (1 / r) ≤
        (∫⁻ ω, (D * (∑' n, Z n ω)) ^ r ∂P) ^ (1 / r) :=
      ENNReal.rpow_le_rpow (lintegral_mono_ae hpoint) (by positivity)
    _ = D * (∫⁻ ω, (∑' n, Z n ω) ^ r ∂P) ^ (1 / r) := hscaleRoot
    _ ≤ D * ENNReal.ofReal (B * cellWeightSum) :=
      mul_le_mul_of_nonneg_left hrootZ (by positivity)

private theorem invSq_weight_le (x₀ x : ℝ) (m : ℤ)
    (hx : x ∈ Set.Icc (x₀ - 1) (x₀ + 1)) :
    (1 + |x - (m : ℝ)|) ^ (-2 : ℝ) ≤ windowCellWeight x₀ m := by
  rcases hx with ⟨hlo, hhi⟩
  have hdelta : |x - x₀| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  have hdist : |x₀ - (m : ℝ)| ≤ |x - (m : ℝ)| + 1 := by
    calc
      |x₀ - (m : ℝ)| = |(x₀ - x) + (x - (m : ℝ))| := by congr 1; ring
      _ ≤ |x₀ - x| + |x - (m : ℝ)| := abs_add_le _ _
      _ ≤ 1 + |x - (m : ℝ)| := by
        rw [abs_sub_comm]
        simpa [add_comm] using add_le_add_left hdelta (|x - (m : ℝ)|)
      _ ≤ |x - (m : ℝ)| + 1 := by rw [add_comm]
  have hu : 0 < 1 + |x₀ - (m : ℝ)| := by positivity
  have hscale : 1 + |x₀ - (m : ℝ)| ≤ 2 * (1 + |x - (m : ℝ)|) := by
    linarith [abs_nonneg (x - (m : ℝ))]
  have hpow := Real.rpow_le_rpow_of_nonpos hu hscale (by norm_num : (-2 : ℝ) ≤ 0)
  have hpow2 : (2 * (1 + |x - (m : ℝ)|)) ^ (-2 : ℝ) =
      (1 / 4 : ℝ) * (1 + |x - (m : ℝ)|) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by positivity) (2 : ℝ), Real.rpow_two,
      Real.rpow_neg (by positivity) (2 : ℝ), Real.rpow_two]
    field_simp
    norm_num
  have hscaled : (1 + |x - (m : ℝ)|) ^ (-2 : ℝ) ≤
      4 * (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 4)
    rw [hpow2] at h
    calc
      (1 + |x - (m : ℝ)|) ^ (-2 : ℝ) =
          4 * ((1 / 4 : ℝ) * (1 + |x - (m : ℝ)|) ^ (-2 : ℝ)) := by ring
      _ ≤ 4 * (1 + |x₀ - (m : ℝ)|) ^ (-2 : ℝ) := h
  simpa [windowCellWeight] using hscaled

private theorem holderNorm_lowPassD_cell_bound (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume → ∀ x₀ : ℝ,
        holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (lowPassD k N f) ≤
          ENNReal.ofReal (C * N ^ k) *
            ∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m) *
              holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) f := by
  obtain ⟨C, hC, hkernel⟩ := norm_lowPassD_le_tsum_window k
  refine ⟨C, hC, ?_⟩
  intro N hN f hf x₀
  let H : ℤ → ℝ≥0∞ := fun m ↦
    holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) f
  have hsum (x : ℝ) (hx : x ∈ Set.Icc (x₀ - 1) (x₀ + 1)) :
      (∑' m : ℤ, ENNReal.ofReal ((1 + |x - (m : ℝ)|) ^ (-2 : ℝ)) * H m) ≤
        ∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m) * H m := by
    apply tsum_le_tsum
    intro m
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (invSq_weight_le x₀ x m hx)) (by positivity)
  rw [holderNorm_zero_eq]
  refine iSup₂_le fun x hx ↦ ?_
  calc
    ‖lowPassD k N f x‖ₑ ≤ ENNReal.ofReal (C * N ^ k) *
        ∑' m : ℤ, ENNReal.ofReal ((1 + |x - (m : ℝ)|) ^ (-2 : ℝ)) * H m := by
      simpa [H] using hkernel N hN f hf x
    _ ≤ ENNReal.ofReal (C * N ^ k) *
        ∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m) * H m :=
      mul_le_mul_of_nonneg_left (hsum x hx) (by positivity)

private theorem holderNorm_lpBlock_cell_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume → ∀ x₀ : ℝ,
        holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (lpBlock j f) ≤
          ENNReal.ofReal C * ∑' m : ℤ,
            ENNReal.ofReal (windowCellWeight x₀ m) *
              holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) f := by
  obtain ⟨C, hC, hlow⟩ := holderNorm_lowPassD_cell_bound 0
  let C' : ℝ := 2 * C
  have hC' : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC', ?_⟩
  intro j f hf x₀
  let S : ℝ≥0∞ := ∑' m : ℤ,
    ENNReal.ofReal (windowCellWeight x₀ m) *
      holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) f
  have hlowPass (N : ℝ) (hN : 1 ≤ N) (x : ℝ)
      (hx : x ∈ Set.Icc (x₀ - 1) (x₀ + 1)) :
      ‖lowPass N f x‖ₑ ≤ ENNReal.ofReal C * S := by
    have heq : lowPassD 0 N f = lowPass N f := funext (lowPassD_zero N f)
    have hholder : holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (lowPass N f) ≤
        ENNReal.ofReal C * S := by
      simpa only [heq, pow_zero, mul_one, S] using hlow N hN f hf x₀
    have hpoint : ‖lowPass N f x‖ₑ ≤
        holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (lowPass N f) := by
      rw [holderNorm_zero_eq]
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    exact hpoint.trans hholder
  cases j with
  | zero =>
      rw [holderNorm_zero_eq]
      refine iSup₂_le fun x hx ↦ ?_
      have h := hlowPass 1 (by norm_num) x hx
      have hcoef : ENNReal.ofReal C ≤ ENNReal.ofReal C' :=
        ENNReal.ofReal_le_ofReal (by dsimp [C']; linarith)
      calc
        ‖lowPass 1 f x‖ₑ ≤ ENNReal.ofReal C * S := h
        _ ≤ ENNReal.ofReal C' * S := mul_le_mul_of_nonneg_right hcoef (by positivity)
  | succ j =>
      rw [holderNorm_zero_eq]
      refine iSup₂_le fun x hx ↦ ?_
      have hN := hlowPass (2 ^ (j + 1)) (one_le_pow₀ (by norm_num)) x hx
      have hM := hlowPass (2 ^ j) (one_le_pow₀ (by norm_num)) x hx
      change ‖lowPass (2 ^ (j + 1)) f x - lowPass (2 ^ j) f x‖ₑ ≤ _
      calc
        _ ≤ ‖lowPass (2 ^ (j + 1)) f x‖ₑ + ‖lowPass (2 ^ j) f x‖ₑ := enorm_sub_le
        _ ≤ ENNReal.ofReal C * S + ENNReal.ofReal C * S := add_le_add hN hM
        _ = (ENNReal.ofReal C + ENNReal.ofReal C) * S := by rw [← add_mul]
        _ = ENNReal.ofReal (C + C) * S := by
          rw [← ENNReal.ofReal_add hC.le hC.le]
        _ = ENNReal.ofReal C' * S := by
          have hCeq : C + C = C' := by dsimp [C']; ring
          rw [hCeq]

/-- The second derivative block inherits the cor-Gaussian moment with two derivatives. -/
theorem moment_lpBlockD_two_gibbs_le (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 10 ≤ L → ∀ j : ℕ, ∀ r : ℝ,
      1 ≤ r → ∀ x₀ : ℝ,
      (∫⁻ φ, holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (lpBlockD 2 j φ) ^ r ∂gibbs p L) ^
          (1 / r) ≤
        ENNReal.ofReal (C * Real.sqrt r * (2 ^ j : ℝ) ^ (3 / 2 : ℝ) *
          Real.sqrt (1 + Real.log (2 ^ j))) := by
  obtain ⟨C₁, hC₁, hmoment₁⟩ := moment_lpBlock_gibbs_le p hp
  obtain ⟨C₂, hC₂, hkernel⟩ := holderNorm_lowPassD_cell_bound 2
  let C : ℝ := 16 * C₂ * C₁ * cellWeightSum
  have hC : 0 < C := by
    have hS := cellWeightSum_pos
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro L hL j r hr x₀
  have hLpos : 0 < L := by linarith
  let T : ℝ := 2 * Real.pi * L
  have hT : 0 < T := by dsimp [T]; positivity
  let N : ℝ := (2 : ℝ) ^ j
  let N' : ℝ := (2 : ℝ) ^ (j + 2)
  have hN : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
  have hN' : 1 ≤ N' := by dsimp [N']; exact one_le_pow₀ (by norm_num)
  have hNpos : 0 < N := by linarith
  have hNrel : N' = 4 * N := by
    dsimp [N, N']
    rw [pow_add]
    norm_num
    ring
  let B : ℝ := C₁ * Real.sqrt r * N ^ (-(1 / 2 : ℝ)) *
    Real.sqrt (1 + Real.log N)
  have hB : 0 ≤ B := by
    dsimp [B]
    have hlog : 0 ≤ Real.log N := Real.log_nonneg hN
    positivity
  let D : ℝ≥0∞ := ENNReal.ofReal (C₂ * N' ^ 2)
  let H : ℤ → C(ℝ, ℂ) → ℝ≥0∞ := fun m φ ↦
    holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1)) (lpBlock j φ)
  let Y : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦
    holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1)) (lpBlockD 2 j φ)
  have hHmeas (m : ℤ) : AEMeasurable (H m) (gibbs p L) := by
    dsimp [H]
    exact aemeasurable_holderNorm_lpBlock_gibbs p L hp hLpos j
      ((m : ℝ) - 1) ((m : ℝ) + 1)
  have hHmoment (m : ℤ) :
      (∫⁻ φ, H m φ ^ r ∂gibbs p L) ^ (1 / r) ≤ ENNReal.ofReal B := by
    have hm := hmoment₁ L hL j r hr (m : ℝ)
    simpa [H, B, N] using hm
  have hY : ∀ᵐ φ ∂gibbs p L, Y φ ≤
      D * ∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m) * H m φ := by
    filter_upwards [ae_periodic_gibbs p L hp hLpos] with φ hper
    have hfcont : Continuous (lpBlock j (⇑φ)) :=
      continuous_lpBlock_of_periodic j φ T hT φ.continuous hper
    have hfmeas : AEStronglyMeasurable (lpBlock j (⇑φ)) volume :=
      hfcont.aestronglyMeasurable
    have hlow := hkernel N' hN' (lpBlock j (⇑φ)) hfmeas x₀
    have heq : lpBlockD 2 j (⇑φ) = lowPassD 2 N' (lpBlock j (⇑φ)) := by
      funext x
      exact lpBlockD_two_fattened j (⇑φ) T hT φ.continuous hper x
    dsimp [Y, D, H]
    rw [heq]
    simpa [N'] using hlow
  have hroot := moment_of_weighted_cell_tsum (gibbs p L) r hr H hHmeas B hB
    hHmoment x₀ Y D hY
  have hpow : N ^ (2 : ℝ) * N ^ (-(1 / 2 : ℝ)) = N ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    ring
  have hN2 : N ^ (2 : ℕ) = N ^ (2 : ℝ) :=
    (Real.rpow_natCast N 2).symm
  have hpowNat : N ^ 2 * N ^ (-(1 / 2 : ℝ)) = N ^ (3 / 2 : ℝ) := by
    rw [hN2, hpow]
  have hscalar : (C₂ * N' ^ 2) * (B * cellWeightSum) =
      C * Real.sqrt r * N ^ (3 / 2 : ℝ) * Real.sqrt (1 + Real.log N) := by
    calc
      (C₂ * N' ^ 2) * (B * cellWeightSum) =
          C₂ * 16 * N ^ 2 *
            (C₁ * Real.sqrt r * N ^ (-(1 / 2 : ℝ)) *
              Real.sqrt (1 + Real.log N) * cellWeightSum) := by
        rw [hNrel]
        ring
      _ = C * Real.sqrt r * N ^ (3 / 2 : ℝ) * Real.sqrt (1 + Real.log N) := by
        rw [Real.sqrt_eq_rpow r]
        calc
          C₂ * 16 * N ^ 2 *
              (C₁ * r ^ (1 / 2 : ℝ) * N ^ (-(1 / 2 : ℝ)) *
                Real.sqrt (1 + Real.log N) * cellWeightSum) =
              C₂ * 16 * C₁ * cellWeightSum * r ^ (1 / 2 : ℝ) *
                (N ^ 2 * N ^ (-(1 / 2 : ℝ))) *
                Real.sqrt (1 + Real.log N) := by ring
          _ = C * r ^ (1 / 2 : ℝ) * N ^ (3 / 2 : ℝ) *
                Real.sqrt (1 + Real.log N) := by
            rw [hpowNat]
            dsimp [C]
            ring
  have hBsum : 0 ≤ B * cellWeightSum := mul_nonneg hB cellWeightSum_pos.le
  have hbound : D * ENNReal.ofReal (B * cellWeightSum) ≤
      ENNReal.ofReal (C * Real.sqrt r * N ^ (3 / 2 : ℝ) *
        Real.sqrt (1 + Real.log N)) := by
    change ENNReal.ofReal (C₂ * N' ^ 2) * ENNReal.ofReal (B * cellWeightSum) ≤ _
    exact le_of_eq <| calc
      ENNReal.ofReal (C₂ * N' ^ 2) * ENNReal.ofReal (B * cellWeightSum) =
          ENNReal.ofReal ((C₂ * N' ^ 2) * (B * cellWeightSum)) :=
        (ENNReal.ofReal_mul (show 0 ≤ C₂ * N' ^ 2 by positivity)).symm
      _ = ENNReal.ofReal (C * Real.sqrt r * N ^ (3 / 2 : ℝ) *
          Real.sqrt (1 + Real.log N)) := by rw [hscalar]
  simpa [Y, N] using hroot.trans hbound

private theorem holderNorm_nlsNonlin_le (p : ℝ) (hp : 1 ≤ p) (I : Set ℝ)
    (f : ℝ → ℂ) :
    holderNorm 0 I (fun x ↦ nlsNonlin p (f x)) ≤ (holderNorm 0 I f) ^ p := by
  rw [holderNorm_zero_eq, holderNorm_zero_eq]
  refine iSup₂_le fun x hx ↦ ?_
  have hnorm : ‖nlsNonlin p (f x)‖ₑ = ‖f x‖ₑ ^ p := by
    rw [← ofReal_norm, norm_nlsNonlin p hp, ← ENNReal.ofReal_rpow_of_nonneg
      (norm_nonneg (f x)) (by linarith : 0 ≤ p), ofReal_norm]
  calc
    ‖nlsNonlin p (f x)‖ₑ = ‖f x‖ₑ ^ p := hnorm
    _ ≤ (⨆ y ∈ I, ‖f y‖ₑ) ^ p :=
      ENNReal.rpow_le_rpow (le_iSup_of_le x (le_iSup_of_le hx le_rfl)) (by linarith)

private theorem aemeasurable_holderNorm_nlsNonlin (p : ℝ) (hp : 1 ≤ p) (L a b : ℝ) :
    AEMeasurable
      (fun φ : C(ℝ, ℂ) ↦ holderNorm 0 (Set.Icc a b)
        (fun y ↦ nlsNonlin p (φ y))) (gibbs p L) := by
  let F : C(ℂ, ℂ) := ⟨nlsNonlin p, continuous_nlsNonlin p hp⟩
  have hF : Continuous (fun φ : C(ℝ, ℂ) ↦ F.comp φ) :=
    ContinuousMap.continuous_postcomp F
  change AEMeasurable (fun φ ↦ holderNorm 0 (Set.Icc a b) (F.comp φ)) _
  exact ((measurable_holderNorm 0 a b).comp hF.measurable).aemeasurable

/-- The nonlinear input has the source's polynomial moment under `gibbs p L`. -/
theorem moment_lpBlock_nonlin_gibbs_le (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 10 ≤ L → ∀ j : ℕ, ∀ r : ℝ,
      1 ≤ r → ∀ x₀ : ℝ,
      (∫⁻ φ, holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1))
          (lpBlock j fun y ↦ nlsNonlin p (φ y)) ^ r ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (C * r ^ (2 * p / (p + 3))) := by
  obtain ⟨Ctail, ctail, hCtail, hctail, htail⟩ := gibbs_tail_estimate p hp
  let κ : ℝ := 2 / (p + 3)
  have hden : 0 < p + 3 := by linarith
  have hκ : 0 < κ := by dsimp [κ]; positivity
  obtain ⟨Cmoment, hCmoment, hmom⟩ :=
    lintegral_rpow_le_of_tail κ Ctail ctail hκ hCtail hctail
  obtain ⟨Ckernel, hCkernel, hkernel⟩ := holderNorm_lpBlock_cell_bound
  let A : ℝ := Ctail * (Real.log 10 + 1) ^ κ
  let K : ℝ := Cmoment * A * p ^ κ
  let C : ℝ := Ckernel * K ^ p * cellWeightSum
  have hA : 0 < A := by
    dsimp [A]
    have hlog : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    positivity
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hC : 0 < C := by
    have hS := cellWeightSum_pos
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro L hL j r hr x₀
  have hLpos : 0 < L := by linarith
  let X : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦ holderNorm 0 (Set.Icc (-10) 10) φ
  have hX : AEMeasurable X (gibbs p L) := by
    dsimp [X]
    exact (measurable_holderNorm 0 (-10) 10).aemeasurable
  have hprob : IsProbabilityMeasure (gibbs p L) :=
    (gibbs_characterization p L hp hLpos).1
  have htail' : ∀ t : ℝ, 1 ≤ t →
      gibbs p L {φ | ENNReal.ofReal (A * t ^ κ) ≤ X φ} ≤
        ENNReal.ofReal (Ctail * Real.exp (-ctail * t)) := by
    intro t ht
    have htpos : 0 < t := by linarith
    have hlog : 0 ≤ Real.log 10 := Real.log_nonneg (by norm_num)
    have harg : 0 ≤ Real.log 10 + t := by positivity
    have hargle : Real.log 10 + t ≤ (Real.log 10 + 1) * t := by nlinarith
    have hpow := Real.rpow_le_rpow harg hargle hκ.le
    have hmul : ((Real.log 10 + 1) * t) ^ κ =
        (Real.log 10 + 1) ^ κ * t ^ κ :=
      Real.mul_rpow (by positivity) htpos.le
    have hthreshold : Ctail * (Real.log 10 + t) ^ κ ≤ A * t ^ κ := by
      calc
        Ctail * (Real.log 10 + t) ^ κ ≤
            Ctail * ((Real.log 10 + 1) * t) ^ κ :=
          mul_le_mul_of_nonneg_left hpow hCtail.le
        _ = A * t ^ κ := by
          rw [hmul]
          dsimp [A]
          ring
    have hsubset : {φ | ENNReal.ofReal (A * t ^ κ) ≤ X φ} ⊆
        {φ | ENNReal.ofReal (Ctail * (Real.log 10 + t) ^ κ) ≤ X φ} := by
      intro φ hφ
      exact ENNReal.ofReal_le_ofReal hthreshold |>.trans hφ
    exact (measure_mono hsubset).trans (htail 10 (by norm_num) t ht L hL)
  have hmomentX := @hmom (C(ℝ, ℂ)) (by infer_instance) (gibbs p L) hprob X hX A hA
    htail'
  let s : ℝ := p * r
  have hs : 1 ≤ s := by
    dsimp [s]
    calc
      1 ≤ p := hp.le
      _ = p * 1 := by ring
      _ ≤ p * r := mul_le_mul_of_nonneg_left hr (by linarith)
  have hspos : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hbaseMoment := hmomentX s hs
  let Xpower : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦ X φ ^ s
  have hXpower : AEMeasurable Xpower (gibbs p L) := hX.pow_const s
  have hXroot :
      (∫⁻ φ, X φ ^ s ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (K ^ p * r ^ (κ * p)) := by
    have hexp : (1 / s) * p = 1 / r := by
      dsimp [s]
      field_simp [ne_of_gt (mul_pos (lt_trans zero_lt_one hp) (by linarith : 0 < r))]
    have hpowEq :
        (∫⁻ φ, X φ ^ s ∂gibbs p L) ^ (1 / r) =
          ((∫⁻ φ, X φ ^ s ∂gibbs p L) ^ (1 / s)) ^ p := by
      calc
        _ = (∫⁻ φ, X φ ^ s ∂gibbs p L) ^ ((1 / s) * p) := by rw [hexp]
        _ = _ := by rw [ENNReal.rpow_mul]
    calc
      (∫⁻ φ, X φ ^ s ∂gibbs p L) ^ (1 / r) =
          ((∫⁻ φ, X φ ^ s ∂gibbs p L) ^ (1 / s)) ^ p := hpowEq
      _ ≤ (ENNReal.ofReal (Cmoment * A * s ^ κ)) ^ p :=
        ENNReal.rpow_le_rpow hbaseMoment (by linarith)
      _ = ENNReal.ofReal ((Cmoment * A * s ^ κ) ^ p) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith)]
      _ = ENNReal.ofReal (K ^ p * r ^ (κ * p)) := by
        congr 1
        have hsPow : s ^ κ = p ^ κ * r ^ κ := by
          dsimp [s]
          exact Real.mul_rpow (by linarith) (by linarith)
        have hKr : Cmoment * A * s ^ κ = K * r ^ κ := by
          rw [hsPow]
          dsimp [K]
          ring
        rw [hKr, Real.mul_rpow hK.le (Real.rpow_nonneg (by linarith : 0 ≤ r) κ)]
        dsimp [K]
        rw [← Real.rpow_mul (by linarith : 0 ≤ r)]
  have hCnl : K ^ p * r ^ (κ * p) = K ^ p * r ^ (2 * p / (p + 3)) := by
    congr 2
    dsimp [κ]
    field_simp [ne_of_gt hden]
  have hBnl : 0 ≤ K ^ p * r ^ (2 * p / (p + 3)) := by positivity
  have hBnlMoment (m : ℤ) :
      (∫⁻ φ, (holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1))
        (fun y ↦ nlsNonlin p (φ y))) ^ r ∂gibbs p L) ^ (1 / r) ≤
          ENNReal.ofReal (K ^ p * r ^ (2 * p / (p + 3))) := by
    let τ : C(ℝ, ℂ) → C(ℝ, ℂ) := translateCM (m : ℝ)
    have hMP := measurePreserving_translate_gibbs p L hp hLpos (m : ℝ)
    have hpoint (φ : C(ℝ, ℂ)) :
        holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1))
          (fun y ↦ nlsNonlin p (φ y)) ^ r ≤ (X (τ φ)) ^ s := by
      have hlocal :
          holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1))
            (fun y ↦ nlsNonlin p (φ y)) ≤ (X (τ φ)) ^ p := by
        rw [holderNorm0_translate (m : ℝ)]
        have hfun : (fun y ↦ nlsNonlin p (φ (y + (m : ℝ)))) =
            (fun y ↦ nlsNonlin p ((τ φ) y)) := by
          funext y
          rfl
        rw [hfun]
        have hsub : Set.Icc (-1 : ℝ) 1 ⊆ Set.Icc (-10) 10 := by
          intro y hy
          rcases hy with ⟨hlo, hhi⟩
          constructor <;> norm_num at * <;> linarith
        calc
          holderNorm 0 (Set.Icc (-1) 1) (fun y ↦ nlsNonlin p ((τ φ) y)) ≤
              holderNorm 0 (Set.Icc (-10) 10) (fun y ↦ nlsNonlin p ((τ φ) y)) :=
            holderNorm_mono_set 0 hsub _
          _ ≤ (holderNorm 0 (Set.Icc (-10) 10) (τ φ)) ^ p :=
            holderNorm_nlsNonlin_le p hp.le (Set.Icc (-10) 10) (τ φ)
      calc
        _ ≤ ((X (τ φ)) ^ p) ^ r :=
          ENNReal.rpow_le_rpow hlocal (by linarith)
        _ = (X (τ φ)) ^ s := by
          rw [← ENNReal.rpow_mul]
    have hlin :
        (∫⁻ φ, holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1))
            (fun y ↦ nlsNonlin p (φ y)) ^ r ∂gibbs p L) ≤
          ∫⁻ φ, X (τ φ) ^ s ∂gibbs p L := by
      apply lintegral_mono
      exact hpoint
    have hcomp := hMP.lintegral_comp' hXpower
    calc
      _ ≤ (∫⁻ φ, X (τ φ) ^ s ∂gibbs p L) ^ (1 / r) :=
        ENNReal.rpow_le_rpow hlin (by positivity)
      _ = (∫⁻ φ, X φ ^ s ∂gibbs p L) ^ (1 / r) := by
        exact congrArg (fun z : ℝ≥0∞ ↦ z ^ (1 / r)) hcomp
      _ ≤ ENNReal.ofReal (K ^ p * r ^ (2 * p / (p + 3))) := by
        rw [← hCnl]
        exact hXroot
  let H : ℤ → C(ℝ, ℂ) → ℝ≥0∞ := fun m φ ↦
    holderNorm 0 (Set.Icc ((m : ℝ) - 1) ((m : ℝ) + 1))
      (fun y ↦ nlsNonlin p (φ y))
  have hHmeas (m : ℤ) : AEMeasurable (H m) (gibbs p L) := by
    dsimp [H]
    exact aemeasurable_holderNorm_nlsNonlin p (by linarith) L
      ((m : ℝ) - 1) ((m : ℝ) + 1)
  have hHmoment (m : ℤ) :
      (∫⁻ φ, H m φ ^ r ∂gibbs p L) ^ (1 / r) ≤
        ENNReal.ofReal (K ^ p * r ^ (2 * p / (p + 3))) := by
    simpa [H] using hBnlMoment m
  let Y : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦
    holderNorm 0 (Set.Icc (x₀ - 1) (x₀ + 1))
      (lpBlock j fun y ↦ nlsNonlin p (φ y))
  have hY : ∀ᵐ φ ∂gibbs p L, Y φ ≤
      ENNReal.ofReal Ckernel *
        ∑' m : ℤ, ENNReal.ofReal (windowCellWeight x₀ m) * H m φ := by
    filter_upwards with φ
    have hf : AEStronglyMeasurable (fun y ↦ nlsNonlin p (φ y)) volume :=
      ((continuous_nlsNonlin p hp.le).comp φ.continuous).aestronglyMeasurable
    simpa [Y, H] using hkernel j (fun y ↦ nlsNonlin p (φ y)) hf x₀
  have hroot := moment_of_weighted_cell_tsum (gibbs p L) r hr H hHmeas
    (K ^ p * r ^ (2 * p / (p + 3))) hBnl hHmoment x₀ Y
    (ENNReal.ofReal Ckernel) hY
  have hbound : ENNReal.ofReal Ckernel *
      ENNReal.ofReal ((K ^ p * r ^ (2 * p / (p + 3))) * cellWeightSum) ≤
        ENNReal.ofReal (C * r ^ (2 * p / (p + 3))) := by
    exact le_of_eq <| calc
      ENNReal.ofReal Ckernel *
          ENNReal.ofReal ((K ^ p * r ^ (2 * p / (p + 3))) * cellWeightSum) =
          ENNReal.ofReal (Ckernel *
            ((K ^ p * r ^ (2 * p / (p + 3))) * cellWeightSum)) :=
        (ENNReal.ofReal_mul hCkernel.le).symm
      _ = ENNReal.ofReal (C * r ^ (2 * p / (p + 3))) := by
        congr 1
        dsimp [C]
        ring
  simpa [Y] using hroot.trans hbound

end InfiniteVolume

end
