module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Proof of the frozen statement `InfiniteVolume.kolmogorov_continuity_estimate`

Implementation module for `InfiniteVolume/Frozen/Prelim/Kolmogorov.lean`. It exports
`InfiniteVolume.Prelim.kolmogorov_continuity_estimate` with exactly the type of the frozen
statement.

Only the frozen file imports this module, and the module never imports the frozen file.
-/

public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace InfiniteVolume.Prelim

universe u v

private def dyadicPoint (n j : ℕ) (hj : j ≤ 2 ^ n) : unitInterval :=
  ⟨(j : ℝ) / (2 : ℝ) ^ n, by
    constructor
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      simpa using (show (j : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) by exact_mod_cast hj)⟩

private lemma dyadicPoint_coe (n j : ℕ) (hj : j ≤ 2 ^ n) :
    (dyadicPoint n j hj : ℝ) = (j : ℝ) / (2 : ℝ) ^ n := rfl

private def dyadicIncrement {E : Type v} [NormedAddCommGroup E]
    (f : unitInterval → E) (n : ℕ) (j : Fin (Nat.pow 2 n)) : ENNReal :=
  ‖f (dyadicPoint n j.val (Nat.le_of_lt j.isLt)) -
    f (dyadicPoint n j.val.succ (Nat.succ_le_of_lt j.isLt))‖ₑ

private def dyadicMaximum {E : Type v} [NormedAddCommGroup E]
    (f : unitInterval → E) (n : ℕ) : ENNReal :=
  ⨆ j : Fin (Nat.pow 2 n), dyadicIncrement f n j

private def dyadicWeight (α : ℝ) (n : ℕ) : ENNReal :=
  ENNReal.ofReal (((2 : ℝ) ^ n) ^ α)

private def dyadicSeries {E : Type v} [NormedAddCommGroup E]
    (α : ℝ) (f : unitInterval → E) : ENNReal :=
  ∑' n, dyadicWeight α n * dyadicMaximum f n

private def dyadicFloorIndex (n : ℕ) (t : unitInterval) : ℕ :=
  Nat.floor ((t : ℝ) * (2 : ℝ) ^ n)

private lemma dyadicFloorIndex_le (n : ℕ) (t : unitInterval) :
    dyadicFloorIndex n t ≤ 2 ^ n := by
  apply Nat.floor_le_of_le
  calc
    (t : ℝ) * (2 : ℝ) ^ n ≤ 1 * (2 : ℝ) ^ n :=
      mul_le_mul_of_nonneg_right t.property.2 (by positivity)
    _ = ((2 ^ n : ℕ) : ℝ) := by simp

private def dyadicApprox (n : ℕ) (t : unitInterval) : unitInterval :=
  dyadicPoint n (dyadicFloorIndex n t) (dyadicFloorIndex_le n t)

private lemma dyadicApprox_coe (n : ℕ) (t : unitInterval) :
    (dyadicApprox n t : ℝ) = (dyadicFloorIndex n t : ℝ) / (2 : ℝ) ^ n := rfl

private lemma dyadicApprox_le (n : ℕ) (t : unitInterval) :
    (dyadicApprox n t : ℝ) ≤ t := by
  rw [dyadicApprox_coe]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ n)).2
  exact Nat.floor_le (mul_nonneg t.property.1 (by positivity))

private lemma dyadicApprox_error_lt (n : ℕ) (t : unitInterval) :
    (t : ℝ) - (dyadicApprox n t : ℝ) < 1 / (2 : ℝ) ^ n := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfloor : (t : ℝ) * (2 : ℝ) ^ n < (dyadicFloorIndex n t : ℝ) + 1 := by
    exact Nat.lt_floor_add_one _
  rw [dyadicApprox_coe]
  rw [sub_lt_iff_lt_add]
  rw [← add_div]
  apply (lt_div_iff₀ hp).2
  nlinarith

private lemma dyadicApprox_tendsto (t : unitInterval) :
    Tendsto (fun n : ℕ => dyadicApprox n t) atTop (𝓝 t) := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  apply Metric.tendsto_atTop.2
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun n hn => ?_⟩
  have hn' := hN n hn
  have hgap : |(dyadicApprox n t : ℝ) - t| < (1 / 2 : ℝ) ^ n := by
    rw [abs_of_nonpos (sub_nonpos.mpr (dyadicApprox_le n t))]
    simpa [one_div, inv_pow] using dyadicApprox_error_lt n t
  calc
    dist (dyadicApprox n t) t = |(dyadicApprox n t : ℝ) - t| := by
      rw [Subtype.dist_eq, Real.dist_eq]
    _ < (1 / 2 : ℝ) ^ n := hgap
    _ < ε := hn'

private lemma dyadicFloorIndex_succ_bounds (n : ℕ) (t : unitInterval) :
    2 * dyadicFloorIndex n t ≤ dyadicFloorIndex (n + 1) t ∧
      dyadicFloorIndex (n + 1) t ≤ 2 * dyadicFloorIndex n t + 1 := by
  let k := dyadicFloorIndex n t
  let l := dyadicFloorIndex (n + 1) t
  have hk0 : 0 ≤ (t : ℝ) * (2 : ℝ) ^ n := mul_nonneg t.property.1 (by positivity)
  have hx : (k : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ n := by
    exact Nat.floor_le hk0
  have hx' : (t : ℝ) * (2 : ℝ) ^ n < (k : ℝ) + 1 := by
    exact Nat.lt_floor_add_one _
  have hl0 : 0 ≤ (t : ℝ) * (2 : ℝ) ^ (n + 1) := mul_nonneg t.property.1 (by positivity)
  have hpow : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ]; ring
  have hlow : (2 * k : ℕ) ≤ l := by
    apply (Nat.le_floor_iff hl0).2
    rw [Nat.cast_mul, hpow]
    have hxmul := mul_le_mul_of_nonneg_left hx (by norm_num : (0 : ℝ) ≤ 2)
    have heq : 2 * ((t : ℝ) * (2 : ℝ) ^ n) = (t : ℝ) * (2 * (2 : ℝ) ^ n) := by ring
    change 2 * (k : ℝ) ≤ (t : ℝ) * (2 * (2 : ℝ) ^ n)
    exact hxmul.trans_eq heq
  have hhigh : l < 2 * k + 2 := by
    apply (Nat.floor_lt hl0).2
    rw [hpow]
    push_cast
    have hxmul := mul_lt_mul_of_pos_left hx' (by norm_num : (0 : ℝ) < 2)
    have heq : 2 * ((t : ℝ) * (2 : ℝ) ^ n) = (t : ℝ) * (2 * (2 : ℝ) ^ n) := by ring
    calc
      (t : ℝ) * (2 * (2 : ℝ) ^ n) = 2 * ((t : ℝ) * (2 : ℝ) ^ n) := heq.symm
      _ < 2 * ((k : ℝ) + 1) := hxmul
      _ = 2 * (k : ℝ) + 2 := by ring
  constructor
  · simpa [k, l] using hlow
  · omega

private lemma dyadicApprox_succ_increment_le {E : Type v} [NormedAddCommGroup E]
    (f : unitInterval → E) (n : ℕ) (t : unitInterval) :
    ‖f (dyadicApprox (n + 1) t) - f (dyadicApprox n t)‖ₑ ≤
      dyadicMaximum f (n + 1) := by
  let k := dyadicFloorIndex n t
  let l := dyadicFloorIndex (n + 1) t
  have hkl := dyadicFloorIndex_succ_bounds n t
  change 2 * k ≤ l ∧ l ≤ 2 * k + 1 at hkl
  by_cases heq : l = 2 * k
  · have hsame : dyadicApprox (n + 1) t = dyadicApprox n t := by
      apply Subtype.ext
      rw [dyadicApprox_coe, dyadicApprox_coe]
      change (l : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n
      rw [heq, pow_succ]
      push_cast
      field_simp
    simp [hsame]
  have hl : l = 2 * k + 1 := by omega
  have hidx : 2 * k ≤ 2 ^ (n + 1) := by
    have hk := dyadicFloorIndex_le n t
    rw [pow_succ]
    omega
  have hidxlt : 2 * k < 2 ^ (n + 1) := by
    have hlmax := dyadicFloorIndex_le (n + 1) t
    change l ≤ 2 ^ (n + 1) at hlmax
    rw [hl] at hlmax
    omega
  have hcoarse : dyadicApprox n t = dyadicPoint (n + 1) (2 * k) hidx := by
    apply Subtype.ext
    rw [dyadicApprox_coe, dyadicPoint_coe]
    change (k : ℝ) / (2 : ℝ) ^ n = (2 * k : ℕ) / (2 : ℝ) ^ (n + 1)
    rw [pow_succ]
    push_cast
    field_simp
  have hfine : dyadicApprox (n + 1) t =
      dyadicPoint (n + 1) l (dyadicFloorIndex_le (n + 1) t) := rfl
  rw [hcoarse, hfine]
  let j : Fin (2 ^ (n + 1)) := ⟨2 * k, hidxlt⟩
  have hval :
      ‖f (dyadicPoint (n + 1) l (dyadicFloorIndex_le (n + 1) t)) -
          f (dyadicPoint (n + 1) (2 * k) hidx)‖ₑ = dyadicIncrement f (n + 1) j := by
    simp only [dyadicIncrement, j, hl]
    rw [← enorm_neg]
    congr 1
    abel
  calc
    ‖f (dyadicPoint (n + 1) l (dyadicFloorIndex_le (n + 1) t)) -
        f (dyadicPoint (n + 1) (2 * k) hidx)‖ₑ = dyadicIncrement f (n + 1) j := hval
    _ ≤ dyadicMaximum f (n + 1) := le_iSup (fun i => dyadicIncrement f (n + 1) i) j

private lemma dyadicApprox_finite_chain {E : Type v} [NormedAddCommGroup E]
    (f : unitInterval → E) (t : unitInterval) (D : ℕ → ENNReal)
    (hD : ∀ n, dyadicMaximum f n ≤ D n) (n m : ℕ) :
    ‖f (dyadicApprox (n + m) t) - f (dyadicApprox n t)‖ₑ ≤
      ∑ k ∈ Finset.range m, D (n + k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, Finset.sum_range_succ]
    calc
      ‖f (dyadicApprox (n + m + 1) t) - f (dyadicApprox n t)‖ₑ =
          ‖(f (dyadicApprox (n + m + 1) t) - f (dyadicApprox (n + m) t)) +
            (f (dyadicApprox (n + m) t) - f (dyadicApprox n t))‖ₑ := by
        congr 1
        abel
      _ ≤ ‖f (dyadicApprox (n + m + 1) t) - f (dyadicApprox (n + m) t)‖ₑ +
          ‖f (dyadicApprox (n + m) t) - f (dyadicApprox n t)‖ₑ := enorm_add_le _ _
      _ ≤ D (n + m + 1) + ∑ k ∈ Finset.range m, D (n + k + 1) :=
        add_le_add (dyadicApprox_succ_increment_le f (n + m) t |>.trans (hD (n + m + 1))) ih
      _ = ∑ k ∈ Finset.range m, D (n + k + 1) + D (n + m + 1) := by
        ac_rfl

private lemma dyadicApprox_tail_bound {E : Type v} [NormedAddCommGroup E]
    (f : unitInterval → E) (hf : Continuous f) (t : unitInterval) (D : ℕ → ENNReal)
    (hD : ∀ n, dyadicMaximum f n ≤ D n) (n : ℕ) :
    ‖f t - f (dyadicApprox n t)‖ₑ ≤ ∑' k, D (n + k + 1) := by
  let g : ℕ → ENNReal := fun m =>
    ‖f (dyadicApprox (n + m) t) - f (dyadicApprox n t)‖ₑ
  have hidx : Tendsto (fun m : ℕ => n + m) atTop atTop := by
    simpa [Nat.add_comm] using (tendsto_add_atTop_nat n)
  have happrox : Tendsto (fun m : ℕ => dyadicApprox (n + m) t) atTop (𝓝 t) :=
    (dyadicApprox_tendsto t).comp hidx
  have hpath : Tendsto (fun m : ℕ => f (dyadicApprox (n + m) t)) atTop (𝓝 (f t)) :=
    hf.continuousAt.tendsto.comp happrox
  have hnorm : Tendsto g atTop (𝓝 ‖f t - f (dyadicApprox n t)‖ₑ) := by
    simpa [g, Function.comp_def] using
      (continuous_enorm.tendsto (f t - f (dyadicApprox n t))).comp
        (hpath.sub tendsto_const_nhds)
  apply le_of_tendsto' hnorm
  intro m
  exact (dyadicApprox_finite_chain f t D hD n m).trans
    (sum_le_tsum (Finset.range m))

private lemma dyadicFloorIndex_mono (n : ℕ) {s t : unitInterval} (hst : s ≤ t) :
    dyadicFloorIndex n s ≤ dyadicFloorIndex n t := by
  apply Nat.floor_mono
  exact mul_le_mul_of_nonneg_right (show (s : ℝ) ≤ t from hst) (by positivity)

private lemma dyadicFloorIndex_close (n : ℕ) {s t : unitInterval}
    (hδ : (t : ℝ) - s ≤ 1 / (2 : ℝ) ^ n) :
    dyadicFloorIndex n t ≤ dyadicFloorIndex n s + 1 := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hmul : ((t : ℝ) - s) * (2 : ℝ) ^ n ≤ 1 := by
    calc
      ((t : ℝ) - s) * (2 : ℝ) ^ n ≤ (1 / (2 : ℝ) ^ n) * (2 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hδ (by positivity)
      _ = 1 := by field_simp
  have hxy : (t : ℝ) * (2 : ℝ) ^ n ≤ (s : ℝ) * (2 : ℝ) ^ n + 1 := by
    calc
      (t : ℝ) * (2 : ℝ) ^ n = (s : ℝ) * (2 : ℝ) ^ n +
          ((t : ℝ) - s) * (2 : ℝ) ^ n := by ring
      _ ≤ (s : ℝ) * (2 : ℝ) ^ n + 1 := by nlinarith [hmul]
  calc
    dyadicFloorIndex n t ≤ Nat.floor ((s : ℝ) * (2 : ℝ) ^ n + 1) := by
      apply Nat.floor_mono
      exact hxy
    _ = dyadicFloorIndex n s + 1 := by
      change Nat.floor ((s : ℝ) * (2 : ℝ) ^ n + 1) =
        Nat.floor ((s : ℝ) * (2 : ℝ) ^ n) + 1
      exact Nat.floor_add_one (mul_nonneg s.property.1 (by positivity))

private lemma dyadicGrid_pair_le {E : Type v} [NormedAddCommGroup E]
    (f : unitInterval → E) (n j k : ℕ) (hj : j ≤ 2 ^ n) (hk : k ≤ 2 ^ n)
    (hjk : j ≤ k) (hclose : k ≤ j + 1) :
    ‖f (dyadicPoint n k hk) - f (dyadicPoint n j hj)‖ₑ ≤ dyadicMaximum f n := by
  by_cases hEq : k = j
  · subst k
    simp
  have hsucc : k = j + 1 := by omega
  have hjlt : j < 2 ^ n := by omega
  let i : Fin (2 ^ n) := ⟨j, hjlt⟩
  have hnorm :
      ‖f (dyadicPoint n k hk) - f (dyadicPoint n j hj)‖ₑ = dyadicIncrement f n i := by
    simp only [dyadicIncrement, i, hsucc]
    rw [← enorm_neg]
    congr 1
    abel
  calc
    ‖f (dyadicPoint n k hk) - f (dyadicPoint n j hj)‖ₑ = dyadicIncrement f n i := hnorm
    _ ≤ dyadicMaximum f n := le_iSup (fun m => dyadicIncrement f n m) i

private lemma dyadicApprox_pair_le {E : Type v} [NormedAddCommGroup E]
    (f : unitInterval → E) (n : ℕ) {s t : unitInterval} (hst : s < t)
    (hδ : (t : ℝ) - s ≤ 1 / (2 : ℝ) ^ n) :
    ‖f (dyadicApprox n t) - f (dyadicApprox n s)‖ₑ ≤ dyadicMaximum f n := by
  let j := dyadicFloorIndex n s
  let k := dyadicFloorIndex n t
  have hj : j ≤ 2 ^ n := dyadicFloorIndex_le n s
  have hk : k ≤ 2 ^ n := dyadicFloorIndex_le n t
  have hjk : j ≤ k := dyadicFloorIndex_mono n hst.le
  have hclose : k ≤ j + 1 := dyadicFloorIndex_close n hδ
  change ‖f (dyadicPoint n k hk) - f (dyadicPoint n j hj)‖ₑ ≤ dyadicMaximum f n
  exact dyadicGrid_pair_le f n j k hj hk hjk hclose

private lemma dyadic_scale_exists {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) < δ ∧ δ ≤ (1 / 2 : ℝ) ^ n := by
  have hpow : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hpow.eventually (Iio_mem_nhds hδ0))
  let hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m < δ := ⟨N, hN N le_rfl⟩
  let k := Nat.find hex
  have hk : (1 / 2 : ℝ) ^ k < δ := Nat.find_spec hex
  have hkpos : 0 < k := by
    by_contra h
    have hzero : k = 0 := Nat.eq_zero_of_not_pos h
    rw [hzero] at hk
    norm_num at hk
    exact (not_lt_of_ge hδ1) hk
  have hk0 : k ≠ 0 := Nat.ne_of_gt hkpos
  refine ⟨k - 1, ?_, ?_⟩
  · simpa [Nat.sub_add_cancel hkpos] using hk
  · exact le_of_not_gt (Nat.find_min hex (Nat.pred_lt hk0))

private lemma dyadicWeight_mono {α : ℝ} (hα : 0 ≤ α) {n m : ℕ} (hnm : n ≤ m) :
    dyadicWeight α n ≤ dyadicWeight α m := by
  unfold dyadicWeight
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow (by positivity) ?_ hα
  exact_mod_cast (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnm)

private lemma dyadicWeight_succ (α : ℝ) (n : ℕ) :
    dyadicWeight α (n + 1) = ENNReal.ofReal ((2 : ℝ) ^ α) * dyadicWeight α n := by
  unfold dyadicWeight
  rw [pow_succ, Real.mul_rpow (by positivity) (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity)]
  ac_rfl

private lemma dyadicSeries_tail_bound {α : ℝ} (hα : 0 ≤ α) (D : ℕ → ENNReal)
    (n : ℕ) :
    dyadicWeight α (n + 1) * (∑' k, D (n + k + 1)) ≤ ∑' k, dyadicWeight α k * D k := by
  rw [← ENNReal.tsum_mul_left]
  calc
    ∑' k, dyadicWeight α (n + 1) * D (n + k + 1) ≤
        ∑' k, dyadicWeight α (n + k + 1) * D (n + k + 1) := by
      apply tsum_le_tsum
      intro k
      exact mul_le_mul_of_nonneg_right (dyadicWeight_mono hα (by omega))
        (show (0 : ENNReal) ≤ D (n + k + 1) from zero_le)
    _ ≤ ∑' k, dyadicWeight α k * D k := by
      let i : ℕ → ℕ := fun k => n + k + 1
      have hi : Function.Injective i := by
        intro a b hab
        dsimp [i] at hab
        omega
      simpa [i] using
        (tsum_comp_le_tsum_of_injective hi (fun k => dyadicWeight α k * D k))

private lemma dyadicApprox_pair_numerator_bound {E : Type v} [NormedAddCommGroup E]
    (f : unitInterval → E) (hf : Continuous f) (D : ℕ → ENNReal)
    (hD : ∀ n, dyadicMaximum f n ≤ D n) (n : ℕ) {s t : unitInterval}
    (hst : s < t) (hδ : (t : ℝ) - s ≤ 1 / (2 : ℝ) ^ n) :
    ‖f t - f s‖ₑ ≤ D n + 2 * (∑' k, D (n + k + 1)) := by
  let tail := ∑' k, D (n + k + 1)
  have ht := dyadicApprox_tail_bound f hf t D hD n
  have hs := dyadicApprox_tail_bound f hf s D hD n
  have hs' : ‖f (dyadicApprox n s) - f s‖ₑ ≤ tail := by
    calc
      ‖f (dyadicApprox n s) - f s‖ₑ = ‖-(f s - f (dyadicApprox n s))‖ₑ := by
        congr 1
        abel
      _ = ‖f s - f (dyadicApprox n s)‖ₑ := by rw [enorm_neg]
      _ ≤ tail := hs
  have hbase := dyadicApprox_pair_le f n hst hδ
  calc
    ‖f t - f s‖ₑ =
        ‖(f t - f (dyadicApprox n t)) +
          (f (dyadicApprox n t) - f (dyadicApprox n s)) +
          (f (dyadicApprox n s) - f s)‖ₑ := by congr 1; abel
    _ ≤ ‖f t - f (dyadicApprox n t)‖ₑ +
        ‖f (dyadicApprox n t) - f (dyadicApprox n s)‖ₑ +
        ‖f (dyadicApprox n s) - f s‖ₑ := by
      calc
        _ ≤ ‖(f t - f (dyadicApprox n t)) +
              (f (dyadicApprox n t) - f (dyadicApprox n s))‖ₑ +
              ‖f (dyadicApprox n s) - f s‖ₑ := enorm_add_le _ _
        _ ≤ _ := add_le_add_left (enorm_add_le _ _) _
    _ ≤ tail + D n + tail := add_le_add (add_le_add ht (hbase.trans (hD n))) hs'
    _ = D n + 2 * tail := by rw [two_mul]; ac_rfl

private lemma dyadicLocalSeries_bound {α : ℝ} (hα : 0 ≤ α) (D : ℕ → ENNReal)
    (n : ℕ) :
    dyadicWeight α (n + 1) * (D n + 2 * (∑' k, D (n + k + 1))) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ α) + 2) * (∑' k, dyadicWeight α k * D k) := by
  let S := ∑' k, dyadicWeight α k * D k
  let c := ENNReal.ofReal ((2 : ℝ) ^ α)
  have hterm : dyadicWeight α n * D n ≤ S := le_tsum (fun k => dyadicWeight α k * D k) n
  have hbase : dyadicWeight α (n + 1) * D n ≤ c * S := by
    rw [dyadicWeight_succ]
    calc
      (c * dyadicWeight α n) * D n = c * (dyadicWeight α n * D n) := by ac_rfl
      _ ≤ c * S := mul_le_mul_of_nonneg_left hterm (show 0 ≤ c from zero_le)
  have htail : dyadicWeight α (n + 1) * (∑' k, D (n + k + 1)) ≤ S := by
    exact dyadicSeries_tail_bound hα D n
  have hrewrite :
      dyadicWeight α (n + 1) * (D n + 2 * (∑' k, D (n + k + 1))) =
        dyadicWeight α (n + 1) * D n +
          2 * (dyadicWeight α (n + 1) * (∑' k, D (n + k + 1))) := by
    rw [mul_add]
    congr 1
    ac_rfl
  calc
    dyadicWeight α (n + 1) * (D n + 2 * (∑' k, D (n + k + 1))) =
        dyadicWeight α (n + 1) * D n +
          2 * (dyadicWeight α (n + 1) * (∑' k, D (n + k + 1))) := hrewrite
    _ ≤ c * S + 2 * S := add_le_add hbase
      (mul_le_mul_of_nonneg_left htail (show (0 : ENNReal) ≤ 2 from zero_le))
    _ = (c + 2) * S := by rw [add_mul]

private lemma dyadicScale_weight_lower {α δ : ℝ} (hα : 0 ≤ α)
    {n : ℕ} (hmesh : (1 / 2 : ℝ) ^ (n + 1) < δ) :
    1 ≤ ENNReal.ofReal (δ ^ α) * dyadicWeight α (n + 1) := by
  have hδ : 0 < δ := lt_trans (by positivity) hmesh
  have hp : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  have hprod : (1 : ℝ) < δ * (2 : ℝ) ^ (n + 1) := by
    have hmul := mul_lt_mul_of_pos_right hmesh hp
    have hcancel : (1 / 2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) = 1 := by
      rw [one_div, inv_pow]
      field_simp
    rw [hcancel] at hmul
    exact hmul
  have hpow : (1 : ℝ) ^ α ≤ (δ * (2 : ℝ) ^ (n + 1)) ^ α :=
    Real.rpow_le_rpow (by norm_num) hprod.le hα
  have hreal : 1 ≤ δ ^ α * ((2 : ℝ) ^ (n + 1)) ^ α := by
    rw [Real.mul_rpow (le_of_lt hδ) (by positivity)] at hpow
    simpa using hpow
  rw [dyadicWeight, ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ δ ^ α)]
  simpa using ENNReal.ofReal_le_ofReal hreal

private lemma dyadic_quotient_bound {E : Type v} [NormedAddCommGroup E]
    (α : ℝ) (hα : 0 < α) (f : unitInterval → E) (hf : Continuous f)
    {s t : unitInterval} (hst : s < t) :
    ‖f t - f s‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α) ≤
      (ENNReal.ofReal ((2 : ℝ) ^ α) + 2) * dyadicSeries α f := by
  have hδ0 : (0 : ℝ) < (t : ℝ) - s := sub_pos.mpr (Subtype.coe_lt_coe.mpr hst)
  have hδ1 : (t : ℝ) - s ≤ 1 := by
    have ht := t.property.2
    have hs := s.property.1
    linarith
  obtain ⟨n, hmesh, hδ⟩ := dyadic_scale_exists hδ0 hδ1
  have hδ' : (t : ℝ) - s ≤ 1 / (2 : ℝ) ^ n := by
    simpa [one_div_pow] using hδ
  let D : ℕ → ENNReal := fun k => dyadicMaximum f k
  have hD : ∀ k, dyadicMaximum f k ≤ D k := fun _ => le_rfl
  have hnum := dyadicApprox_pair_numerator_bound f hf D hD n hst hδ'
  have hlocal := dyadicLocalSeries_bound (le_of_lt hα) D n
  have hlocal' :
      dyadicWeight α (n + 1) * (D n + 2 * (∑' k, D (n + k + 1))) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ α) + 2) * dyadicSeries α f := by
    simpa [D, dyadicSeries] using hlocal
  have hscale := dyadicScale_weight_lower (le_of_lt hα) hmesh
  have hd : 0 < ENNReal.ofReal (((t : ℝ) - s) ^ α) := by positivity
  rw [ENNReal.div_le_iff' hd.ne' (by simp)]
  calc
    ‖f t - f s‖ₑ ≤ D n + 2 * (∑' k, D (n + k + 1)) := hnum
    _ ≤ (ENNReal.ofReal (((t : ℝ) - s) ^ α) * dyadicWeight α (n + 1)) *
          (D n + 2 * (∑' k, D (n + k + 1))) := by
      calc
        D n + 2 * (∑' k, D (n + k + 1)) =
            1 * (D n + 2 * (∑' k, D (n + k + 1))) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hscale (show (0 : ENNReal) ≤ _ from zero_le)
    _ = ENNReal.ofReal (((t : ℝ) - s) ^ α) *
          (dyadicWeight α (n + 1) * (D n + 2 * (∑' k, D (n + k + 1)))) := by ac_rfl
    _ ≤ ENNReal.ofReal (((t : ℝ) - s) ^ α) *
          ((ENNReal.ofReal ((2 : ℝ) ^ α) + 2) * dyadicSeries α f) :=
      mul_le_mul_of_nonneg_left hlocal' (show (0 : ENNReal) ≤ _ from zero_le)

private lemma lintegral_tsum_rpow_le_of_norms {Ω : Type u} [MeasurableSpace Ω]
    (P : Measure Ω) (q : ℝ) (hq : 1 ≤ q) (f : ℕ → Ω → ENNReal)
    (B : ℕ → ENNReal)
    (hf : ∀ n, AEMeasurable (f n) P)
    (hB : ∀ n, eLpNorm' (f n) q P ≤ B n) :
    (∫⁻ ω, (∑' n, f n ω) ^ q ∂P) ^ (1 / q) ≤ ∑' n, B n := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hmeas (n : ℕ) : AEStronglyMeasurable (f n) P := (hf n).aestronglyMeasurable
  have hpartial (n : ℕ) :
      (∫⁻ ω, (∑ i ∈ Finset.range (n + 1), f i ω) ^ q ∂P) ^ (1 / q) ≤
        ∑ i ∈ Finset.range (n + 1), B i := by
    have hsum := eLpNorm'_sum_le (s := Finset.range (n + 1))
      (fun i hi => hmeas i) hq
    calc
      (∫⁻ ω, (∑ i ∈ Finset.range (n + 1), f i ω) ^ q ∂P) ^ (1 / q) =
          eLpNorm' (fun ω => ∑ i ∈ Finset.range (n + 1), f i ω) q P := by
        simp [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
      _ ≤ ∑ i ∈ Finset.range (n + 1), eLpNorm' (f i) q P := by
        convert hsum using 1
        congr 1
        funext ω
        simp
      _ ≤ ∑ i ∈ Finset.range (n + 1), B i :=
        Finset.sum_le_sum fun i hi => hB i
  have hpartial' (n : ℕ) :
      ∫⁻ ω, (∑ i ∈ Finset.range (n + 1), f i ω) ^ q ∂P ≤
        (∑ i ∈ Finset.range (n + 1), B i) ^ q :=
    by
      have hroot :
          (∫⁻ ω, (∑ i ∈ Finset.range (n + 1), f i ω) ^ q ∂P) ^ q⁻¹ ≤
            ∑ i ∈ Finset.range (n + 1), B i := by
        simpa [one_div] using hpartial n
      exact (ENNReal.rpow_inv_le_iff hqpos).1 hroot
  have hpartial'' (n : ℕ) :
      ∫⁻ ω, (∑ i ∈ Finset.range (n + 1), f i ω) ^ q ∂P ≤ (∑' i, B i) ^ q := by
    apply (hpartial' n).trans
    apply ENNReal.rpow_le_rpow
    · rw [tsum_eq_iSup_sum]
      exact le_iSup_of_le (Finset.range (n + 1)) le_rfl
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 1) hq
  have h_tsum_1 : ∀ g : ℕ → ENNReal,
      ∑' i, g i = atTop.liminf fun n => ∑ i ∈ Finset.range (n + 1), g i := by
    intro g
    rw [ENNReal.tsum_eq_liminf_sum_nat, ← liminf_nat_add _ 1]
  have h_liminf_pow :
      ∫⁻ ω, (atTop.liminf fun n => ∑ i ∈ Finset.range (n + 1), f i ω) ^ q ∂P =
        ∫⁻ ω, atTop.liminf fun n => (∑ i ∈ Finset.range (n + 1), f i ω) ^ q ∂P := by
    refine lintegral_congr fun ω => ?_
    have hmono := ENNReal.strictMono_rpow_of_pos hqpos
    have hsurj := (ENNReal.rpow_left_bijective hqpos.ne.symm).2
    refine (hmono.orderIsoOfSurjective _ hsurj).liminf_apply ?_ ?_ ?_ ?_
    all_goals isBoundedDefault
  have hsum_pow :
      ∫⁻ ω, (∑' n, f n ω) ^ q ∂P ≤ (∑' n, B n) ^ q := by
    have hpoint : (fun ω : Ω => (∑' n, f n ω) ^ q) =
        fun ω => (atTop.liminf fun n => ∑ i ∈ Finset.range (n + 1), f i ω) ^ q := by
      funext ω
      rw [h_tsum_1 (fun n => f n ω)]
    rw [hpoint, h_liminf_pow]
    refine (lintegral_liminf_le' (u := atTop) fun n => ?_).trans ?_
    · exact ((Finset.range (n + 1)).aemeasurable_fun_sum fun i hi => hf i).pow_const q
    · exact liminf_le_of_frequently_le' (Frequently.of_forall hpartial'')
  simpa [one_div] using (ENNReal.rpow_inv_le_iff hqpos).2 hsum_pow

private lemma increment_eLpNorm_bound {E : Type v} [NormedAddCommGroup E]
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : unitInterval → Ω → E) (q β A : ℝ) (hq : 1 ≤ q)
    (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hMoment : ∀ s t : unitInterval, s < t →
      (∫⁻ ω, (‖X t ω - X s ω‖ₑ /
          ENNReal.ofReal (((t : ℝ) - s) ^ (β + 1 / q))) ^ q ∂P) ^ (1 / q) ≤
        ENNReal.ofReal A)
    {s t : unitInterval} (hst : s < t) :
    eLpNorm' (fun ω => ‖X t ω - X s ω‖ₑ) q P ≤
      ENNReal.ofReal (((t : ℝ) - s) ^ (β + 1 / q)) * ENNReal.ofReal A := by
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let d : ENNReal := ENNReal.ofReal (((t : ℝ) - s) ^ (β + 1 / q))
  let inc : Ω → ENNReal := fun ω => ‖X t ω - X s ω‖ₑ
  let normed : Ω → ENNReal := fun ω => inc ω / d
  have hδ : 0 < (t : ℝ) - s := sub_pos.mpr (Subtype.coe_lt_coe.mpr hst)
  have hdpos : 0 < d := by dsimp [d]; positivity
  have hd0 : d ≠ 0 := ne_of_gt hdpos
  have hdt : d ≠ ⊤ := by simp [d]
  have hinc : AEMeasurable inc P := by
    dsimp [inc]
    exact ((hX t).sub (hX s)).enorm
  have hnormed : AEMeasurable normed P := by
    dsimp [normed]
    exact hinc.div_const d
  have hnormed' : AEStronglyMeasurable normed P := hnormed.aestronglyMeasurable
  have hnorm : eLpNorm' normed q P ≤ ENNReal.ofReal A := by
    simpa [normed, inc, d, eLpNorm'_eq_lintegral_enorm, enorm_eq_self] using hMoment s t hst
  have heq : inc = fun ω => d * normed ω := by
    funext ω
    dsimp [inc, normed]
    exact (ENNReal.mul_div_cancel hd0 hdt).symm
  calc
    eLpNorm' inc q P = eLpNorm' (fun ω => d * normed ω) q P := by rw [heq]
    _ = d * eLpNorm' normed q P := eLpNorm'_const_mul_ennreal hqpos hnormed'
    _ ≤ d * ENNReal.ofReal A :=
      mul_le_mul_of_nonneg_left hnorm (show (0 : ENNReal) ≤ d from zero_le)

private lemma dyadicMaximum_moment_bound {E : Type v} [NormedAddCommGroup E]
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : unitInterval → Ω → E) (q β A : ℝ) (hq : 1 ≤ q) (hA : 0 < A)
    (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hMoment : ∀ s t : unitInterval, s < t →
      (∫⁻ ω, (‖X t ω - X s ω‖ₑ /
          ENNReal.ofReal (((t : ℝ) - s) ^ (β + 1 / q))) ^ q ∂P) ^ (1 / q) ≤
        ENNReal.ofReal A)
    (n : ℕ) :
    eLpNorm' (fun ω => dyadicMaximum (fun t => X t ω) n) q P ≤
      ENNReal.ofReal A * ENNReal.ofReal ((1 / (2 : ℝ) ^ n) ^ β) := by
  classical
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let mesh : ℝ := 1 / (2 : ℝ) ^ n
  let I : Fin (Nat.pow 2 n) → Ω → ENNReal := fun j ω =>
    dyadicIncrement (fun t => X t ω) n j
  let D : Ω → ENNReal := fun ω => dyadicMaximum (fun t => X t ω) n
  let c : ENNReal := ENNReal.ofReal (mesh ^ (β + 1 / q))
  let M : ENNReal := c * ENNReal.ofReal A
  have hmesh : 0 < mesh := by dsimp [mesh]; positivity
  have hcpos : 0 < c := by dsimp [c]; positivity
  have hI_meas (j : Fin (Nat.pow 2 n)) : AEMeasurable (I j) P := by
    let s := dyadicPoint n j.val (Nat.le_of_lt j.isLt)
    let t := dyadicPoint n j.val.succ (Nat.succ_le_of_lt j.isLt)
    dsimp [I, dyadicIncrement]
    exact ((hX s).sub (hX t)).enorm
  have hI_norm (j : Fin (Nat.pow 2 n)) : eLpNorm' (I j) q P ≤ M := by
    let s := dyadicPoint n j.val (Nat.le_of_lt j.isLt)
    let t := dyadicPoint n j.val.succ (Nat.succ_le_of_lt j.isLt)
    have hst : s < t := by
      apply Subtype.coe_lt_coe.mp
      rw [dyadicPoint_coe, dyadicPoint_coe]
      apply (div_lt_div_iff_of_pos_right (by positivity)).2
      exact_mod_cast Nat.lt_succ_self j.val
    have hδ : (t : ℝ) - s = mesh := by
      dsimp [s, t, mesh]
      rw [dyadicPoint_coe, dyadicPoint_coe, Nat.cast_succ]
      ring
    have h := increment_eLpNorm_bound P X q β A hq hX hMoment hst
    have hrev : (fun ω => ‖X s ω - X t ω‖ₑ) =
        fun ω => ‖X t ω - X s ω‖ₑ := by
      funext ω
      rw [show X s ω - X t ω = -(X t ω - X s ω) by abel, enorm_neg]
    have h' : eLpNorm' (I j) q P ≤ c * ENNReal.ofReal A := by
      rw [show I j = fun ω => ‖X s ω - X t ω‖ₑ by rfl]
      rw [hrev]
      simpa [c, mesh, hδ] using h
    simpa [M] using h'
  have hD_meas : AEMeasurable D P := by
    dsimp [D, dyadicMaximum, I]
    exact AEMeasurable.iSup hI_meas
  have hD_point (ω : Ω) : D ω ≤ (∑ j : Fin (Nat.pow 2 n), (I j ω) ^ q) ^ (1 / q) := by
    dsimp [D, dyadicMaximum, I]
    apply iSup_le
    intro j
    simpa [one_div] using (ENNReal.le_rpow_inv_iff hqpos).2
      (Finset.univ.single_le_sum (f := fun k => (I k ω) ^ q)
        (fun k hk => zero_le) (Finset.mem_univ j))
  have hD_integral :
      ∫⁻ ω, D ω ^ q ∂P ≤
        (Nat.pow 2 n : ENNReal) * M ^ q := by
    have hpoint (ω : Ω) : D ω ^ q ≤ ∑ j : Fin (Nat.pow 2 n), (I j ω) ^ q :=
      (ENNReal.le_rpow_inv_iff hqpos).1 (by simpa [one_div] using hD_point ω)
    calc
      ∫⁻ ω, D ω ^ q ∂P ≤ ∫⁻ ω, ∑ j : Fin (Nat.pow 2 n), (I j ω) ^ q ∂P :=
        lintegral_mono hpoint
      _ = ∑ j : Fin (Nat.pow 2 n), ∫⁻ ω, (I j ω) ^ q ∂P := by
        simpa using lintegral_finsetSum' (Finset.univ : Finset (Fin (Nat.pow 2 n)))
          (fun j hj => (hI_meas j).pow_const q)
      _ ≤ ∑ j : Fin (Nat.pow 2 n), M ^ q :=
        Finset.sum_le_sum fun j hj => (ENNReal.rpow_inv_le_iff hqpos).1 (by
          have hroot : eLpNorm' (I j) q P ≤ M := hI_norm j
          simpa [eLpNorm'_eq_lintegral_enorm, enorm_eq_self, one_div] using hroot)
      _ = (Nat.pow 2 n : ENNReal) * M ^ q := by simp
  have hD_norm :
      (∫⁻ ω, D ω ^ q ∂P) ^ (1 / q) ≤
        ENNReal.ofReal A * ENNReal.ofReal (mesh ^ β) := by
    have hroot :
        (∫⁻ ω, D ω ^ q ∂P) ^ (1 / q) ≤
          ((Nat.pow 2 n : ENNReal) * M ^ q) ^ (1 / q) := by
      exact ENNReal.rpow_le_rpow hD_integral (by positivity)
    have hN : (Nat.pow 2 n : ℝ) = mesh⁻¹ := by
      have hcast : (Nat.pow 2 n : ℝ) = (2 : ℝ) ^ n := by norm_cast
      rw [hcast]
      simp [mesh]
    have hnumeric : (Nat.pow 2 n : ℝ) ^ (1 / q) * mesh ^ (β + 1 / q) = mesh ^ β := by
      rw [hN, Real.inv_rpow hmesh.le, Real.rpow_add hmesh β (1 / q)]
      have hpow : 0 < mesh ^ (1 / q) := Real.rpow_pos_of_pos hmesh _
      calc
        (mesh ^ (1 / q))⁻¹ * (mesh ^ β * mesh ^ (1 / q)) =
            mesh ^ β * ((mesh ^ (1 / q))⁻¹ * mesh ^ (1 / q)) := by ac_rfl
        _ = mesh ^ β := by rw [inv_mul_cancel₀ (ne_of_gt hpow), mul_one]
    have hNpow : (Nat.pow 2 n : ENNReal) ^ (1 / q) =
        ENNReal.ofReal ((Nat.pow 2 n : ℝ) ^ (1 / q)) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_rpow_of_pos (by rw [hN]; positivity)
    have hM_eq : M = ENNReal.ofReal (mesh ^ (β + 1 / q) * A) := by
      dsimp [M, c]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hmesh.le _)]
    have hright :
        ((Nat.pow 2 n : ENNReal) * M ^ q) ^ (1 / q) =
          ENNReal.ofReal A * ENNReal.ofReal (mesh ^ β) := by
      calc
        ((Nat.pow 2 n : ENNReal) * M ^ q) ^ (1 / q) =
            (Nat.pow 2 n : ENNReal) ^ (1 / q) * (M ^ q) ^ (1 / q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q)]
        _ = (Nat.pow 2 n : ENNReal) ^ (1 / q) * M := by
          rw [← ENNReal.rpow_mul, one_div, mul_inv_cancel₀ (ne_of_gt hqpos), ENNReal.rpow_one]
        _ = ENNReal.ofReal ((Nat.pow 2 n : ℝ) ^ (1 / q)) *
              ENNReal.ofReal (mesh ^ (β + 1 / q) * A) := by rw [hNpow, hM_eq]
        _ = ENNReal.ofReal (((Nat.pow 2 n : ℝ) ^ (1 / q)) *
              (mesh ^ (β + 1 / q) * A)) := by
          rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (Nat.pow 2 n : ℝ) ^ (1 / q))]
        _ = ENNReal.ofReal (A * mesh ^ β) := by
          congr 1
          calc
            (Nat.pow 2 n : ℝ) ^ (1 / q) * (mesh ^ (β + 1 / q) * A) =
                ((Nat.pow 2 n : ℝ) ^ (1 / q) * mesh ^ (β + 1 / q)) * A := by ring
            _ = mesh ^ β * A := by rw [hnumeric]
            _ = A * mesh ^ β := by ring
        _ = ENNReal.ofReal A * ENNReal.ofReal (mesh ^ β) :=
          ENNReal.ofReal_mul hA.le
    exact hright ▸ hroot
  simpa [D, mesh, MeasureTheory.eLpNorm'_eq_lintegral_enorm, enorm_eq_self, one_div] using hD_norm

private lemma dyadicMaximum_aemeasurable {E : Type v} [NormedAddCommGroup E]
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : unitInterval → Ω → E) (hX : ∀ t, AEStronglyMeasurable (X t) P) (n : ℕ) :
    AEMeasurable (fun ω => dyadicMaximum (fun t => X t ω) n) P := by
  classical
  unfold dyadicMaximum
  apply AEMeasurable.iSup
  intro j
  dsimp [dyadicIncrement]
  exact ((hX (dyadicPoint n j.val (Nat.le_of_lt j.isLt))).sub
    (hX (dyadicPoint n j.val.succ (Nat.succ_le_of_lt j.isLt)))).enorm

private lemma dyadicWeightedSeries_moment_bound {E : Type v} [NormedAddCommGroup E]
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : unitInterval → Ω → E) (α β q A : ℝ) (_hα : 0 < α) (hαβ : α < β)
    (hq : 1 ≤ q) (hA : 0 < A) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    (hMoment : ∀ s t : unitInterval, s < t →
      (∫⁻ ω, (‖X t ω - X s ω‖ₑ /
          ENNReal.ofReal (((t : ℝ) - s) ^ (β + 1 / q))) ^ q ∂P) ^ (1 / q) ≤
        ENNReal.ofReal A) :
    eLpNorm' (fun ω => dyadicSeries α (fun t => X t ω)) q P ≤
      ENNReal.ofReal A * ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - β))⁻¹) := by
  classical
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let r : ℝ := (2 : ℝ) ^ (α - β)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr hαβ)
  let f : ℕ → Ω → ENNReal := fun n ω =>
    dyadicWeight α n * dyadicMaximum (fun t => X t ω) n
  let B : ℕ → ENNReal := fun n =>
    dyadicWeight α n * (ENNReal.ofReal A * ENNReal.ofReal ((1 / (2 : ℝ) ^ n) ^ β))
  have hf (n : ℕ) : AEMeasurable (f n) P := by
    dsimp [f]
    exact (dyadicMaximum_aemeasurable P X hX n).const_mul (dyadicWeight α n)
  have hfnorm (n : ℕ) : eLpNorm' (f n) q P ≤ B n := by
    have hscale := eLpNorm'_const_mul_ennreal
      (c := dyadicWeight α n) hqpos
      (dyadicMaximum_aemeasurable P X hX n).aestronglyMeasurable
    calc
      eLpNorm' (f n) q P =
          dyadicWeight α n * eLpNorm' (fun ω => dyadicMaximum (fun t => X t ω) n) q P := by
        simpa [f] using hscale
      _ ≤ B n := by
        exact mul_le_mul_of_nonneg_left
          (dyadicMaximum_moment_bound P X q β A hq hA hX hMoment n)
          (show (0 : ENNReal) ≤ dyadicWeight α n from zero_le)
  have hterm_real (n : ℕ) :
      ((2 : ℝ) ^ n) ^ α * (1 / (2 : ℝ) ^ n) ^ β = r ^ n := by
    have h2 : (0 : ℝ) ≤ 2 := by norm_num
    have h2pos : (0 : ℝ) < 2 := by norm_num
    rw [show 1 / (2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ by simp [one_div]]
    rw [Real.inv_rpow (by positivity) β, ← Real.rpow_neg (by positivity) β]
    rw [← Real.rpow_natCast_mul h2 n α, ← Real.rpow_natCast_mul h2 n (-β)]
    rw [← Real.rpow_add h2pos]
    rw [show (n : ℝ) * α + (n : ℝ) * -β = (α - β) * n by ring]
    rw [Real.rpow_mul_natCast h2 (α - β) n]
  have hBterm (n : ℕ) : B n = ENNReal.ofReal A * ENNReal.ofReal (r ^ n) := by
    dsimp [B, dyadicWeight]
    calc
      ENNReal.ofReal (((2 : ℝ) ^ n) ^ α) *
          (ENNReal.ofReal A * ENNReal.ofReal ((1 / (2 : ℝ) ^ n) ^ β)) =
        ENNReal.ofReal ((((2 : ℝ) ^ n) ^ α) *
          (A * ((1 / (2 : ℝ) ^ n) ^ β))) := by
            rw [← ENNReal.ofReal_mul hA.le]
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
      _ = ENNReal.ofReal (A * r ^ n) := by
        congr 1
        calc
          ((2 : ℝ) ^ n) ^ α * (A * (1 / (2 : ℝ) ^ n) ^ β) =
              A * (((2 : ℝ) ^ n) ^ α * (1 / (2 : ℝ) ^ n) ^ β) := by ac_rfl
          _ = A * r ^ n := by rw [hterm_real]
      _ = ENNReal.ofReal A * ENNReal.ofReal (r ^ n) := ENNReal.ofReal_mul hA.le
  have hBsum : ∑' n, B n =
      ENNReal.ofReal A * ENNReal.ofReal ((1 - r)⁻¹) := by
    calc
      ∑' n, B n = ∑' n, ENNReal.ofReal A * ENNReal.ofReal (r ^ n) :=
        tsum_congr hBterm
      _ = ENNReal.ofReal A * ∑' n, ENNReal.ofReal (r ^ n) := by
        rw [ENNReal.tsum_mul_left]
      _ = ENNReal.ofReal A * ENNReal.ofReal (∑' n, r ^ n) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg hrpos.le n)
          (summable_geometric_of_lt_one hrpos.le hrlt)]
      _ = ENNReal.ofReal A * ENNReal.ofReal ((1 - r)⁻¹) := by
        rw [tsum_geometric_of_lt_one hrpos.le hrlt]
  have hseries := lintegral_tsum_rpow_le_of_norms P q hq f B hf hfnorm
  simpa [dyadicSeries, f, MeasureTheory.eLpNorm'_eq_lintegral_enorm, enorm_eq_self,
    hBsum, one_div] using hseries

private lemma dyadicWeightedSeries_aemeasurable {E : Type v} [NormedAddCommGroup E]
    {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : unitInterval → Ω → E) (α : ℝ)
    (hX : ∀ t, AEStronglyMeasurable (X t) P) :
    AEMeasurable (fun ω => dyadicSeries α (fun t => X t ω)) P := by
  classical
  apply AEMeasurable.tsum
  intro n
  exact (dyadicMaximum_aemeasurable P X hX n).const_mul (dyadicWeight α n)

theorem kolmogorov_continuity_estimate (α β : ℝ) (hα : 0 < α) (hαβ : α < β)
    (hβ : β < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ q : ℝ, 1 ≤ q →
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
        (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : unitInterval → Ω → E) (A : ℝ), 0 < A →
        (∀ ω, Continuous fun t ↦ X t ω) →
        (∀ t, AEStronglyMeasurable (X t) P) →
        (∀ s t : unitInterval, s < t →
          (∫⁻ ω, (‖X t ω - X s ω‖ₑ /
              ENNReal.ofReal (((t : ℝ) - s) ^ (β + 1 / q))) ^ q ∂P) ^ (1 / q) ≤
            ENNReal.ofReal A) →
        (∫⁻ ω, ⨆ (s : unitInterval) (t : unitInterval) (_ : s < t),
            (‖X t ω - X s ω‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α)) ^ q ∂P) ^ (1 / q) ≤
          ENNReal.ofReal (C * A) := by
  let C : ℝ := ((2 : ℝ) ^ α + 2) * (1 - (2 : ℝ) ^ (α - β))⁻¹
  have hCpos : 0 < C := by
    dsimp [C]
    apply mul_pos
    · positivity
    · apply inv_pos.mpr
      have hrlt := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
        (sub_neg.mpr hαβ)
      linarith
  refine ⟨C, hCpos, ?_⟩
  intro q hq E instNorm instSpace instComplete Ω instMeas P instProb X A hA hcont hX hMoment
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  let K : ENNReal := ENNReal.ofReal ((2 : ℝ) ^ α + 2)
  let S : Ω → ENNReal := fun ω => dyadicSeries α (fun t => X t ω)
  have hK : ENNReal.ofReal ((2 : ℝ) ^ α) + 2 = K := by
    dsimp [K]
    rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
    simp
  have hSmeas : AEMeasurable S P := by
    simpa [S] using dyadicWeightedSeries_aemeasurable P X α hX
  have hSstrong : AEStronglyMeasurable S P := hSmeas.aestronglyMeasurable
  have hSbound : eLpNorm' S q P ≤
      ENNReal.ofReal A * ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - β))⁻¹) := by
    simpa [S] using dyadicWeightedSeries_moment_bound P X α β q A hα hαβ hq hA hX hMoment
  have hsupPow (ω : Ω) :
      (⨆ (s : unitInterval) (t : unitInterval) (_ : s < t),
        (‖X t ω - X s ω‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α)) ^ q) ≤
        (K * S ω) ^ q := by
    refine iSup_le fun s => iSup_le fun t => iSup_le fun hst => ?_
    have hquot :
        ‖X t ω - X s ω‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α) ≤ K * S ω := by
      calc
        ‖X t ω - X s ω‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α) ≤
            (ENNReal.ofReal ((2 : ℝ) ^ α) + 2) *
              dyadicSeries α (fun t => X t ω) :=
          dyadic_quotient_bound α hα (fun t => X t ω) (hcont ω) hst
        _ = K * S ω := by rw [hK]
    exact ENNReal.rpow_le_rpow hquot (by linarith)
  have hmain :
      (∫⁻ ω, ⨆ (s : unitInterval) (t : unitInterval) (_ : s < t),
          (‖X t ω - X s ω‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α)) ^ q ∂P) ^ (1 / q) ≤
        ENNReal.ofReal (C * A) := by
    calc
      (∫⁻ ω, ⨆ (s : unitInterval) (t : unitInterval) (_ : s < t),
          (‖X t ω - X s ω‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ α)) ^ q ∂P) ^ (1 / q) ≤
          (∫⁻ ω, (K * S ω) ^ q ∂P) ^ (1 / q) := by
        apply ENNReal.rpow_le_rpow (lintegral_mono hsupPow)
        positivity
      _ = eLpNorm' (fun ω => K * S ω) q P := by
        simp [eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
      _ = K * eLpNorm' S q P := eLpNorm'_const_mul_ennreal hqpos hSstrong
      _ ≤ K * (ENNReal.ofReal A *
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (α - β))⁻¹)) :=
        mul_le_mul_of_nonneg_left hSbound (show (0 : ENNReal) ≤ K from zero_le)
      _ = ENNReal.ofReal (C * A) := by
        dsimp [K, C]
        rw [← ENNReal.ofReal_mul hA.le]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (2 : ℝ) ^ α + 2)]
        congr 1
        ring
  exact hmain

end InfiniteVolume.Prelim

end
