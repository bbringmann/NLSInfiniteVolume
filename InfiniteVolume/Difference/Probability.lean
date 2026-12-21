module

public import InfiniteVolume.Difference.GoodEvent
public import InfiniteVolume.Uniform.Flow
import InfiniteVolume.LittlewoodPaley.HolderEstimates
import InfiniteVolume.LittlewoodPaley.Weighted
import InfiniteVolume.Measure.HighFrequency
import InfiniteVolume.Uniform.Holder
import InfiniteVolume.Uniform.Linfty
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Probability of the good event

The probability bounds for the two parts of `IsGoodSolution`, using annuli for spatial tails and
time-grid interpolation for high frequencies (difference:lem-probability-good; Deviation 24 in
`docs/ERRATA-AND-DEVIATIONS.md`).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma dp_jp_ge_one (x : ℝ) : 1 ≤ jp x := by
  have hsquare : jp x ^ 2 = 1 + x ^ 2 := by
    rw [jp, Real.sq_sqrt]
    positivity
  have hnonneg : 0 ≤ jp x := by
    unfold jp
    positivity
  nlinarith

private lemma dp_jp_ge_abs (x : ℝ) : |x| ≤ jp x := by
  have hsquare : jp x ^ 2 = 1 + x ^ 2 := by
    rw [jp, Real.sq_sqrt]
    positivity
  have hnonneg : 0 ≤ jp x := by
    unfold jp
    positivity
  nlinarith [sq_abs x]

private lemma dp_log_ge_one (S x : ℝ) (hS : 10 ≤ S) :
    1 ≤ Real.log (S + jp x) := by
  have harg : Real.exp 1 ≤ S + jp x := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
    nlinarith [dp_jp_ge_one x]
  calc
    1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
    _ ≤ Real.log (S + jp x) := Real.log_le_log (Real.exp_pos _) harg

private lemma dp_log_ge_one_sum (T S : ℝ) (hT : 1 ≤ T) (hS : 10 ≤ S) :
    1 ≤ Real.log (T + S) := by
  have harg : Real.exp 1 ≤ T + S := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
    linarith
  calc
    1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
    _ ≤ Real.log (T + S) := Real.log_le_log (Real.exp_pos _) harg

private lemma dp_fourthRoot_eq (A : ℝ) (hA : 0 ≤ A) :
    (A ^ (1 / 4 : ℝ)) ^ 4 = A := by
  calc
    (A ^ (1 / 4 : ℝ)) ^ 4 = A ^ ((1 / 4 : ℝ) * 4) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hA]
      norm_num
    _ = A := by norm_num

private lemma dp_fourthRoot_ge (A b : ℝ) (hA : 0 ≤ A)
    (hpow : b ^ 4 ≤ A) : b ≤ A ^ (1 / 4 : ℝ) := by
  have hroot := dp_fourthRoot_eq A hA
  exact le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Real.rpow_nonneg hA _) (by
    rw [hroot]
    exact hpow)

private lemma dp_linfty_threshold_absorb (p C A T S : ℝ)
    (hp3 : 3 ≤ p) (hC : 1 ≤ C) (hA : 0 ≤ A) (hT : 1 ≤ T) (hS : 10 ≤ S)
    (hLarge : (16 * C) ^ 4 ≤ A) :
    C * (Real.log (T + S) + A ^ (1 / 4 : ℝ) * Real.log (T + S)) ^
        (2 / (p + 3)) +
      C * (T * S) ^ (-20 : ℝ) * (A ^ (1 / 4 : ℝ) * Real.log (T + S)) ^ 2 ≤
        A / 2 * Real.log (T + S) ^ (2 / (p + 3)) := by
  let l := Real.log (T + S)
  let q := 2 / (p + 3)
  let a := A ^ (1 / 4 : ℝ)
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by dsimp [q]; rw [div_le_one (by linarith : 0 < p + 3)]; linarith
  have hl : 1 ≤ l := by dsimp [l]; exact dp_log_ge_one_sum T S hT hS
  have hl0 : 0 < l := by linarith
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have ha4 : a ^ 4 = A := by
    dsimp [a]
    exact dp_fourthRoot_eq A hA
  have haLarge : 16 * C ≤ a := by
    dsimp [a]
    exact dp_fourthRoot_ge A (16 * C) hA hLarge
  have ha1 : 1 ≤ a := by linarith [hC]
  have hLq0 : 0 < l ^ q := Real.rpow_pos_of_pos hl0 q
  have hfirst : C * (l + a * l) ^ q ≤ C * (1 + a) * l ^ q := by
    rw [show l + a * l = l * (1 + a) by ring, Real.mul_rpow hl0.le (by positivity)]
    have hpow : (1 + a) ^ q ≤ 1 + a :=
      (Real.rpow_le_rpow_of_exponent_le (by linarith [ha0]) hq1).trans_eq
        (Real.rpow_one _)
    calc
      C * (l ^ q * (1 + a) ^ q) ≤ C * (l ^ q * (1 + a)) := by
        gcongr
      _ = C * (1 + a) * l ^ q := by ring
  have hTS1 : 1 ≤ T * S := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ T * S := mul_le_mul hT (by linarith) (by norm_num) (by linarith)
  have hTS0 : 0 < T * S := by linarith
  have hlog_le : l ≤ 2 * (T * S) := by
    have hlog : l ≤ T + S := by
      dsimp [l]
      exact (Real.log_le_self (by linarith : 0 ≤ T + S))
    have hsum : T + S ≤ 2 * (T * S) := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ T - 1) (by linarith : 0 ≤ S - 1)]
    linarith
  have hlogpow : l ^ (2 - q) ≤ l ^ (2 : ℝ) := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [hl]) (by linarith)
  have hTSneg : (T * S) ^ (-20 : ℝ) * (T * S) ^ (2 : ℝ) ≤ 1 := by
    rw [← Real.rpow_add hTS0, show (-20 : ℝ) + 2 = -18 by norm_num]
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le hTS1 (by norm_num : (-18 : ℝ) ≤ 0))
  have hratio : (T * S) ^ (-20 : ℝ) * l ^ (2 - q) ≤ 4 := by
    calc
      _ ≤ (T * S) ^ (-20 : ℝ) * l ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left hlogpow (Real.rpow_nonneg (by linarith [hl]) _)
      _ ≤ (T * S) ^ (-20 : ℝ) * (2 * (T * S)) ^ (2 : ℝ) := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by linarith [hTS1]) hlog_le (by norm_num))
          (Real.rpow_nonneg (by linarith [hTS1]) _)
      _ = 4 * ((T * S) ^ (-20 : ℝ) * (T * S) ^ (2 : ℝ)) := by
        rw [Real.rpow_two, Real.rpow_two]
        ring
      _ ≤ 4 := by nlinarith [hTSneg]
  have hsecond :
      C * (T * S) ^ (-20 : ℝ) * (a * l) ^ 2 ≤ 4 * C * a ^ 2 * l ^ q := by
    have hsplit : l ^ q * l ^ (2 - q) = l ^ (2 : ℝ) := by
      rw [← Real.rpow_add hl0, show q + (2 - q) = 2 by ring]
    calc
      C * (T * S) ^ (-20 : ℝ) * (a * l) ^ 2 =
          C * a ^ 2 * (T * S) ^ (-20 : ℝ) * l ^ (2 : ℝ) := by
            rw [Real.rpow_two]
            ring
      _ = C * a ^ 2 * l ^ q *
          ((T * S) ^ (-20 : ℝ) * l ^ (2 - q)) := by rw [← hsplit]; ring
      _ ≤ C * a ^ 2 * l ^ q * 4 :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 4 * C * a ^ 2 * l ^ q := by ring
  have hCsmall : C ≤ a / 16 := by linarith
  have h1a : 1 + a ≤ 2 * a := by linarith
  have ha2 : 16 * C ≤ a ^ 2 := haLarge.trans (le_self_pow₀ ha1 two_ne_zero)
  have ha4large : a ^ 2 ≤ a ^ 4 := pow_le_pow_right₀ ha1 (by norm_num)
  have hcoef1 : C * (1 + a) ≤ A / 4 := by
    calc
      C * (1 + a) ≤ C * (2 * a) := mul_le_mul_of_nonneg_left h1a (by linarith)
      _ ≤ (a / 16) * (2 * a) := mul_le_mul_of_nonneg_right hCsmall (by positivity)
      _ = a ^ 2 / 8 := by ring
      _ ≤ a ^ 4 / 4 := by linarith only [ha4large, sq_nonneg a]
      _ = A / 4 := by rw [ha4]
  have hcoef2 : 4 * C * a ^ 2 ≤ A / 4 := by
    have hprod := mul_le_mul_of_nonneg_right ha2 (sq_nonneg a)
    linarith only [hprod, ha4]
  change C * (l + a * l) ^ q + C * (T * S) ^ (-20 : ℝ) * (a * l) ^ 2 ≤
    A / 2 * l ^ q
  calc
    C * (l + a * l) ^ q + C * (T * S) ^ (-20 : ℝ) * (a * l) ^ 2
        ≤ C * (1 + a) * l ^ q + 4 * C * a ^ 2 * l ^ q := add_le_add hfirst hsecond
    _ = (C * (1 + a) + 4 * C * a ^ 2) * l ^ q := by ring
    _ ≤ A / 2 * l ^ q := by
      exact mul_le_mul_of_nonneg_right (by linarith [hcoef1, hcoef2]) hLq0.le

private lemma dp_annular_term (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) (k : ℕ) :
    (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ) ≤
      (T * R) ^ (-100 : ℝ) * ((2 : ℝ) ^ (-100 : ℝ)) ^ k := by
  let r : ℝ := (2 : ℝ) ^ (-100 : ℝ)
  let B : ℝ := (T * R) ^ (-100 : ℝ)
  have hTR : 1 ≤ T * R := by
    calc
      1 = 1 * 1 := by ring
      _ ≤ T * R := mul_le_mul hT (by linarith [hR]) (by norm_num) (by linarith)
  let S := (2 : ℝ) ^ k * R
  have hS0 : 0 < S := by dsimp [S]; positivity
  have hsum0 : 0 < T + S := by dsimp [S]; positivity
  have hsq : T * S ≤ (T + S) ^ 2 := by
    dsimp [S]
    nlinarith [sq_nonneg (T - (2 : ℝ) ^ k * R)]
  have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ T * S) hsq 100
  have hpow' : (T * S) ^ 100 ≤ (T + S) ^ 200 := by
    calc
      (T * S) ^ 100 ≤ ((T + S) ^ 2) ^ 100 := hpow
      _ = (T + S) ^ (2 * 100) := by rw [← pow_mul]
      _ = (T + S) ^ 200 := by norm_num
  have hInv : ((T + S) ^ 200)⁻¹ ≤ ((T * S) ^ 100)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hpow'
  have hneg (x : ℝ) (hx : 0 < x) : x ^ (-200 : ℝ) = (x ^ 200)⁻¹ := by
    calc
      x ^ (-200 : ℝ) = (x ^ ((200 : ℕ) : ℝ))⁻¹ :=
        Real.rpow_neg hx.le ((200 : ℕ) : ℝ)
      _ = (x ^ 200)⁻¹ := by rw [Real.rpow_natCast]
  have hleft : (T + S) ^ (-200 : ℝ) = ((T + S) ^ 200)⁻¹ := hneg _ hsum0
  have hTS : 0 < T * S := by positivity
  have hmid : (T * S) ^ (-100 : ℝ) = ((T * S) ^ 100)⁻¹ := by
    calc
      (T * S) ^ (-100 : ℝ) = ((T * S) ^ ((100 : ℕ) : ℝ))⁻¹ :=
        Real.rpow_neg hTS.le ((100 : ℕ) : ℝ)
      _ = ((T * S) ^ 100)⁻¹ := by rw [Real.rpow_natCast]
  have hmul : (T * S) ^ (-100 : ℝ) = B * r ^ k := by
    dsimp [B, r, S]
    rw [show T * ((2 : ℝ) ^ k * R) = (T * R) * (2 : ℝ) ^ k by ring,
      Real.mul_rpow (by positivity) (by positivity)]
    have hpow2 : ((2 : ℝ) ^ k) ^ (-100 : ℝ) = r ^ k := by
      dsimp [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
      rw [← Real.rpow_natCast]
      rw [show (↑k * (-100 : ℝ)) = (-100 : ℝ) * (k : ℝ) by ring]
      rw [Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_natCast]
    rw [hpow2]
  calc
    (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ) = (T + S) ^ (-200 : ℝ) := by rfl
    _ = ((T + S) ^ 200)⁻¹ := hleft
    _ ≤ ((T * S) ^ 100)⁻¹ := hInv
    _ = (T * S) ^ (-100 : ℝ) := hmid.symm
    _ = B * r ^ k := hmul

private lemma dp_annular_summable (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) :
    Summable (fun k : ℕ ↦ (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ)) := by
  let r : ℝ := (2 : ℝ) ^ (-100 : ℝ)
  let B : ℝ := (T * R) ^ (-100 : ℝ)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    have hrpow : (2 : ℝ) ^ (-100 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact lt_of_le_of_lt hrpow (by norm_num [Real.rpow_neg_one])
  have hsum : Summable (fun k : ℕ ↦ B * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left B
  exact hsum.of_nonneg_of_le (fun k ↦ by positivity)
    (by intro k; simpa [B, r] using dp_annular_term T R hT hR k)

private lemma dp_annular_tsum (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R) :
    ∑' k : ℕ, (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ) ≤
      2 * (T * R) ^ (-100 : ℝ) := by
  let r : ℝ := (2 : ℝ) ^ (-100 : ℝ)
  let B : ℝ := (T * R) ^ (-100 : ℝ)
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    have hrpow : (2 : ℝ) ^ (-100 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact lt_of_le_of_lt hrpow (by norm_num [Real.rpow_neg_one])
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  have hsum : Summable (fun k : ℕ ↦ B * r ^ k) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left B
  calc
    ∑' k : ℕ, (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ) ≤ ∑' k : ℕ, B * r ^ k := by
      exact (dp_annular_summable T R hT hR).tsum_le_tsum
        (fun k ↦ by simpa [B, r] using dp_annular_term T R hT hR k) hsum
    _ = B * ∑' k : ℕ, r ^ k := tsum_mul_left
    _ = B * (1 - r)⁻¹ := by rw [tsum_geometric_of_lt_one hr0 hr1]
    _ ≤ 2 * B := by
      have hrhalf : r ≤ 1 / 2 := by
        dsimp [r]
        have : (2 : ℝ) ^ (-100 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        simpa [Real.rpow_neg_one] using this
      have hinv : (1 - r)⁻¹ ≤ 2 := by
        calc
          (1 - r)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
            inv_anti₀ (by norm_num) (by linarith [hrhalf])
          _ = 2 := by norm_num
      dsimp [B]
      nlinarith [hB0, hinv]
private noncomputable def dpCount (T X : ℝ) : ℕ := Nat.ceil (2 * T * X)

private noncomputable def dpGridTime (T X : ℝ) (i : ℕ) : ℝ :=
  min (-T + (i : ℝ) / X) T

private lemma dp_grid_cover (T X : ℝ) (hX : 1 ≤ X) :
    ∀ t ∈ Set.Icc (-T) T, ∃ i : Fin (dpCount T X + 1),
      |t - dpGridTime T X i| ≤ X⁻¹ := by
  intro t ht
  let n := dpCount T X
  let v := (t + T) * X
  have hXpos : 0 < X := by linarith
  have hv0 : 0 ≤ v := by
    dsimp [v]
    exact mul_nonneg (by linarith [ht.1]) (le_of_lt hXpos)
  have hvle : v ≤ 2 * T * X := by
    dsimp [v]
    nlinarith [ht.2, hXpos]
  have hnlo : 2 * T * X ≤ (n : ℝ) := by
    dsimp [n, dpCount]
    exact_mod_cast Nat.le_ceil (2 * T * X)
  have hmcast : ((Nat.floor v : ℕ) : ℝ) ≤ v := Nat.floor_le hv0
  have hmle : Nat.floor v ≤ n := by
    exact_mod_cast hmcast.trans (hvle.trans hnlo)
  let i : Fin (n + 1) := ⟨Nat.floor v, Nat.lt_succ_of_le hmle⟩
  have hfloor : v < (Nat.floor v : ℝ) + 1 := Nat.lt_floor_add_one v
  have hbase_le : -T + (i : ℝ) / X ≤ t := by
    dsimp [i, v]
    have hh := div_le_div_of_nonneg_right hmcast hXpos.le
    dsimp [v] at hh
    rw [mul_div_cancel_right₀ (t + T) hXpos.ne'] at hh
    linarith
  have hbase_min : dpGridTime T X i = -T + (i : ℝ) / X := by
    dsimp [dpGridTime]
    exact min_eq_left (hbase_le.trans ht.2)
  refine ⟨i, ?_⟩
  rw [hbase_min, abs_le]
  constructor
  · have hInv : 0 ≤ X⁻¹ := by positivity
    have hdelta : 0 ≤ t - (-T + (i : ℝ) / X) := by linarith [hbase_le]
    linarith
  · have hdist : t < -T + ((i : ℝ) + 1) / X := by
      dsimp [i, v]
      have hh := div_lt_div_of_pos_right hfloor hXpos
      dsimp [v] at hh
      rw [mul_div_cancel_right₀ (t + T) hXpos.ne'] at hh
      linarith
    have h := hdist.le
    rw [show ((i : ℝ) + 1) / X = (i : ℝ) / X + X⁻¹ by field_simp] at h
    linarith

private lemma dp_grid_count_le (T X : ℝ) (hT : 1 ≤ T) (hX : 2 ≤ X) :
    (dpCount T X : ℝ) + 1 ≤ 3 * T * X := by
  have hn := Nat.ceil_le_floor_add_one (2 * T * X)
  have hfloor : ((Nat.floor (2 * T * X) : ℕ) : ℝ) ≤ 2 * T * X := by
    apply Nat.floor_le
    positivity
  have hceil : (dpCount T X : ℝ) ≤ 2 * T * X + 1 := by
    calc
      (dpCount T X : ℝ) = (Nat.ceil (2 * T * X) : ℝ) := rfl
      _ ≤ (Nat.floor (2 * T * X) : ℝ) + 1 := by exact_mod_cast hn
      _ ≤ 2 * T * X + 1 := by linarith
  have hTX : 2 ≤ T * X := by
    calc
      2 = 1 * 2 := by ring
      _ ≤ T * X := mul_le_mul hT hX (by norm_num) (by linarith)
  nlinarith [hTX, hceil]

private lemma dp_dyadic_scale (R x : ℝ) (hR : 10 ≤ R) :
    ∃ k : ℕ, R ≤ (2 : ℝ) ^ k * R ∧ jp x ≤ (2 : ℝ) ^ k * R ∧
      (2 : ℝ) ^ k * R ≤ 2 * (R + jp x) := by
  have hRpos : 0 < R := by linarith
  have hjp0 : 0 ≤ jp x := by
    unfold jp
    positivity
  let z := max 1 (jp x / R)
  have hz : 1 ≤ z := le_max_left _ _
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near hz (by norm_num : (1 : ℝ) < 2)
  have hratio : jp x / R ≤ z := le_max_right _ _
  have hzsum : z ≤ 1 + jp x / R := by
    dsimp [z]
    refine max_le ?_ ?_
    · have hdiv : 0 ≤ jp x / R := div_nonneg hjp0 hRpos.le
      linarith
    · linarith
  have hpow : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by
    rw [pow_succ]
  have hpowLower : 2 ≤ (2 : ℝ) ^ (n + 1) := by
    rw [hpow]
    have : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨n + 1, ?_, ?_, ?_⟩
  · rw [hpow]
    nlinarith [hR]
  · have hscale : jp x / R ≤ (2 : ℝ) ^ (n + 1) :=
      hratio.trans hnhi.le
    have := mul_le_mul_of_nonneg_right hscale hRpos.le
    rw [div_mul_cancel₀ (jp x) hRpos.ne'] at this
    rw [hpow]
    nlinarith
  · rw [hpow]
    have hpowhi : (2 : ℝ) ^ (n + 1) ≤ 2 * z := by
      rw [hpow]
      nlinarith [hnlo, show 0 ≤ (2 : ℝ) ^ n by positivity]
    have hmul := mul_le_mul_of_nonneg_right hpowhi hRpos.le
    have hzmul := mul_le_mul_of_nonneg_right hzsum (by positivity : 0 ≤ 2 * R)
    have hcancel : jp x / R * R = jp x := div_mul_cancel₀ (jp x) hRpos.ne'
    nlinarith [hmul, hzmul, hcancel]

private lemma dp_log_annular_compare (T R x S : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (hRS : R ≤ S) (hSupper : S ≤ 2 * (R + jp x)) :
    Real.log (T + S) / 2 ≤ Real.log (T + R + jp x) := by
  let U := T + S
  let V := T + R + jp x
  have hjp0 : 0 ≤ jp x := by unfold jp; positivity
  have hU4 : 4 ≤ U := by dsimp [U]; nlinarith [hR, hRS]
  have hUpos : 0 < U := by linarith [hU4]
  have hVpos : 0 < V := by dsimp [V]; linarith [hT, hR, hjp0]
  have hUle : U ≤ 2 * V := by
    dsimp [U, V]
    nlinarith [hSupper, hT]
  have hhalf : U / 2 ≤ V := by linarith
  have hsq : (U / 2) ^ 2 ≤ V ^ 2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).mpr hhalf
  have hUleV2 : U ≤ V ^ 2 := by nlinarith [hU4, hsq]
  have hlog : Real.log U ≤ 2 * Real.log V := by
    calc
      Real.log U ≤ Real.log (V ^ 2) := Real.log_le_log hUpos hUleV2
      _ = 2 * Real.log V := by rw [Real.log_pow]; norm_num
  change Real.log U / 2 ≤ Real.log V
  linarith

private lemma dp_spaceTime_eval_le (u : ℝ × ℝ → ℂ) (T S t x : ℝ)
    (ht : t ∈ Set.Icc (-T) T) (hx : x ∈ Set.Icc (-S) S) :
    ‖u (t, x)‖ₑ ≤ spaceTimeHolderNorm 0 T (Set.Icc (-S) S) u := by
  change ‖u (t, x)‖ₑ ≤
    ⨆ s ∈ Set.Icc (-T) T, holderNorm 0 (Set.Icc (-S) S) (fun y ↦ u (s, y))
  apply le_iSup_of_le t
  apply le_iSup_of_le ht
  rw [holderNorm_zero_eq]
  exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)

private lemma dp_exp_power_le (U d : ℝ) (hU : 1 ≤ U) (hd : 200 ≤ d) :
    Real.exp (-d * Real.log U) ≤ U ^ (-200 : ℝ) := by
  have hUpos : 0 < U := by linarith
  have hEq : Real.exp (-d * Real.log U) = U ^ (-d) := by
    rw [Real.rpow_def_of_pos hUpos (-d)]
    congr 1
    ring
  calc
    Real.exp (-d * Real.log U) = U ^ (-d) := hEq
    _ ≤ U ^ (-200 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hU (by linarith)

private lemma dp_exp_power_le_of (U d q : ℝ) (hU : 1 ≤ U) (_hq : 0 ≤ q)
    (hd : q ≤ d) :
    Real.exp (-d * Real.log U) ≤ U ^ (-q) := by
  have hUpos : 0 < U := by linarith
  have hEq : Real.exp (-d * Real.log U) = U ^ (-d) := by
    rw [Real.rpow_def_of_pos hUpos (-d)]
    congr 1
    ring
  calc
    Real.exp (-d * Real.log U) = U ^ (-d) := hEq
    _ ≤ U ^ (-q) := Real.rpow_le_rpow_of_exponent_le hU (by linarith)

private lemma dp_linear_growth (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (j : ℕ) :
    (j : ℝ) + 1 ≤ (1 + 2 / δ) * (2 : ℝ) ^ (δ * (j : ℝ)) := by
  let e := δ / 2
  have he : 0 < e := by dsimp [e]; positivity
  have hlog2 : 1 / 2 ≤ Real.log 2 := by
    have hExpSq : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      norm_num
    have hExpHalf : Real.exp (1 / 2) < 2 := by
      have hExpOne := Real.exp_one_lt_three
      have hExpPos := Real.exp_pos (1 / 2)
      nlinarith
    have hlog := Real.log_le_log (Real.exp_pos (1 / 2)) hExpHalf.le
    rw [Real.log_exp] at hlog
    exact hlog
  have hbase : 1 + e ≤ (2 : ℝ) ^ δ := by
    have hExp : 1 + e ≤ Real.exp e := by nlinarith [Real.add_one_le_exp e]
    have hExpLe : Real.exp e ≤ Real.exp (δ * Real.log 2) := by
      apply Real.exp_le_exp.mpr
      dsimp [e]
      have hscaled := mul_le_mul_of_nonneg_left hlog2 (by linarith : 0 ≤ δ)
      nlinarith
    calc
      1 + e ≤ Real.exp e := hExp
      _ ≤ Real.exp (δ * Real.log 2) := hExpLe
      _ = (2 : ℝ) ^ δ := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * e ≤ (1 + e) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hp : 1 ≤ (1 + e) ^ n := one_le_pow₀ (by linarith)
        have hmul : e ≤ e * (1 + e) ^ n := by
          simpa using mul_le_mul_of_nonneg_left hp he.le
        calc
          1 + ((n + 1 : ℕ) : ℝ) * e = (1 + (n : ℝ) * e) + e := by
            push_cast
            ring
          _ ≤ (1 + e) ^ n + e := by nlinarith [ih]
          _ ≤ (1 + e) ^ n + e * (1 + e) ^ n :=
            add_le_add (le_refl _) hmul
          _ = (1 + e) ^ (n + 1) := by rw [pow_succ]; ring
  have hbern' : 1 + (j : ℝ) * e ≤ (2 : ℝ) ^ (δ * (j : ℝ)) := by
    calc
      1 + (j : ℝ) * e ≤ (1 + e) ^ j := hbern j
      _ ≤ ((2 : ℝ) ^ δ) ^ j := by
        exact pow_le_pow_left₀ (by positivity) hbase j
      _ = (2 : ℝ) ^ (δ * (j : ℝ)) := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) δ j]
  have hlin : (j : ℝ) + 1 ≤ (1 + 2 / δ) * (1 + (j : ℝ) * e) := by
    dsimp [e]
    have heq : (1 + 2 / δ) * (1 + (j : ℝ) * (δ / 2)) =
        (j : ℝ) + 1 + ((j : ℝ) * (δ / 2) + 2 / δ) := by
      field_simp
      ring
    rw [heq]
    have hnonneg : 0 ≤ (j : ℝ) * (δ / 2) + 2 / δ := by positivity
    linarith
  calc
    (j : ℝ) + 1 ≤ (1 + 2 / δ) * (1 + (j : ℝ) * e) := hlin
    _ ≤ (1 + 2 / δ) * (2 : ℝ) ^ (δ * (j : ℝ)) :=
      mul_le_mul_of_nonneg_left hbern' (by positivity)

private lemma dp_finite_union_bound {α : Type} [MeasurableSpace α] (μ : Measure α)
    (n : ℕ) (E : Fin n → Set α) (q : ℝ) (hq : 0 ≤ q)
    (hE : ∀ i : Fin n, μ (E i) ≤ ENNReal.ofReal q) :
    μ (⋃ i : Fin n, E i) ≤ ENNReal.ofReal ((n : ℝ) * q) := by
  calc
    μ (⋃ i, E i) ≤ ∑' i, μ (E i) := measure_iUnion_le _
    _ ≤ ∑' i, ENNReal.ofReal q := tsum_le_tsum hE
    _ = ENNReal.ofReal ((n : ℝ) * q) := by
      rw [tsum_fintype]
      rw [← ENNReal.ofReal_sum_of_nonneg]
      · simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      · intro i hi
        exact hq

private lemma dp_mixed_increment_bound (α T S B : ℝ) (hα : 0 < α) (hB : 0 ≤ B)
    (u : ℝ × ℝ → ℂ) (hbound : mixedHolderNorm α 0 (Set.Icc (-T) T)
      (Set.Icc (-2 * S) (2 * S)) u ≤ ENNReal.ofReal B)
    (t s x : ℝ) (ht : t ∈ Set.Icc (-T) T) (hs : s ∈ Set.Icc (-T) T)
    (hdt : 0 < |t - s|) (hdt1 : |t - s| ≤ 1)
    (hx : x ∈ Set.Icc (-2 * S) (2 * S)) :
    ‖u (t, x) - u (s, x)‖ ≤ B * |t - s| ^ α := by
  have hpair : ‖u (t, x) - u (s, x)‖ₑ /
      ENNReal.ofReal (|t - s| ^ α) ≤ mixedHolderNorm α 0
        (Set.Icc (-T) T) (Set.Icc (-2 * S) (2 * S)) u := by
    have hpoint : ‖u (t, x) - u (s, x)‖ₑ ≤
        holderNorm 0 (Set.Icc (-2 * S) (2 * S)) (fun y ↦ u (t, y) - u (s, y)) := by
      rw [holderNorm_zero_eq]
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    have hquot : ‖u (t, x) - u (s, x)‖ₑ /
        ENNReal.ofReal (|t - s| ^ α) ≤
        holderNorm 0 (Set.Icc (-2 * S) (2 * S))
          (fun y ↦ u (t, y) - u (s, y)) / ENNReal.ofReal (|t - s| ^ α) := by
      gcongr
    have hseminorm : holderNorm 0 (Set.Icc (-2 * S) (2 * S))
        (fun y ↦ u (t, y) - u (s, y)) / ENNReal.ofReal (|t - s| ^ α) ≤
        (⨆ (t ∈ Set.Icc (-T) T) (s ∈ Set.Icc (-T) T)
          (_ : 0 < |t - s| ∧ |t - s| ≤ 1),
            holderNorm 0 (Set.Icc (-2 * S) (2 * S))
              (fun y ↦ u (t, y) - u (s, y)) / ENNReal.ofReal (|t - s| ^ α)) := by
      exact le_iSup_of_le t (le_iSup_of_le ht (le_iSup_of_le s
        (le_iSup_of_le hs (le_iSup_of_le ⟨hdt, hdt1⟩ le_rfl))))
    unfold mixedHolderNorm
    rw [ite_eq_right hα.ne']
    calc
      _ ≤ (⨆ (t ∈ Set.Icc (-T) T) (s ∈ Set.Icc (-T) T)
          (_ : 0 < |t - s| ∧ |t - s| ≤ 1),
            holderNorm 0 (Set.Icc (-2 * S) (2 * S))
              (fun y ↦ u (t, y) - u (s, y)) / ENNReal.ofReal (|t - s| ^ α)) :=
        hquot.trans hseminorm
      _ ≤ (⨆ t ∈ Set.Icc (-T) T,
          holderNorm 0 (Set.Icc (-2 * S) (2 * S)) (fun y ↦ u (t, y))) + _ :=
        le_add_of_nonneg_left (by positivity)
      _ = _ := rfl
  have hquot := hpair.trans hbound
  have hden : ENNReal.ofReal (|t - s| ^ α) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hdt α)
  have hmul := (ENNReal.div_le_iff hden ENNReal.ofReal_ne_top).1 hquot
  have hmul' : ‖u (t, x) - u (s, x)‖ₑ ≤
      ENNReal.ofReal (B * |t - s| ^ α) := by
    calc
      _ ≤ ENNReal.ofReal B * ENNReal.ofReal (|t - s| ^ α) := hmul
      _ = ENNReal.ofReal (B * |t - s| ^ α) := (ENNReal.ofReal_mul hB).symm
  rw [← ofReal_norm] at hmul'
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hB (Real.rpow_nonneg (abs_nonneg _) α))).mp hmul'

private lemma dp_increment_point_bound (α T R H : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (hα : 0 < α) (hH : 0 ≤ H) (u : ℝ × ℝ → ℂ)
    (hTimes : ∀ k : ℕ,
      mixedHolderNorm α 0 (Set.Icc (-T) T)
        (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) u ≤
          ENNReal.ofReal (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)))
    (t s x : ℝ) (ht : t ∈ Set.Icc (-T) T)
    (hs : s ∈ Set.Icc (-T) T) (hdt : 0 < |t - s|) (hdt1 : |t - s| ≤ 1) :
    ‖u (t, x) - u (s, x)‖ ≤
      4 * H * |t - s| ^ α * Real.log (T + R + jp x) ^ (2 : ℝ) := by
  obtain ⟨k, hRSk, hjpSk, hSupper⟩ := dp_dyadic_scale R x hR
  let S := (2 : ℝ) ^ k * R
  have hS : 10 ≤ S := by dsimp [S]; nlinarith [hRSk]
  have hscale : S ≤ 2 * (R + jp x) := by simpa [S] using hSupper
  have hlog := dp_log_annular_compare T R x S hT hR (by simpa [S] using hRSk) hscale
  have hlogS : 1 ≤ Real.log (T + S) := dp_log_ge_one_sum T S hT hS
  have hlogTarget : 0 ≤ Real.log (T + R + jp x) := by linarith [hlog]
  have habs : |x| ≤ S := by
    dsimp [S]
    exact (dp_jp_ge_abs x).trans hjpSk
  have hx : x ∈ Set.Icc (-2 * S) (2 * S) := by
    constructor <;> have := abs_le.mp habs <;> nlinarith
  have hlocal := dp_mixed_increment_bound α T S
    (H * Real.log (T + S) ^ (2 : ℝ)) hα (by positivity) u (hTimes k)
    t s x ht hs hdt hdt1 hx
  have hlogsqNat : Real.log (T + S) ^ 2 ≤
      4 * Real.log (T + R + jp x) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (T + S) - 2 * Real.log (T + R + jp x))]
  have hlogsq : Real.log (T + S) ^ (2 : ℝ) ≤
      4 * Real.log (T + R + jp x) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.rpow_two]
    exact hlogsqNat
  have hlocal' : ‖u (t, x) - u (s, x)‖ ≤
      H * Real.log (T + S) ^ (2 : ℝ) * |t - s| ^ α := by
    exact hlocal
  calc
    ‖u (t, x) - u (s, x)‖ ≤
        H * Real.log (T + S) ^ (2 : ℝ) * |t - s| ^ α := hlocal'
    _ ≤ 4 * H * |t - s| ^ α * Real.log (T + R + jp x) ^ (2 : ℝ) := by
      have hcoef : 0 ≤ H * |t - s| ^ α :=
        mul_nonneg hH (Real.rpow_nonneg (abs_nonneg _) α)
      calc
        H * Real.log (T + S) ^ (2 : ℝ) * |t - s| ^ α =
            (H * |t - s| ^ α) * Real.log (T + S) ^ (2 : ℝ) := by ring
        _ ≤ (H * |t - s| ^ α) *
            (4 * Real.log (T + R + jp x) ^ (2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlogsq hcoef
        _ = 4 * H * |t - s| ^ α * Real.log (T + R + jp x) ^ (2 : ℝ) := by ring
    _ = 4 * H * |t - s| ^ α * Real.log (T + R + jp x) ^ (2 : ℝ) := by ring

private lemma dp_log_two_scale (T S : ℝ) (hT : 1 ≤ T) (hS : 10 ≤ S) :
    Real.log (T + 2 * S) ≤ 2 * Real.log (T + S) := by
  have hsumPos : 0 < T + S := by linarith
  have hlogS : 1 ≤ Real.log (T + S) := dp_log_ge_one_sum T S hT hS
  have hlog2 : Real.log 2 ≤ 1 := by
    calc
      Real.log 2 ≤ Real.log (Real.exp 1) :=
        Real.log_le_log (by norm_num) Real.exp_one_gt_two.le
      _ = 1 := Real.log_exp 1
  have hmul : T + 2 * S ≤ 2 * (T + S) := by nlinarith [hT, hS]
  have hlog := Real.log_le_log (by linarith) hmul
  have hprod : Real.log (2 * (T + S)) = Real.log 2 + Real.log (T + S) :=
    Real.log_mul (by norm_num) hsumPos.ne'
  rw [hprod] at hlog
  linarith

private lemma dp_holder_cutoff_absorb (C B H T S : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hT : 1 ≤ T) (hS : 10 ≤ S)
    (hHlarge : C * (B + 2) ^ 2 ≤ H) :
    C * (Real.log (T + 2 * S) + B * Real.log (T + S)) ^ (2 : ℝ) ≤
      H * Real.log (T + S) ^ (2 : ℝ) := by
  have hlog : 1 ≤ Real.log (T + S) := dp_log_ge_one_sum T S hT hS
  have hsum : Real.log (T + 2 * S) + B * Real.log (T + S) ≤
      (B + 2) * Real.log (T + S) := by
    have hlog2 := dp_log_two_scale T S hT hS
    nlinarith [mul_nonneg hB (by linarith : 0 ≤ Real.log (T + S))]
  have hleft0 : 0 ≤ Real.log (T + 2 * S) + B * Real.log (T + S) := by
    have hlog2S : 10 ≤ 2 * S := by linarith
    have hlog2S' := dp_log_ge_one_sum T (2 * S) hT hlog2S
    positivity
  have hright0 : 0 ≤ (B + 2) * Real.log (T + S) := by positivity
  have hpow : (Real.log (T + 2 * S) + B * Real.log (T + S)) ^ (2 : ℝ) ≤
      ((B + 2) * Real.log (T + S)) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.rpow_two]
    exact (sq_le_sq₀ hleft0 hright0).2 hsum
  calc
    C * (Real.log (T + 2 * S) + B * Real.log (T + S)) ^ (2 : ℝ) ≤
        C * ((B + 2) * Real.log (T + S)) ^ (2 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow hC
    _ = C * (B + 2) ^ 2 * Real.log (T + S) ^ (2 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_two]
      ring
    _ ≤ H * Real.log (T + S) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      exact mul_le_mul_of_nonneg_right hHlarge (sq_nonneg _)

private lemma dp_holder_bad_annulus_bound (p L T C c B H : ℝ)
    (α : ℝ) (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ))
    (hT : 1 ≤ T) (hC : 1 ≤ C) (hB : 0 < B)
    (hHlarge : C * (B + 2) ^ 2 ≤ H) (hExp : 200 ≤ c * B)
    (hTail : ∀ S : ℝ, 10 ≤ S → ∀ lam : ℝ, 0 < lam →
      gibbs p L {φ | ENNReal.ofReal (C * (Real.log (T + S) + lam) ^ (2 : ℝ)) <
        mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-S) S) (Φ φ)} ≤
          ENNReal.ofReal (C * Real.exp (-c * lam)))
    (R : ℝ) (hR : 10 ≤ R) (k : ℕ) :
    gibbs p L {φ | ENNReal.ofReal (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)) <
      mixedHolderNorm α 0 (Set.Icc (-T) T)
        (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) (Φ φ)} ≤
      ENNReal.ofReal (C * (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ)) := by
  let S := (2 : ℝ) ^ k * R
  let ell := Real.log (T + S)
  let lam := B * ell
  have hS : 10 ≤ S := by
    dsimp [S]
    have hpow : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [hR]
  have hlog : 1 ≤ ell := by dsimp [ell]; exact dp_log_ge_one_sum T S hT hS
  have hlam : 0 < lam := by dsimp [lam, ell]; positivity
  have hcut : C * (Real.log (T + 2 * S) + lam) ^ (2 : ℝ) ≤ H * ell ^ (2 : ℝ) := by
    dsimp [lam, ell]
    exact dp_holder_cutoff_absorb C B H T S (by linarith) (by linarith)
      hT hS hHlarge
  have hsubset :
      {φ | ENNReal.ofReal (H * ell ^ (2 : ℝ)) <
        mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-2 * S) (2 * S)) (Φ φ)} ⊆
      {φ | ENNReal.ofReal (C * (Real.log (T + 2 * S) + lam) ^ (2 : ℝ)) <
        mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-2 * S) (2 * S)) (Φ φ)} := by
    intro φ hφ
    exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hcut) hφ
  have hTail' := hTail (2 * S) (by linarith [hS]) lam hlam
  have hExp' : Real.exp (-c * lam) ≤ (T + S) ^ (-200 : ℝ) := by
    have hU : 1 ≤ T + S := by linarith [hT, hS]
    have hEq : -c * lam = -(c * B) * Real.log (T + S) := by
      dsimp [lam, ell]
      ring
    rw [hEq]
    exact dp_exp_power_le (T + S) (c * B) hU hExp
  have hmeasure : gibbs p L
      {φ | ENNReal.ofReal (H * ell ^ (2 : ℝ)) <
        mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-2 * S) (2 * S)) (Φ φ)} ≤
      ENNReal.ofReal (C * Real.exp (-c * lam)) := by
    calc
      _ ≤ gibbs p L
          {φ | ENNReal.ofReal (C * (Real.log (T + 2 * S) + lam) ^ (2 : ℝ)) <
            mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-2 * S) (2 * S)) (Φ φ)} :=
        measure_mono hsubset
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * lam)) := by
        simpa only [neg_mul] using hTail'
  calc
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * lam)) := hmeasure
    _ ≤ ENNReal.ofReal (C * (T + S) ^ (-200 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left hExp' (by linarith)

private lemma dp_annular_union_bound (p L T R C : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (hC : 0 ≤ C) (E : ℕ → Set C(ℝ, ℂ))
    (hE : ∀ k : ℕ, gibbs p L (E k) ≤
      ENNReal.ofReal (C * (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ))) :
    gibbs p L (⋃ k, E k) ≤ ENNReal.ofReal (2 * C * (T * R) ^ (-100 : ℝ)) := by
  have hnonneg : ∀ k : ℕ, 0 ≤ C * (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ) := by
    intro k
    positivity
  have hsum : Summable (fun k : ℕ ↦ C * (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ)) :=
    (dp_annular_summable T R hT hR).mul_left C
  calc
    gibbs p L (⋃ k, E k) ≤ ∑' k : ℕ, gibbs p L (E k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ)) :=
      tsum_le_tsum hE
    _ = ENNReal.ofReal (∑' k : ℕ, C * (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsum]
    _ = ENNReal.ofReal (C * ∑' k : ℕ, (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ)) := by
      rw [tsum_mul_left]
    _ ≤ ENNReal.ofReal (2 * C * (T * R) ^ (-100 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      calc
        C * ∑' k : ℕ, (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ) ≤
            C * (2 * (T * R) ^ (-100 : ℝ)) :=
          mul_le_mul_of_nonneg_left (dp_annular_tsum T R hT hR) hC
        _ = 2 * C * (T * R) ^ (-100 : ℝ) := by ring

private lemma dp_holder_bad_union_bound (p L T R α C c B H : ℝ)
    (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (hC : 1 ≤ C) (hB : 0 < B) (hHlarge : C * (B + 2) ^ 2 ≤ H)
    (hExp : 200 ≤ c * B)
    (hTail : ∀ S : ℝ, 10 ≤ S → ∀ lam : ℝ, 0 < lam →
      gibbs p L {φ | ENNReal.ofReal (C * (Real.log (T + S) + lam) ^ (2 : ℝ)) <
        mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-S) S) (Φ φ)} ≤
          ENNReal.ofReal (C * Real.exp (-c * lam))) :
    gibbs p L (⋃ k : ℕ, {φ | ENNReal.ofReal
      (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)) <
      mixedHolderNorm α 0 (Set.Icc (-T) T)
        (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) (Φ φ)}) ≤
      ENNReal.ofReal (2 * C * (T * R) ^ (-100 : ℝ)) := by
  let E : ℕ → Set C(ℝ, ℂ) := fun k ↦ {φ | ENNReal.ofReal
    (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)) <
    mixedHolderNorm α 0 (Set.Icc (-T) T)
      (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) (Φ φ)}
  apply dp_annular_union_bound p L T R C hT hR (by linarith) E
  intro k
  simpa only [E] using
    dp_holder_bad_annulus_bound p L T C c B H α Φ hT hC hB hHlarge hExp hTail R hR k

private lemma dp_log_product_ge_one (X : ℝ) (hX : 3 ≤ X) :
    1 ≤ Real.log X := by
  have hexp : Real.exp 1 ≤ X := by
    have h := Real.exp_one_lt_three
    linarith
  calc
    1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
    _ ≤ Real.log X := Real.log_le_log (Real.exp_pos _) hexp

private lemma dp_grid_tail_threshold (T S B C : ℝ) (j : ℕ)
    (hT : 1 ≤ T) (hS : 10 ≤ S) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    C * (2 ^ (j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.log (S * 2 ^ (j + 1 : ℕ)) + B * Real.log (T * S * (2 : ℝ) ^ j)) ^
          (1 / 2 : ℝ) ≤
      C * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) *
        (B + 2) * Real.log (T * S * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ) := by
  let N := (2 : ℝ) ^ j
  let Z := T * S * N
  let U := Real.log Z
  have hN : 1 ≤ N := by
    dsimp [N]
    exact one_le_pow₀ (by norm_num)
  have hZ : 3 ≤ Z := by
    dsimp [Z, N]
    have hSN : S ≤ S * (2 : ℝ) ^ j :=
      le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
    have hprod0 : 0 ≤ S * (2 : ℝ) ^ j := by positivity
    have hTZ : S * (2 : ℝ) ^ j ≤ T * S * (2 : ℝ) ^ j := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ T - 1) hprod0]
    linarith [hS, hSN, hTZ]
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  have hU : 1 ≤ U := dp_log_product_ge_one Z hZ
  have hZpos : 0 < Z := by linarith
  have htailArg : 0 < S * (2 : ℝ) ^ (j + 1) := by positivity
  have htailBase : S * (2 : ℝ) ^ (j + 1) ≤ 2 * Z := by
    dsimp [Z, N]
    rw [pow_succ]
    have hprod0 : 0 ≤ S * (2 : ℝ) ^ j := by positivity
    have hSN : S * (2 : ℝ) ^ j ≤ T * S * (2 : ℝ) ^ j := by
      nlinarith [mul_nonneg (by linarith : 0 ≤ T - 1) hprod0]
    nlinarith [hSN, show 0 ≤ (2 : ℝ) ^ j by positivity]
  have hlogTail : Real.log (S * (2 : ℝ) ^ (j + 1)) ≤ 2 * U := by
    have hlogMon := Real.log_le_log htailArg htailBase
    have hmul : Real.log (2 * Z) = Real.log 2 + Real.log Z :=
      Real.log_mul (by norm_num) hZpos.ne'
    have hlog2 : Real.log 2 ≤ 1 := by
      calc
        Real.log 2 ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) Real.exp_one_gt_two.le
        _ = 1 := Real.log_exp 1
    rw [hmul] at hlogMon
    dsimp [U]
    linarith
  have hlogsum : Real.log (S * (2 : ℝ) ^ (j + 1)) + B * U ≤ (B + 2) * U := by
    have hBu : 0 ≤ B * U := mul_nonneg hB (by linarith)
    dsimp [U] at *
    nlinarith [hlogTail, mul_nonneg hB (by linarith : 0 ≤ Real.log Z)]
  have hsum0 : 0 ≤ Real.log (S * (2 : ℝ) ^ (j + 1)) + B * U := by
    have harg3 : 3 ≤ S * (2 : ℝ) ^ (j + 1) := by
      have hp : 1 ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
      nlinarith [hS]
    have hlog' := dp_log_product_ge_one _ harg3
    have hlog0 : 0 ≤ Real.log (S * (2 : ℝ) ^ (j + 1)) := by linarith [hlog']
    positivity
  have hsumUpper0 : 0 ≤ (B + 2) * U := by positivity
  have hroot :
      (Real.log (S * (2 : ℝ) ^ (j + 1)) + B * U) ^ (1 / 2 : ℝ) ≤
        ((B + 2) * U) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hsum0 hlogsum (by norm_num)
  have hrootMul : ((B + 2) * U) ^ (1 / 2 : ℝ) =
      (B + 2) ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by linarith) (by linarith)]
  have hBpow : (B + 2) ^ (1 / 2 : ℝ) ≤ B + 2 := by
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) |>.trans_eq (Real.rpow_one _)
  have hscaleEq : (2 : ℝ) ^ (j + 1) = 2 * N := by
    dsimp [N]
    rw [pow_succ]
    ring
  have hscale : ((2 : ℝ) ^ (j + 1)) ^ (-(1 / 2 : ℝ)) ≤
      N ^ (-(1 / 2 : ℝ)) := by
    rw [hscaleEq]
    exact Real.rpow_le_rpow_of_nonpos hNpos (by nlinarith [hN])
      (by norm_num : (-(1 / 2 : ℝ)) ≤ 0)
  have hcoef0 : 0 ≤ C * N ^ (-(1 / 2 : ℝ)) := by positivity
  have hrootBound :
      (Real.log (S * (2 : ℝ) ^ (j + 1)) + B * U) ^ (1 / 2 : ℝ) ≤
        (B + 2) * U ^ (1 / 2 : ℝ) := by
    calc
      _ ≤ ((B + 2) * U) ^ (1 / 2 : ℝ) := hroot
      _ = (B + 2) ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) := hrootMul
      _ ≤ (B + 2) * U ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_right hBpow (Real.rpow_nonneg (by linarith) _)
  calc
    C * (2 ^ (j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.log (S * 2 ^ (j + 1 : ℕ)) + B * U) ^ (1 / 2 : ℝ) ≤
      C * N ^ (-(1 / 2 : ℝ)) * ((B + 2) * U ^ (1 / 2 : ℝ)) := by
      calc
        _ ≤ C * N ^ (-(1 / 2 : ℝ)) *
            (Real.log (S * (2 : ℝ) ^ (j + 1)) + B * U) ^ (1 / 2 : ℝ) := by
              have hCscale := mul_le_mul_of_nonneg_left hscale hC
              exact mul_le_mul_of_nonneg_right hCscale (Real.rpow_nonneg hsum0 _)
        _ ≤ C * N ^ (-(1 / 2 : ℝ)) * ((B + 2) * U ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrootBound hcoef0
    _ = C * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) *
        (B + 2) * Real.log (T * S * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ) := by
          dsimp [N, U, Z]
          ring

private lemma dp_grid_frequency_bad_bound (p L T S Cf cf B : ℝ)
    (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)) (hflow : IsGibbsFlow p L Φ)
    (hT : 1 ≤ T) (hS : 10 ≤ S) (hCf : 1 ≤ Cf) (hcf : 0 < cf)
    (m : ℕ) (hm : 1 ≤ m) (hRate : cf * B = (m : ℝ) + 200) (j : ℕ)
    (hTail : ∀ j' : ℕ, ∀ S' : ℝ, 10 ≤ S' → ∀ lam : ℝ, 0 < lam →
      gibbs p L {φ | ENNReal.ofReal (Cf * (2 ^ (j' + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (S' * 2 ^ (j' + 1 : ℕ)) + lam) ^ (1 / 2 : ℝ)) <
        holderNorm 0 (Set.Icc (-S') S') (highFreq (j' + 1) φ)} ≤
        ENNReal.ofReal (Cf * Real.exp (-cf * lam))) :
    gibbs p L (⋃ i : Fin (dpCount T ((T * S * (2 : ℝ) ^ j) ^ m) + 1),
      {φ | ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
          Real.log (T * S * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) <
        holderNorm 0 (Set.Icc (-S) S)
          (highFreq (j + 1) (fun x ↦ Φ φ (dpGridTime T
            ((T * S * (2 : ℝ) ^ j) ^ m) i.val, x)))}) ≤
      ENNReal.ofReal (3 * Cf * T * (T * S * (2 : ℝ) ^ j) ^ (-200 : ℝ)) := by
  let Z := T * S * (2 : ℝ) ^ j
  let X := Z ^ m
  let d := (m : ℝ) + 200
  let E : Fin (dpCount T X + 1) → Set C(ℝ, ℂ) := fun i ↦
    {φ | ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
        Real.log Z ^ (1 / 2 : ℝ)) < holderNorm 0 (Set.Icc (-S) S)
          (highFreq (j + 1) (fun x ↦ Φ φ (dpGridTime T X i.val, x)))}
  have hB : 0 < B := by
    have hd : 0 < (m : ℝ) + 200 := by positivity
    nlinarith [hRate, hcf]
  have hZ : 3 ≤ Z := by
    dsimp [Z]
    have hpow : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hTS : 10 ≤ T * S := by nlinarith [hT, hS]
    calc
      3 ≤ T * S := by linarith
      _ ≤ T * S * (2 : ℝ) ^ j := by
        exact le_mul_of_one_le_right (by positivity) hpow
  have hZpos : 0 < Z := by linarith
  have hlogZ : 1 ≤ Real.log Z := dp_log_product_ge_one Z hZ
  have hX : 2 ≤ X := by
    dsimp [X]
    have hZ1 : 1 ≤ Z := by linarith
    have hpow : 1 ≤ Z ^ m := one_le_pow₀ hZ1
    have hmpos : 0 < m := by omega
    have hZlarger : 2 ≤ Z ^ m := by
      cases m with
      | zero => omega
      | succ n =>
          have hn : 1 ≤ Z ^ n := one_le_pow₀ hZ1
          have hZtwo : 2 ≤ Z := by linarith
          nlinarith [pow_succ Z n]
    exact hZlarger
  have hcount : (dpCount T X : ℝ) + 1 ≤ 3 * T * X :=
    dp_grid_count_le T X hT hX
  have hlam : 0 < B * Real.log Z := by positivity
  have hthreshold := dp_grid_tail_threshold T S B Cf j hT hS (by linarith) (by linarith)
  have hExp : Real.exp (-cf * (B * Real.log Z)) ≤ Z ^ (-d) := by
    have heq : -cf * (B * Real.log Z) = -d * Real.log Z := by
      have hcoeff : cf * B = d := by simpa [d] using hRate
      calc
        -cf * (B * Real.log Z) = -(cf * B) * Real.log Z := by ring
        _ = -d * Real.log Z := by rw [hcoeff]
    rw [heq]
    exact dp_exp_power_le_of Z d d (by linarith) (by positivity) le_rfl
  have hcell (i : Fin (dpCount T X + 1)) :
      gibbs p L (E i) ≤ ENNReal.ofReal (Cf * Z ^ (-d)) := by
    let τ := dpGridTime T X i.val
    let Ebase : Set C(ℝ, ℂ) := {φ | ENNReal.ofReal
      (Cf * (2 ^ (j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.log (S * 2 ^ (j + 1 : ℕ)) + B * Real.log Z) ^ (1 / 2 : ℝ)) <
      holderNorm 0 (Set.Icc (-S) S) (highFreq (j + 1) φ)}
    have hsubset : E i ⊆ {φ | (Φ φ).curry τ ∈ Ebase} := by
      intro φ hφ
      have hφ' : ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) *
          (B + 2) * Real.log Z ^ (1 / 2 : ℝ)) < holderNorm 0 (Set.Icc (-S) S)
            (highFreq (j + 1) (fun x ↦ Φ φ (τ, x))) := by
        simpa [E, τ, Z, X] using hφ
      have hcut : Cf * (2 ^ (j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (S * 2 ^ (j + 1 : ℕ)) + B * Real.log Z) ^ (1 / 2 : ℝ) ≤
        Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ) := by
        simpa [Z] using hthreshold
      have hcut' := ENNReal.ofReal_le_ofReal hcut
      have hlarge : ENNReal.ofReal (Cf * (2 ^ (j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (S * 2 ^ (j + 1 : ℕ)) + B * Real.log Z) ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-S) S) (highFreq (j + 1)
          (fun x ↦ Φ φ (τ, x))) := lt_of_le_of_lt hcut' hφ'
      have hfunc : (fun x : ℝ ↦ Φ φ (τ, x)) = (Φ φ).curry τ := by
        funext x
        rfl
      rw [hfunc] at hlarge
      simpa [Ebase, τ] using hlarge
    have hslice := hflow.gibbs_slice_le τ Ebase
    have hbase := hTail (j) S hS (B * Real.log Z) hlam
    have hmeasure := (measure_mono hsubset).trans hslice
    have hfinal : ENNReal.ofReal (Cf * Real.exp (-cf * (B * Real.log Z))) ≤
        ENNReal.ofReal (Cf * Z ^ (-d)) := by
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_left hExp (by linarith)
    calc
      gibbs p L (E i) ≤ gibbs p L {φ | ENNReal.ofReal
          (Cf * (2 ^ (j + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.log (S * 2 ^ (j + 1 : ℕ)) + B * Real.log Z) ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-S) S) (highFreq (j + 1) φ)} := hmeasure
      _ ≤ ENNReal.ofReal (Cf * Real.exp (-cf * (B * Real.log Z))) := by
        simpa [Ebase, τ, neg_mul] using hbase
      _ ≤ ENNReal.ofReal (Cf * Z ^ (-d)) := hfinal
  have hq : 0 ≤ Cf * Z ^ (-d) := by positivity
  have hunion := dp_finite_union_bound (gibbs p L) (dpCount T X + 1) E
    (Cf * Z ^ (-d)) hq hcell
  have hcountNat : ((dpCount T X + 1 : ℕ) : ℝ) ≤ 3 * T * X := by
    exact_mod_cast hcount
  have hXeq : X = Z ^ (m : ℝ) := by
    dsimp [X]
    exact (Real.rpow_natCast Z m).symm
  have hpower : X * Z ^ (-d) = Z ^ (-200 : ℝ) := by
    calc
      X * Z ^ (-d) = Z ^ (m : ℝ) * Z ^ (-d) := by rw [hXeq]
      _ = Z ^ ((m : ℝ) + (-d)) := by rw [← Real.rpow_add hZpos]
      _ = Z ^ (-200 : ℝ) := by
        congr 1
        dsimp [d]
        ring
  calc
    gibbs p L (⋃ i : Fin (dpCount T X + 1), E i) ≤
        ENNReal.ofReal (((dpCount T X + 1 : ℕ) : ℝ) * (Cf * Z ^ (-d))) := hunion
    _ ≤ ENNReal.ofReal (3 * Cf * T * Z ^ (-200 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      have hmul := mul_le_mul_of_nonneg_right hcountNat hq
      calc
        ((dpCount T X + 1 : ℕ) : ℝ) * (Cf * Z ^ (-d)) ≤
            (3 * T * X) * (Cf * Z ^ (-d)) := hmul
        _ = 3 * Cf * T * (X * Z ^ (-d)) := by ring
        _ = 3 * Cf * T * Z ^ (-200 : ℝ) := by rw [hpower]

private lemma dp_grid_pair_power_bound (T R : ℝ) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (k j : ℕ) :
    T * (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (-200 : ℝ) ≤
      (T * R) ^ (-100 : ℝ) * ((2 : ℝ) ^ (-100 : ℝ)) ^ k *
        ((2 : ℝ) ^ (-100 : ℝ)) ^ j := by
  let X := T * R
  let Y := (2 : ℝ) ^ (k + j)
  have hX : 1 ≤ X := by dsimp [X]; nlinarith [hT, hR]
  have hXpos : 0 < X := by linarith
  have hY : 1 ≤ Y := by dsimp [Y]; exact one_le_pow₀ (by norm_num)
  have hYpos : 0 < Y := by linarith
  have hZ : T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j = X * Y := by
    dsimp [X, Y]
    rw [pow_add]
    ring
  have hsplit : (X * Y) ^ (-200 : ℝ) = X ^ (-200 : ℝ) * Y ^ (-200 : ℝ) := by
    rw [Real.mul_rpow (by positivity) (by positivity)]
  have hYpow : Y ^ (-200 : ℝ) ≤ Y ^ (-100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  have hXfactor : T * X ^ (-200 : ℝ) ≤ X ^ (-100 : ℝ) := by
    have hTX : T ≤ X := by dsimp [X]; nlinarith [hT, hR]
    have hbase : T * X ^ (-200 : ℝ) ≤ X * X ^ (-200 : ℝ) :=
      mul_le_mul_of_nonneg_right hTX (Real.rpow_nonneg (le_of_lt hXpos) _)
    have hpow : X * X ^ (-200 : ℝ) = X ^ (-199 : ℝ) := by
      calc
        X * X ^ (-200 : ℝ) = X ^ (1 : ℝ) * X ^ (-200 : ℝ) := by
          rw [Real.rpow_one]
        _ = X ^ ((1 : ℝ) + (-200 : ℝ)) := by rw [← Real.rpow_add hXpos]
        _ = X ^ (-199 : ℝ) := by
          congr 1
          norm_num
    calc
      T * X ^ (-200 : ℝ) ≤ X ^ (-199 : ℝ) := by rw [← hpow]; exact hbase
      _ ≤ X ^ (-100 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hYpowNat : Y ^ (-100 : ℝ) = ((2 : ℝ) ^ (-100 : ℝ)) ^ (k + j) := by
    dsimp [Y]
    calc
      ((2 : ℝ) ^ (k + j)) ^ (-100 : ℝ) =
          (2 : ℝ) ^ ((k + j : ℕ) * (-100 : ℝ)) := by
            rw [← Real.rpow_natCast]
            rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ ((-100 : ℝ) * (k + j : ℕ)) := by
        congr 1
        push_cast
        ring
      _ = ((2 : ℝ) ^ (-100 : ℝ)) ^ (k + j) :=
        Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-100) (k + j)
  have hYsplit : ((2 : ℝ) ^ (-100 : ℝ)) ^ (k + j) =
      ((2 : ℝ) ^ (-100 : ℝ)) ^ k * ((2 : ℝ) ^ (-100 : ℝ)) ^ j := by
    rw [pow_add]
  calc
    T * (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (-200 : ℝ) =
        (T * X ^ (-200 : ℝ)) * Y ^ (-200 : ℝ) := by rw [hZ, hsplit]; ring
    _ ≤ X ^ (-100 : ℝ) * Y ^ (-100 : ℝ) :=
      mul_le_mul hXfactor hYpow (Real.rpow_nonneg (le_of_lt hYpos) _)
        (Real.rpow_nonneg (le_of_lt hXpos) _)
    _ = (T * R) ^ (-100 : ℝ) * ((2 : ℝ) ^ (-100 : ℝ)) ^ k *
        ((2 : ℝ) ^ (-100 : ℝ)) ^ j := by
          rw [hYpowNat, hYsplit]
          dsimp [X]
          ring

private lemma dp_grid_frequency_union_bound (p L T R Cf cf B : ℝ)
    (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)) (hflow : IsGibbsFlow p L Φ)
    (hT : 1 ≤ T) (hR : 10 ≤ R) (hCf : 1 ≤ Cf) (hcf : 0 < cf)
    (m : ℕ) (hm : 1 ≤ m) (hRate : cf * B = (m : ℝ) + 200)
    (hTail : ∀ j' : ℕ, ∀ S' : ℝ, 10 ≤ S' → ∀ lam : ℝ, 0 < lam →
      gibbs p L {φ | ENNReal.ofReal (Cf * (2 ^ (j' + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (S' * 2 ^ (j' + 1 : ℕ)) + lam) ^ (1 / 2 : ℝ)) <
        holderNorm 0 (Set.Icc (-S') S') (highFreq (j' + 1) φ)} ≤
        ENNReal.ofReal (Cf * Real.exp (-cf * lam))) :
    gibbs p L (⋃ k : ℕ, ⋃ j : ℕ,
      ⋃ i : Fin (dpCount T
        ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) + 1),
        {φ | ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
            Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R))
            (highFreq (j + 1) (fun x ↦ Φ φ (dpGridTime T
              ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) i.val, x)))}) ≤
      ENNReal.ofReal (12 * Cf * (T * R) ^ (-100 : ℝ)) := by
  let r := (2 : ℝ) ^ (-100 : ℝ)
  let A := 3 * Cf * (T * R) ^ (-100 : ℝ)
  let E : ℕ → ℕ → Set C(ℝ, ℂ) := fun k j ↦
    ⋃ i : Fin (dpCount T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) + 1),
      {φ | ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
          Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) <
        holderNorm 0 (Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R))
          (highFreq (j + 1) (fun x ↦ Φ φ (dpGridTime T
            ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) i.val, x)))}
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  have hr1 : r < 1 := by
    dsimp [r]
    have hpow : (2 : ℝ) ^ (-100 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    exact lt_of_le_of_lt hpow (by norm_num [Real.rpow_neg_one])
  have hseries : Summable (fun n : ℕ ↦ r ^ n) := summable_geometric_of_lt_one hr0 hr1
  have hseriesValue : ∑' n : ℕ, r ^ n ≤ 2 := by
    rw [tsum_geometric_of_lt_one hr0 hr1]
    have hrhalf : r ≤ 1 / 2 := by
      dsimp [r]
      have hpow : (2 : ℝ) ^ (-100 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa [Real.rpow_neg_one] using hpow
    have hinv : (1 - r)⁻¹ ≤ 2 := by
      calc
        (1 - r)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        _ = 2 := by norm_num
    exact hinv
  have hterm (k j : ℕ) :
      3 * Cf * T * (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (-200 : ℝ) ≤
        A * r ^ k * r ^ j := by
    have hbase := dp_grid_pair_power_bound T R hT hR k j
    calc
      3 * Cf * T * (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (-200 : ℝ) ≤
          3 * Cf * (T * R) ^ (-100 : ℝ) *
            ((2 : ℝ) ^ (-100 : ℝ)) ^ k * ((2 : ℝ) ^ (-100 : ℝ)) ^ j := by
              have hcoef : 0 ≤ 3 * Cf := by positivity
              calc
                _ = 3 * Cf * (T * (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (-200 : ℝ)) :=
                  by ring
                _ ≤ 3 * Cf * ((T * R) ^ (-100 : ℝ) *
                    ((2 : ℝ) ^ (-100 : ℝ)) ^ k * ((2 : ℝ) ^ (-100 : ℝ)) ^ j) :=
                  mul_le_mul_of_nonneg_left hbase hcoef
                _ = 3 * Cf * (T * R) ^ (-100 : ℝ) *
                    ((2 : ℝ) ^ (-100 : ℝ)) ^ k * ((2 : ℝ) ^ (-100 : ℝ)) ^ j := by ring
      _ = A * r ^ k * r ^ j := by dsimp [A, r]
  have hsingle (k : ℕ) :
      gibbs p L (⋃ j : ℕ, E k j) ≤ ENNReal.ofReal (2 * A * r ^ k) := by
    have houter : gibbs p L (⋃ j : ℕ, E k j) ≤
        ∑' j : ℕ, ENNReal.ofReal (A * r ^ k * r ^ j) := by
      calc
        gibbs p L (⋃ j : ℕ, E k j) ≤ ∑' j : ℕ, gibbs p L (E k j) := measure_iUnion_le _
        _ ≤ ∑' j : ℕ, ENNReal.ofReal (A * r ^ k * r ^ j) := by
          apply tsum_le_tsum
          intro j
          have hSk : 10 ≤ (2 : ℝ) ^ k * R := by
            have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
            nlinarith [hR]
          have hcell := dp_grid_frequency_bad_bound p L T ((2 : ℝ) ^ k * R)
            Cf cf B Φ hflow hT hSk hCf hcf m hm hRate j hTail
          have hterm' := hterm k j
          simpa [E] using hcell.trans (ENNReal.ofReal_le_ofReal hterm')
    have hRealNonneg : ∀ j, 0 ≤ A * r ^ k * r ^ j := by intro j; positivity
    have hRealSum : Summable (fun j : ℕ ↦ A * r ^ k * r ^ j) := by
      exact hseries.mul_left (A * r ^ k)
    have hsum :
        (∑' j : ℕ, ENNReal.ofReal (A * r ^ k * r ^ j)) ≤
          ENNReal.ofReal (2 * A * r ^ k) := by
      calc
        _ = ENNReal.ofReal (∑' j : ℕ, A * r ^ k * r ^ j) :=
          (ENNReal.ofReal_tsum_of_nonneg hRealNonneg hRealSum).symm
        _ = ENNReal.ofReal (A * r ^ k * ∑' j : ℕ, r ^ j) := by rw [tsum_mul_left]
        _ ≤ ENNReal.ofReal (2 * A * r ^ k) := by
          apply ENNReal.ofReal_le_ofReal
          have hcoeff : 0 ≤ A * r ^ k := by positivity
          calc
            A * r ^ k * ∑' j : ℕ, r ^ j ≤ A * r ^ k * 2 :=
              mul_le_mul_of_nonneg_left hseriesValue hcoeff
            _ = 2 * A * r ^ k := by ring
    exact houter.trans hsum
  have houter : gibbs p L (⋃ k : ℕ, ⋃ j : ℕ, E k j) ≤
      ∑' k : ℕ, ENNReal.ofReal (2 * A * r ^ k) := by
    calc
      gibbs p L (⋃ k : ℕ, ⋃ j : ℕ, E k j) ≤
          ∑' k : ℕ, gibbs p L (⋃ j : ℕ, E k j) := measure_iUnion_le _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal (2 * A * r ^ k) := by
        apply tsum_le_tsum
        exact hsingle
  have hRealNonneg : ∀ k, 0 ≤ 2 * A * r ^ k := by intro k; positivity
  have hRealSum : Summable (fun k : ℕ ↦ 2 * A * r ^ k) := by
    exact hseries.mul_left (2 * A)
  have hsum : (∑' k : ℕ, ENNReal.ofReal (2 * A * r ^ k)) ≤ ENNReal.ofReal (4 * A) := by
    calc
      _ = ENNReal.ofReal (∑' k : ℕ, 2 * A * r ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg hRealNonneg hRealSum).symm
      _ = ENNReal.ofReal (2 * A * ∑' k : ℕ, r ^ k) := by rw [tsum_mul_left]
      _ ≤ ENNReal.ofReal (4 * A) := by
        apply ENNReal.ofReal_le_ofReal
        have hcoeff : 0 ≤ 2 * A := by positivity
        calc
          2 * A * ∑' k : ℕ, r ^ k ≤ 2 * A * 2 :=
            mul_le_mul_of_nonneg_left hseriesValue hcoeff
          _ = 4 * A := by ring
  calc
    gibbs p L (⋃ k : ℕ, ⋃ j : ℕ, E k j) ≤
        ENNReal.ofReal (4 * A) := houter.trans hsum
    _ = ENNReal.ofReal (12 * Cf * (T * R) ^ (-100 : ℝ)) := by
      congr 1
      dsimp [A]
      ring

private lemma dp_grid_time_mem (T X : ℝ) (hT : 1 ≤ T) (hX : 1 ≤ X) (i : ℕ) :
    dpGridTime T X i ∈ Set.Icc (-T) T := by
  have hXpos : 0 < X := by linarith
  have hnonneg : 0 ≤ (i : ℝ) / X := by positivity
  constructor
  · dsimp [dpGridTime]
    exact le_min (by linarith) (by linarith)
  · dsimp [dpGridTime]
    exact min_le_right _ _

private lemma dp_interpolation_scalar (Z N ell : ℝ) (hZ : 3 ≤ Z) (hN : 1 ≤ N)
    (hNle : N ≤ Z) (hell : 1 ≤ ell) (hellle : ell ≤ Z) :
    Z ^ (-4 : ℝ) * ell ^ 2 ≤ N ^ (-(1 / 2 : ℝ)) * Real.sqrt ell := by
  have hZ1 : 1 ≤ Z := by linarith
  have hZpos : 0 < Z := by linarith
  have hEllSq : ell ^ 2 ≤ Z ^ (2 : ℝ) := by
    calc
      ell ^ 2 ≤ Z ^ 2 := (sq_le_sq₀ (by linarith) (by linarith)).2 hellle
      _ = Z ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
  have hleft : Z ^ (-4 : ℝ) * ell ^ 2 ≤ Z ^ (-2 : ℝ) := by
    calc
      Z ^ (-4 : ℝ) * ell ^ 2 ≤ Z ^ (-4 : ℝ) * Z ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left hEllSq (Real.rpow_nonneg (by linarith) _)
      _ = Z ^ (-2 : ℝ) := by
        rw [← Real.rpow_add hZpos]
        congr 1
        norm_num
  have hpow : Z ^ (-2 : ℝ) ≤ Z ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hZ1 (by norm_num)
  have hNpos : 0 < N := by linarith
  have hNpow : Z ^ (-(1 / 2 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hNpos hNle (by norm_num)
  have hsqrt : 1 ≤ Real.sqrt ell := by
    rw [Real.one_le_sqrt]
    exact hell
  calc
    Z ^ (-4 : ℝ) * ell ^ 2 ≤ Z ^ (-2 : ℝ) := hleft
    _ ≤ Z ^ (-(1 / 2 : ℝ)) := hpow
    _ ≤ N ^ (-(1 / 2 : ℝ)) := hNpow
    _ ≤ N ^ (-(1 / 2 : ℝ)) * Real.sqrt ell := by
      have hcoef : 0 ≤ N ^ (-(1 / 2 : ℝ)) := by positivity
      calc
        N ^ (-(1 / 2 : ℝ)) = N ^ (-(1 / 2 : ℝ)) * 1 := by ring
        _ ≤ N ^ (-(1 / 2 : ℝ)) * Real.sqrt ell :=
          mul_le_mul_of_nonneg_left hsqrt hcoef

private lemma dp_kernel_integrable (k : ℕ) (N : ℝ) (hN : 0 < N) :
    Integrable (lpKernelD k N) := by
  change Integrable (fun x : ℝ ↦ (N : ℂ) ^ (k + 1) * lpKernelDeriv k (N * x))
  exact ((lpKernelDeriv k).integrable.comp_mul_left' hN.ne').const_mul _

private lemma dp_lowPass_sub_bounded (N : ℝ) (hN : 0 < N) (f g : C(ℝ, ℂ))
    (B D : ℝ) (hB : ∀ x, ‖f x‖ ≤ B) (hD : ∀ x, ‖g x‖ ≤ D) (x : ℝ) :
    lowPass N (fun y ↦ f y - g y) x = lowPass N f x - lowPass N g x := by
  have hi (f : C(ℝ, ℂ)) (B : ℝ) (hb : ∀ x, ‖f x‖ ≤ B) :
      Integrable (fun y ↦ lpKernelD 0 N (x - y) * f y) :=
    ((volume.measurePreserving_sub_left x).integrable_comp_of_integrable
      (dp_kernel_integrable 0 N hN)).mul_bdd f.continuous.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  simp only [← lowPassD_zero N, lowPassD]
  simp_rw [mul_sub]
  exact integral_sub (hi f B hB) (hi g D hD)

private lemma dp_lowPass_sub_periodic (N P : ℝ) (hN : 0 < N) (hP : 0 < P)
    (u : C(ℝ × ℝ, ℂ)) (hper : ∀ t x, u (t, x + P) = u (t, x))
    (T : ℝ) (t s : ℝ)
    (ht : t ∈ Set.Icc (-T) T) (hs : s ∈ Set.Icc (-T) T) (x : ℝ) :
    lowPass N (fun y ↦ u (t, y) - u (s, y)) x =
      lowPass N (fun y ↦ u (t, y)) x - lowPass N (fun y ↦ u (s, y)) x := by
  obtain ⟨B, hB⟩ := exists_bound_of_periodic u P hP hper T
  have htB : ∀ y, ‖u (t, y)‖ ≤ B := fun y ↦ hB t ht y
  have hsB : ∀ y, ‖u (s, y)‖ ≤ B := fun y ↦ hB s hs y
  exact dp_lowPass_sub_bounded N hN (u.curry t) (u.curry s) B B
    (by simpa using htB) (by simpa using hsB) x

private lemma dp_holder_zero_bound_of_pointwise (I : Set ℝ) (f : ℝ → ℂ)
    (B : ℝ)
    (hf : ∀ x ∈ I, ‖f x‖ ≤ B) :
    holderNorm 0 I f ≤ ENNReal.ofReal B := by
  rw [holderNorm_zero_eq]
  apply iSup₂_le
  intro x hx
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hf x hx)

private lemma dp_highFreq_increment_bound (T S N α H W D Cp : ℝ) (j : ℕ)
    (hNdef : N = (2 : ℝ) ^ j)
    (hT : 1 ≤ T) (hS : 10 ≤ S) (hN : 1 ≤ N)
    (_hα : 0 < α) (hD : 1 ≤ D) (hH : 0 ≤ H) (hW : 0 ≤ W)
    (hCp : 0 < Cp)
    (hLow : ∀ R' : ℝ, 10 ≤ R' → ∀ N' : ℝ, 1 ≤ N' → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      holderNorm 0 (Set.Icc (-R') R') (lowPass N' f) ≤
        ENNReal.ofReal (Cp * N' ^ (0 : ℝ)) *
          holderNorm 0 (Set.Icc (-2 * R') (2 * R')) f +
        ENNReal.ofReal (Cp * (R' * N') ^ (-D : ℝ)) * weightedL1 D f)
    (u : C(ℝ × ℝ, ℂ))
    (t s x : ℝ) (_ht : t ∈ Set.Icc (-T) T) (_hs : s ∈ Set.Icc (-T) T)
    (hdt : 0 < |t - s|) (_hdt1 : |t - s| ≤ 1)
    (hx : x ∈ Set.Icc (-S) S)
    (hHead : ∀ y ∈ Set.Icc (-2 * S) (2 * S),
      ‖u (t, y) - u (s, y)‖ ≤ H * |t - s| ^ α *
        Real.log (T + S) ^ (2 : ℝ))
    (hWeight : weightedL1 D (fun y ↦ u (t, y) - u (s, y)) ≤
      ENNReal.ofReal (W * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ))) :
    ‖highFreq (j + 1) (fun y ↦ u (t, y) - u (s, y)) x‖ ≤
      (H + Cp * H + Cp * W) * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ) := by
  let g := fun y : ℝ ↦ u (t, y) - u (s, y)
  have hgcont : Continuous g := by
    exact (u.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (u.continuous.comp (continuous_const.prodMk continuous_id))
  have hgmeas : AEStronglyMeasurable g volume := hgcont.aestronglyMeasurable
  have hlocal : holderNorm 0 (Set.Icc (-2 * S) (2 * S)) g ≤
      ENNReal.ofReal (H * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ)) := by
    apply dp_holder_zero_bound_of_pointwise _ _ _
    intro y hy
    exact hHead y hy
  have hlow := hLow S hS N hN g hgmeas
  have hNzero : N ^ (0 : ℝ) = 1 := by simp
  have hlog : 0 < Real.log (T + S) := Real.log_pos (by nlinarith [hT, hS])
  have hpow : 0 < |t - s| ^ α := Real.rpow_pos_of_pos hdt α
  have hlowBound : holderNorm 0 (Set.Icc (-S) S) (lowPass N g) ≤
      ENNReal.ofReal ((Cp * H + Cp * W) * |t - s| ^ α *
        Real.log (T + S) ^ (2 : ℝ)) := by
    have hscale : 1 ≤ S * N := by nlinarith [hS, hN]
    have htail : (S * N) ^ (-D) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hscale (by linarith)
    have hcoeff : 0 ≤ Cp * (S * N) ^ (-D) := by positivity
    have hsum :
        ENNReal.ofReal (Cp * N ^ (0 : ℝ)) * holderNorm 0 (Set.Icc (-2 * S) (2 * S)) g +
          ENNReal.ofReal (Cp * (S * N) ^ (-D)) * weightedL1 D g ≤
        ENNReal.ofReal ((Cp * H + Cp * W) * |t - s| ^ α *
          Real.log (T + S) ^ (2 : ℝ)) := by
      calc
        _ ≤ ENNReal.ofReal (Cp * N ^ (0 : ℝ)) * ENNReal.ofReal
              (H * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ)) +
            ENNReal.ofReal (Cp * (S * N) ^ (-D)) * ENNReal.ofReal
              (W * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ)) := by
          gcongr
        _ = ENNReal.ofReal
            (Cp * N ^ (0 : ℝ) * (H * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ))) +
            ENNReal.ofReal
              (Cp * (S * N) ^ (-D) * (W * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hcoeff]
        _ = ENNReal.ofReal
            (Cp * N ^ (0 : ℝ) * H * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ) +
              Cp * (S * N) ^ (-D) * W * |t - s| ^ α *
                Real.log (T + S) ^ (2 : ℝ)) := by
          have hleft : 0 ≤ Cp * N ^ (0 : ℝ) * H * |t - s| ^ α *
              Real.log (T + S) ^ (2 : ℝ) := by positivity
          have hright : 0 ≤ Cp * (S * N) ^ (-D) * W * |t - s| ^ α *
              Real.log (T + S) ^ (2 : ℝ) := by positivity
          rw [ENNReal.ofReal_add hleft hright]
          congr 1 <;> ring_nf
        _ ≤ ENNReal.ofReal ((Cp * H + Cp * W) * |t - s| ^ α *
              Real.log (T + S) ^ (2 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          have hfac : 0 ≤ |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ) := by positivity
          calc
            _ = (Cp * N ^ (0 : ℝ) * H + Cp * (S * N) ^ (-D) * W) *
                (|t - s| ^ α * Real.log (T + S) ^ (2 : ℝ)) := by ring_nf
            _ ≤ (Cp * H + Cp * W) *
                (|t - s| ^ α * Real.log (T + S) ^ (2 : ℝ)) := by
                  have htailC : Cp * (S * N) ^ (-D) ≤ Cp := by
                    calc
                      Cp * (S * N) ^ (-D) ≤ Cp * 1 :=
                        mul_le_mul_of_nonneg_left htail hCp.le
                      _ = Cp := by ring
                  have hcoefBound :
                      Cp * N ^ (0 : ℝ) * H + Cp * (S * N) ^ (-D) * W ≤
                        Cp * H + Cp * W := by
                    rw [hNzero]
                    have hterm : Cp * (S * N) ^ (-D) * W ≤ Cp * W :=
                      mul_le_mul_of_nonneg_right htailC hW
                    nlinarith
                  exact mul_le_mul_of_nonneg_right hcoefBound hfac
            _ = (Cp * H + Cp * W) * |t - s| ^ α *
                Real.log (T + S) ^ (2 : ℝ) := by ring_nf
    exact hlow.trans hsum
  have hheadPoint : ‖g x‖ ≤ H * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ) :=
    hHead x (by
      constructor
      · rcases hx with ⟨hxlo, _⟩
        nlinarith [hS]
      · rcases hx with ⟨_, hxhi⟩
        nlinarith [hS])
  have hlowPoint : ‖lowPass N g x‖ ≤
      (Cp * H + Cp * W) * |t - s| ^ α * Real.log (T + S) ^ (2 : ℝ) := by
    have hsup : ‖lowPass N g x‖ₑ ≤ holderNorm 0 (Set.Icc (-S) S) (lowPass N g) := by
      rw [holderNorm_zero_eq]
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    have hsup' : ‖lowPass N g x‖ₑ ≤
        ENNReal.ofReal ((Cp * H + Cp * W) * |t - s| ^ α *
          Real.log (T + S) ^ (2 : ℝ)) := by
      exact hsup.trans hlowBound
    rw [← ofReal_norm] at hsup'
    have hbound : 0 ≤ (Cp * H + Cp * W) * |t - s| ^ α *
        Real.log (T + S) ^ (2 : ℝ) := by positivity
    exact (ENNReal.ofReal_le_ofReal_iff hbound).mp hsup'
  have hfreqEq : highFreq (j + 1) (fun y ↦ u (t, y) - u (s, y)) x =
      g x - lowPass N g x := by
    rw [highFreq, lowFreq_succ, hNdef]
  calc
    ‖highFreq (j + 1) (fun y ↦ u (t, y) - u (s, y)) x‖ =
        ‖g x - lowPass N g x‖ := by rw [hfreqEq]
    _ ≤ ‖g x‖ + ‖lowPass N g x‖ := norm_sub_le _ _
    _ ≤ (H + Cp * H + Cp * W) * |t - s| ^ α *
        Real.log (T + S) ^ (2 : ℝ) := by
      nlinarith [hheadPoint, hlowPoint]

private lemma dp_highFreq_time_interpolation (T R α H Cw Cp Cf B : ℝ) (m : ℕ)
    (hT : 1 ≤ T) (hR : 10 ≤ R) (hm : 1 ≤ m) (hmalpha : 4 ≤ (m : ℝ) * α)
    (hB : 0 ≤ B) (hα : 0 < α) (hH : 0 ≤ H)
    (hCw : 0 < Cw) (hCp : 0 < Cp) (hCf : 0 ≤ Cf)
    (hLow : ∀ R' : ℝ, 10 ≤ R' → ∀ N' : ℝ, 1 ≤ N' → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      holderNorm 0 (Set.Icc (-R') R') (lowPass N' f) ≤
        ENNReal.ofReal (Cp * N' ^ (0 : ℝ)) *
          holderNorm 0 (Set.Icc (-2 * R') (2 * R')) f +
        ENNReal.ofReal (Cp * (R' * N') ^ (-2 : ℝ)) * weightedL1 2 f)
    (hWeighted : ∀ S' : ℝ, 10 ≤ S' → ∀ B' : ℝ, 0 ≤ B' → ∀ f : ℝ → ℂ,
      (∀ x, ‖f x‖ ≤ B' * Real.log (S' + jp x) ^ (2 : ℝ)) →
      weightedL1 2 f ≤ ENNReal.ofReal (Cw * B' * Real.log S' ^ (2 : ℝ)))
    (u : C(ℝ × ℝ, ℂ)) (P : ℝ) (hP : 0 < P)
    (hper : ∀ t x, u (t, x + P) = u (t, x))
    (hTimes : ∀ k : ℕ,
      mixedHolderNorm α 0 (Set.Icc (-T) T)
        (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) u ≤
          ENNReal.ofReal (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)))
    (hGrid : ∀ k j : ℕ,
      ∀ i : Fin (dpCount T
        ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) + 1),
        holderNorm 0 (Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R))
            (highFreq (j + 1) (fun x ↦ u
              (dpGridTime T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) i.val, x))) ≤
          ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
            Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)))
    (t : ℝ) (ht : t ∈ Set.Icc (-T) T) (k j : ℕ) (x : ℝ)
    (hx : x ∈ Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R)) :
    ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
      Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
        Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ) +
      (H + Cp * H + Cp * (4 * Cw * H)) *
        (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (-4 : ℝ) *
          Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ) := by
  let S := (2 : ℝ) ^ k * R
  let N := (2 : ℝ) ^ j
  let Z := T * S * N
  let X := Z ^ m
  let ell := Real.log (T + S)
  have hS : 10 ≤ S := by
    dsimp [S]
    have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [hR]
  have hN : 1 ≤ N := by
    dsimp [N]
    exact one_le_pow₀ (by norm_num)
  have hZ : 3 ≤ Z := by
    dsimp [Z, S, N]
    have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hj : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hTS : 10 ≤ T * ((2 : ℝ) ^ k * R) := by nlinarith [hT, hR, hk]
    exact le_trans (by linarith) (le_mul_of_one_le_right (by positivity) hj)
  have hX : 2 ≤ X := by
    dsimp [X]
    have hZ1 : 1 ≤ Z := by linarith
    cases m with
    | zero => omega
    | succ n =>
        have hn : 1 ≤ Z ^ n := one_le_pow₀ hZ1
        have h3 := mul_le_mul hn hZ (by norm_num) (by linarith only [hn])
        rw [pow_succ]
        linarith only [h3]
  have hXone : 1 ≤ X := by linarith
  obtain ⟨i, hcover⟩ := dp_grid_cover T X hXone t ht
  let τ := dpGridTime T X i.val
  have hτ : τ ∈ Set.Icc (-T) T := dp_grid_time_mem T X hT hXone i.val
  have hdtle : |t - τ| ≤ X⁻¹ := by simpa [τ] using hcover
  have hdtone : X⁻¹ ≤ 1 := by
    simpa using one_div_le_one_div_of_le (by norm_num : 0 < (1 : ℝ)) hXone
  have hdt1 : |t - τ| ≤ 1 := hdtle.trans hdtone
  have hGridPoint : ‖highFreq (j + 1) (fun y ↦ u (τ, y)) x‖ ≤
      Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ) := by
    have hsup : ‖highFreq (j + 1) (fun y ↦ u (τ, y)) x‖ₑ ≤
        holderNorm 0 (Set.Icc (-S) S) (highFreq (j + 1) (fun y ↦ u (τ, y))) := by
      rw [holderNorm_zero_eq]
      exact le_iSup_of_le x (le_iSup_of_le hx le_rfl)
    have hbound := hGrid k j i
    have hsup' : ‖highFreq (j + 1) (fun y ↦ u (τ, y)) x‖ₑ ≤
        ENNReal.ofReal (Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ)) := by
      exact hsup.trans (by simpa [S, N, Z, τ] using hbound)
    rw [← ofReal_norm] at hsup'
    have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg (by linarith [hZ])
    have hthreshold : 0 ≤ Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ) := by
      positivity
    exact (ENNReal.ofReal_le_ofReal_iff hthreshold).mp hsup'
  by_cases hzero : t = τ
  · change ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
      Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ) +
        (H + Cp * H + Cp * (4 * Cw * H)) * Z ^ (-4 : ℝ) * ell ^ (2 : ℝ)
    have hgrid : ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
        Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ) := by
      simpa [hzero] using hGridPoint
    have herror : 0 ≤
        (H + Cp * H + Cp * (4 * Cw * H)) * Z ^ (-4 : ℝ) * ell ^ (2 : ℝ) := by
      have hcoef : 0 ≤ H + Cp * H + Cp * (4 * Cw * H) := by positivity
      have hZpow : 0 ≤ Z ^ (-4 : ℝ) := Real.rpow_nonneg (by linarith [hZ]) _
      have hell : 0 ≤ ell := by
        dsimp [ell]
        linarith [dp_log_ge_one_sum T S hT hS]
      exact mul_nonneg (mul_nonneg hcoef hZpow) (Real.rpow_nonneg hell _)
    exact hgrid.trans (le_add_of_nonneg_right herror)
  · have hdt : 0 < |t - τ| := abs_pos.mpr (sub_ne_zero.mpr hzero)
    have htime : ∀ y, ‖u (t, y) - u (τ, y)‖ ≤
        4 * H * |t - τ| ^ α * Real.log (T + R + jp y) ^ (2 : ℝ) := by
      intro y
      exact dp_increment_point_bound α T R H hT hR hα hH u hTimes t τ y ht hτ hdt hdt1
    have hBinc : 0 ≤ 4 * H * |t - τ| ^ α := by positivity
    have hweightRaw := hWeighted (T + R) (by linarith [hR])
      (4 * H * |t - τ| ^ α) hBinc (fun y ↦ u (t, y) - u (τ, y)) htime
    have hlogMono : Real.log (T + R) ≤ ell := by
      dsimp [ell, S]
      apply Real.log_le_log (by linarith [hT, hR])
      have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hRk := le_mul_of_one_le_left (by linarith only [hR] : (0 : ℝ) ≤ R) hk
      linarith only [hRk]
    have hlogSq : Real.log (T + R) ^ (2 : ℝ) ≤ ell ^ (2 : ℝ) := by
      rw [Real.rpow_two, Real.rpow_two]
      have hlog0 : 0 ≤ Real.log (T + R) := by
        linarith [dp_log_ge_one_sum T R hT hR]
      have hell0 : 0 ≤ ell := by linarith
      have hprod := mul_nonneg (sub_nonneg.mpr hlogMono) (add_nonneg hlog0 hell0)
      linarith only [hprod]
    have hweight : weightedL1 2 (fun y ↦ u (t, y) - u (τ, y)) ≤
        ENNReal.ofReal ((4 * Cw * H) * |t - τ| ^ α * ell ^ (2 : ℝ)) := by
      apply hweightRaw.trans
      apply ENNReal.ofReal_le_ofReal
      calc
        Cw * (4 * H * |t - τ| ^ α) * Real.log (T + R) ^ (2 : ℝ) ≤
            Cw * (4 * H * |t - τ| ^ α) * ell ^ (2 : ℝ) :=
          mul_le_mul_of_nonneg_left hlogSq (by positivity)
        _ = (4 * Cw * H) * |t - τ| ^ α * ell ^ (2 : ℝ) := by ring
    have hhead : ∀ y ∈ Set.Icc (-2 * S) (2 * S),
        ‖u (t, y) - u (τ, y)‖ ≤ H * |t - τ| ^ α * ell ^ (2 : ℝ) := by
      intro y hy
      have hell : 1 ≤ ell := by
        dsimp [ell]
        exact dp_log_ge_one_sum T S hT hS
      have hellpow : 0 ≤ ell ^ (2 : ℝ) := Real.rpow_nonneg (by linarith) _
      have hlocal := dp_mixed_increment_bound α T S (H * ell ^ (2 : ℝ)) hα
        (mul_nonneg hH hellpow)
        u (by simpa [S, ell] using hTimes k) t τ y ht hτ hdt hdt1 hy
      calc
        _ ≤ H * ell ^ (2 : ℝ) * |t - τ| ^ α := hlocal
        _ = H * |t - τ| ^ α * ell ^ (2 : ℝ) := by ring
    have hfreqInc := dp_highFreq_increment_bound T S N α H (4 * Cw * H) 2 Cp j
      (by rfl) hT hS hN hα (by norm_num) hH (by positivity) hCp hLow
      u t τ x ht hτ hdt hdt1 hx hhead hweight
    have hfreqEq : highFreq (j + 1) (fun y ↦ u (t, y)) x =
        highFreq (j + 1) (fun y ↦ u (τ, y)) x +
          highFreq (j + 1) (fun y ↦ u (t, y) - u (τ, y)) x := by
      have hsubLP := dp_lowPass_sub_periodic N P (by positivity) hP u hper T t τ ht hτ x
      simp only [highFreq, lowFreq_succ]
      rw [hsubLP]
      ring
    have hinterp : (H + Cp * H + Cp * (4 * Cw * H)) * |t - τ| ^ α *
        ell ^ (2 : ℝ) ≤
          (H + Cp * H + Cp * (4 * Cw * H)) * Z ^ (-4 : ℝ) * ell ^ (2 : ℝ) := by
      have hpow : |t - τ| ^ α ≤ Z ^ (-4 : ℝ) := by
        have hdtpow : |t - τ| ^ α ≤ X ^ (-α) := by
          calc
            |t - τ| ^ α ≤ (X⁻¹) ^ α := Real.rpow_le_rpow (abs_nonneg _) hdtle hα.le
            _ = X ^ (-α) := by
              rw [Real.rpow_neg_eq_inv_rpow, Real.inv_rpow (by positivity)]
        have hXeq : X = Z ^ (m : ℝ) := by
          dsimp [X]
          exact (Real.rpow_natCast Z m).symm
        have hXpow : X ^ (-α) = Z ^ (-(m : ℝ) * α) := by
          rw [hXeq, ← Real.rpow_mul (by positivity)]
          congr 1
          ring
        calc
          |t - τ| ^ α ≤ X ^ (-α) := hdtpow
          _ = Z ^ (-(m : ℝ) * α) := hXpow
          _ ≤ Z ^ (-4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hZ]) (by linarith [hmalpha])
      have hcoef : 0 ≤ H + Cp * H + Cp * (4 * Cw * H) := by positivity
      have hell0 : 0 ≤ ell := by
        dsimp [ell]
        linarith [dp_log_ge_one_sum T S hT hS]
      calc
        _ = (H + Cp * H + Cp * (4 * Cw * H)) * |t - τ| ^ α * ell ^ (2 : ℝ) := by ring
        _ ≤ (H + Cp * H + Cp * (4 * Cw * H)) * Z ^ (-4 : ℝ) * ell ^ (2 : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow hcoef) (Real.rpow_nonneg hell0 _)
    have hfreqAll : ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
        Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ) +
          (H + Cp * H + Cp * (4 * Cw * H)) * Z ^ (-4 : ℝ) * ell ^ (2 : ℝ) := by
      calc
        ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
            ‖highFreq (j + 1) (fun y ↦ u (τ, y)) x‖ +
              ‖highFreq (j + 1) (fun y ↦ u (t, y) - u (τ, y)) x‖ := by
                rw [hfreqEq]
                exact norm_add_le _ _
        _ ≤ Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ) +
              (H + Cp * H + Cp * (4 * Cw * H)) * |t - τ| ^ α * ell ^ (2 : ℝ) :=
          add_le_add hGridPoint hfreqInc
        _ ≤ Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.log Z ^ (1 / 2 : ℝ) +
              (H + Cp * H + Cp * (4 * Cw * H)) * Z ^ (-4 : ℝ) * ell ^ (2 : ℝ) :=
          add_le_add le_rfl hinterp
    simpa [S, N, Z, ell] using hfreqAll

private lemma dp_weightedSup_log_le_of_pointwise (γ S B : ℝ)
    (hS : 10 ≤ S) (f : ℝ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ γ) :
    weightedSup (fun x ↦ Real.log (S + jp x) ^ (-γ)) f ≤ ENNReal.ofReal B := by
  rw [weightedSup]
  refine iSup_le fun x ↦ ?_
  let L := Real.log (S + jp x)
  have hL : 1 ≤ L := by dsimp [L]; exact dp_log_ge_one S x hS
  have hLpos : 0 < L := by linarith
  have hweight : 0 ≤ L ^ (-γ) := Real.rpow_nonneg (by linarith) _
  have hcancel : L ^ (-γ) * L ^ γ = 1 := by
    rw [← Real.rpow_add hLpos]
    simp
  have hprod : L ^ (-γ) * ‖f x‖ ≤ B := by
    calc
      L ^ (-γ) * ‖f x‖ ≤ L ^ (-γ) * (B * L ^ γ) :=
        mul_le_mul_of_nonneg_left (hf x) hweight
      _ = B * (L ^ (-γ) * L ^ γ) := by ring
      _ = B := by rw [hcancel]; ring
  have hENN : ENNReal.ofReal (L ^ (-γ)) * ‖f x‖ₑ =
      ENNReal.ofReal (L ^ (-γ) * ‖f x‖) := by
    calc
      ENNReal.ofReal (L ^ (-γ)) * ‖f x‖ₑ =
          ENNReal.ofReal (L ^ (-γ)) * ENNReal.ofReal ‖f x‖ := by
            rw [← ofReal_norm]
      _ = ENNReal.ofReal (L ^ (-γ) * ‖f x‖) := by
        rw [← ENNReal.ofReal_mul hweight]
  rw [hENN]
  exact ENNReal.ofReal_le_ofReal hprod

private lemma dp_norm_le_weightedSup_div (w : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ)
    (hw : 0 < w x) (hM : weightedSup w f < ⊤) :
    ‖f x‖ ≤ (weightedSup w f).toReal / w x := by
  have hterm : ENNReal.ofReal (w x) * ‖f x‖ₑ ≤ weightedSup w f :=
    le_iSup_of_le x le_rfl
  have htermTop : ENNReal.ofReal (w x) * ‖f x‖ₑ < ⊤ :=
    ENNReal.mul_lt_top (by simp) (by simp)
  have hreal :=
    (ENNReal.toReal_le_toReal (ne_of_lt htermTop) (ne_of_lt hM)).2 hterm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hw.le, toReal_enorm] at hreal
  apply (le_div_iff₀ hw).2
  nlinarith

private lemma dp_norm_le_weightedSup_log (γ S B : ℝ)
    (hS : 10 ≤ S) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hF : weightedSup (fun x ↦ Real.log (S + jp x) ^ (-γ)) f ≤ ENNReal.ofReal B)
    (x : ℝ) :
    ‖f x‖ ≤ B * Real.log (S + jp x) ^ γ := by
  let L := Real.log (S + jp x)
  have hL : 1 ≤ L := by dsimp [L]; exact dp_log_ge_one S x hS
  have hLpos : 0 < L := by linarith
  have hwpos : 0 < L ^ (-γ) := Real.rpow_pos_of_pos hLpos _
  have hFtop : weightedSup (fun x ↦ Real.log (S + jp x) ^ (-γ)) f < ⊤ :=
    lt_of_le_of_lt hF ENNReal.ofReal_lt_top
  have hdiv := dp_norm_le_weightedSup_div
    (fun y ↦ Real.log (S + jp y) ^ (-γ)) f x hwpos hFtop
  have hcancel : L ^ γ * L ^ (-γ) = 1 := by
    rw [← Real.rpow_add hLpos]
    simp
  have hreal : L ^ (-γ) * ‖f x‖ ≤ B := by
    have hterm : ENNReal.ofReal (L ^ (-γ)) * ‖f x‖ₑ ≤ ENNReal.ofReal B := by
      exact (le_iSup_of_le x le_rfl).trans hF
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.rpow_nonneg (by linarith) _)] at hterm
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hterm
  have hLnonneg : 0 ≤ L := by linarith
  calc
    ‖f x‖ = 1 * ‖f x‖ := by ring
    _ = (L ^ γ * L ^ (-γ)) * ‖f x‖ := by rw [hcancel]
    _ = L ^ γ * (L ^ (-γ) * ‖f x‖) := by ring
    _ ≤ L ^ γ * B := mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg hLnonneg _)
    _ = B * L ^ γ := by ring

private lemma dp_periodic_bound (f : C(ℝ, ℂ)) (P : ℝ) (hP : 0 < P)
    (hper : Function.Periodic (⇑f) P) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ B := by
  have hbounded : Bornology.IsBounded (Set.range (⇑f)) :=
    Function.Periodic.isBounded_of_continuous hper hP.ne' f.continuous
  obtain ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hbounded
  have hB0 : ‖f 0‖ ≤ B := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hB ⟨0, rfl⟩
  refine ⟨B, le_trans (norm_nonneg (f 0)) hB0, ?_⟩
  intro x
  have hx : f x ∈ Set.range (⇑f) := ⟨x, rfl⟩
  simpa [Metric.mem_closedBall, dist_eq_norm] using hB hx

private lemma dp_periodic_lowPass (N P : ℝ) (f : ℝ → ℂ)
    (hper : Function.Periodic f P) : Function.Periodic (lowPass N f) P := by
  intro x
  calc
    lowPass N f (x + P) = lowPass N (fun y ↦ f (y + P)) x :=
      (lowPass_comp_add N P f x).symm
    _ = lowPass N f x := by congr 1; funext y; exact hper y

private lemma dp_continuous_lowPass_periodic (N : ℝ) (hN : 0 < N)
    (f : C(ℝ, ℂ)) (hweighted : weightedL1 2 f < ⊤) :
    Continuous (lowPass N f) := by
  have hfm := f.continuous.aestronglyMeasurable (μ := volume)
  have h := continuous_lowPassD 0 N hN 2 f hfm hweighted
  have heq : lowPassD 0 N f = lowPass N f := funext (lowPassD_zero N f)
  rw [heq] at h
  exact h

private lemma dp_weightedL1_finite_of_periodic (T R Cw : ℝ)
    (hT : 1 ≤ T) (hR : 10 ≤ R)
    (hWeighted : ∀ S : ℝ, 10 ≤ S → ∀ B : ℝ, 0 ≤ B → ∀ f : ℝ → ℂ,
      (∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ (2 : ℝ)) →
        weightedL1 2 f ≤ ENNReal.ofReal (Cw * B * Real.log S ^ (2 : ℝ)))
    (f : C(ℝ, ℂ)) (P : ℝ) (hP : 0 < P) (hper : Function.Periodic (⇑f) P) :
    weightedL1 2 f < ⊤ := by
  obtain ⟨B, hB, hbound⟩ := dp_periodic_bound f P hP hper
  have hS : 10 ≤ T + R := by linarith
  have hpoint : ∀ x, ‖f x‖ ≤ B * Real.log (T + R + jp x) ^ (2 : ℝ) := by
    intro x
    have hlog : 1 ≤ Real.log (T + R + jp x) := by
      have h := dp_log_ge_one (T + R) x (by linarith)
      simpa [add_assoc] using h
    have hpow : 1 ≤ Real.log (T + R + jp x) ^ (2 : ℝ) := by
      exact Real.one_le_rpow (by linarith) (by norm_num)
    calc
      ‖f x‖ ≤ B := hbound x
      _ ≤ B * Real.log (T + R + jp x) ^ (2 : ℝ) := by
        nlinarith [mul_nonneg hB (sub_nonneg.mpr hpow)]
  have hfin := hWeighted (T + R) hS B hB f hpoint
  exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top

private lemma dp_dyadic_log_controls (T R x : ℝ) (k j : ℕ)
    (hT : 1 ≤ T) (hR : 10 ≤ R)
    (hRSk : R ≤ (2 : ℝ) ^ k * R)
    (hSupper : (2 : ℝ) ^ k * R ≤ 2 * (R + jp x)) :
    10 ≤ (2 : ℝ) ^ k * R ∧
    1 ≤ (2 : ℝ) ^ j ∧
    3 ≤ T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j ∧
    (2 : ℝ) ^ j ≤ T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j ∧
    1 ≤ Real.log (T + R + jp x) ∧
    1 ≤ Real.log (T + (2 : ℝ) ^ k * R) ∧
    Real.log (T + (2 : ℝ) ^ k * R) ≤ T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j ∧
    Real.log (T + (2 : ℝ) ^ k * R) ≤ 2 * Real.log (T + R + jp x) ∧
    Real.sqrt (Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j)) ≤
      2 * ((j : ℝ) + 1) * Real.sqrt (Real.log (T + R + jp x)) ∧
    Real.sqrt (Real.log (T + (2 : ℝ) ^ k * R)) ≤
      2 * Real.sqrt (Real.log (T + R + jp x)) := by
  let S := (2 : ℝ) ^ k * R
  let N := (2 : ℝ) ^ j
  let Z := T * S * N
  let ell := Real.log (T + S)
  let L := Real.log (T + R + jp x)
  have hS : 10 ≤ S := by
    dsimp [S]
    have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    nlinarith [hR]
  have hN : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
  have hZ : 3 ≤ Z := by
    dsimp [Z, S, N]
    have hk : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hj : 1 ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hTS : 10 ≤ T * ((2 : ℝ) ^ k * R) := by nlinarith [hT, hR, hk]
    calc
      3 ≤ T * ((2 : ℝ) ^ k * R) := by linarith
      _ ≤ T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j :=
        le_mul_of_one_le_right (by positivity) hj
  have hNleZ : N ≤ Z := by
    dsimp [Z]
    have hTS : 1 ≤ T * S := by nlinarith [hT, hS]
    exact le_mul_of_one_le_left (by positivity) hTS
  have hlogCompare := dp_log_annular_compare T R x S hT hR hRSk hSupper
  have hL : 1 ≤ L := by
    dsimp [L]
    exact dp_log_ge_one (T + R) x (by linarith [hR])
  have hell : 1 ≤ ell := by
    dsimp [ell]
    exact dp_log_ge_one_sum T S hT hS
  have hellLe : ell ≤ Z := by
    have hlog := Real.log_le_sub_one_of_pos (by linarith [hT, hS] : 0 < T + S)
    have hTS : T + S - 1 ≤ T * S := by
      have hprod := mul_nonneg (by linarith [hT] : 0 ≤ T - 1)
        (by linarith [hS] : 0 ≤ S - 1)
      linarith only [hprod]
    dsimp [ell, Z]
    have hN : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
    exact hlog.trans (hTS.trans (le_mul_of_one_le_right
      (mul_nonneg (by linarith only [hT]) (by linarith only [hS])) hN))
  have hlogAnn : ell ≤ 2 * L := by linarith [hlogCompare]
  have hUpos : 0 < T + S := by linarith [hT, hS]
  have hZpos : 0 < Z := by linarith [hZ]
  have hTSsq : T * S ≤ (T + S) ^ 2 := by nlinarith [sq_nonneg (T - S)]
  have hZle : Z ≤ (T + S) ^ 2 * N := by
    dsimp [Z]
    exact mul_le_mul_of_nonneg_right hTSsq (by dsimp [N]; positivity)
  have hlogZ : Real.log Z ≤ ((j : ℝ) + 2) * ell := by
    have hlogMon := Real.log_le_log hZpos hZle
    have hlogMul := Real.log_mul (ne_of_gt (sq_pos_of_pos hUpos))
      (ne_of_gt (by positivity : 0 < N))
    have hlogPow : Real.log ((T + S) ^ 2) = 2 * ell := by
      rw [Real.log_pow]
      dsimp [ell]
    have hlogN : Real.log N = (j : ℝ) * Real.log 2 := by
      dsimp [N]
      rw [Real.log_pow]
    have hlog2 : Real.log 2 ≤ 1 := by
      calc
        Real.log 2 ≤ Real.log (Real.exp 1) :=
          Real.log_le_log (by norm_num) Real.exp_one_gt_two.le
        _ = 1 := Real.log_exp 1
    rw [hlogMul, hlogPow, hlogN] at hlogMon
    have hlog2ell : Real.log 2 ≤ ell := hlog2.trans hell
    have hjlog : (j : ℝ) * Real.log 2 ≤ (j : ℝ) * ell :=
      mul_le_mul_of_nonneg_left hlog2ell (Nat.cast_nonneg j)
    linarith only [hlogMon, hjlog]
  have hlogZBound : Real.log Z ≤ 2 * ((j : ℝ) + 2) * L := by
    have hj2 : 0 ≤ (j : ℝ) + 2 := by positivity
    exact hlogZ.trans (by linarith only [mul_le_mul_of_nonneg_left hlogAnn hj2])
  have hsqrtZ : Real.sqrt (Real.log Z) ≤
      2 * ((j : ℝ) + 1) * Real.sqrt L := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · have hj : 2 * ((j : ℝ) + 2) ≤ 4 * ((j : ℝ) + 1) ^ 2 := by
        have hj0 : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith only [sq_nonneg (j : ℝ), hj0]
      have hjL := mul_le_mul_of_nonneg_right hj (show 0 ≤ L by linarith)
      calc
        Real.log Z ≤ 2 * ((j : ℝ) + 2) * L := hlogZBound
        _ ≤ 4 * ((j : ℝ) + 1) ^ 2 * L := hjL
        _ = (2 * ((j : ℝ) + 1) * Real.sqrt L) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show 0 ≤ L by linarith)]
          ring
  have hsqrtEll : Real.sqrt ell ≤ 2 * Real.sqrt L := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · calc
        ell ≤ 2 * L := hlogAnn
        _ ≤ 4 * L := by
          exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4)
            (by linarith [hL])
        _ = (2 * Real.sqrt L) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show 0 ≤ L by linarith)]
          ring
  dsimp [S, N, Z, ell, L] at *
  exact ⟨hS, hN, hZ, hNleZ, hL, hell, hellLe, hlogAnn, hsqrtZ, hsqrtEll⟩

private lemma dp_dyadic_head_bound (δ Cf B N Z L : ℝ) (j : ℕ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hN : 1 ≤ N)
    (hNpow : N = (2 : ℝ) ^ j) (hCf : 0 ≤ Cf) (hB : 0 ≤ B)
    (hsqrtZ : Real.sqrt (Real.log Z) ≤
      2 * ((j : ℝ) + 1) * Real.sqrt L) :
    N ^ ((1 / 2 : ℝ) - δ) *
      (Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.sqrt (Real.log Z)) ≤
        2 * Cf * (B + 2) * (1 + 2 / δ) * Real.sqrt L := by
  have hNpos : 0 < N := by linarith
  let a := (1 / 2 : ℝ) - δ
  have hNaEq : N ^ a * N ^ (-(1 / 2 : ℝ)) = N ^ (-δ) := by
    rw [← Real.rpow_add hNpos]
    congr 1
    dsimp [a]
    ring
  have hNpow' : N ^ (-δ) = ((2 : ℝ) ^ (-δ)) ^ j := by
    rw [hNpow]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) (-δ) j]
    congr 1
    ring
  have hgrowth := dp_linear_growth δ hδ hδ1 j
  have hscaleGrowth : N ^ (-δ) * ((j : ℝ) + 1) ≤ 1 + 2 / δ := by
    rw [hNpow']
    have hpowCast : (2 : ℝ) ^ (δ * (j : ℝ)) = ((2 : ℝ) ^ δ) ^ j :=
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2) δ j
    have hbase : (2 : ℝ) ^ (-δ) * (2 : ℝ) ^ δ = 1 := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
      simp
    have hcancelNat : ((2 : ℝ) ^ (-δ)) ^ j * ((2 : ℝ) ^ δ) ^ j = 1 := by
      rw [← mul_pow, hbase, one_pow]
    calc
      _ ≤ ((2 : ℝ) ^ (-δ)) ^ j * ((1 + 2 / δ) *
          (2 : ℝ) ^ (δ * (j : ℝ))) :=
        mul_le_mul_of_nonneg_left hgrowth (by positivity)
      _ = ((2 : ℝ) ^ (-δ)) ^ j * ((1 + 2 / δ) * ((2 : ℝ) ^ δ) ^ j) := by
        rw [hpowCast]
      _ = (1 + 2 / δ) *
          (((2 : ℝ) ^ (-δ)) ^ j * ((2 : ℝ) ^ δ) ^ j) := by ring
      _ = 1 + 2 / δ := by
        rw [hcancelNat]
        ring
  have hinner : N ^ (-δ) * Real.sqrt (Real.log Z) ≤
      2 * (1 + 2 / δ) * Real.sqrt L := by
    calc
      _ ≤ N ^ (-δ) * (2 * ((j : ℝ) + 1) * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left hsqrtZ (by positivity)
      _ = 2 * (N ^ (-δ) * ((j : ℝ) + 1)) * Real.sqrt L := by ring
      _ ≤ 2 * (1 + 2 / δ) * Real.sqrt L :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscaleGrowth (by norm_num))
          (Real.sqrt_nonneg _)
  calc
    _ = Cf * (B + 2) * (N ^ a * N ^ (-(1 / 2 : ℝ))) *
        Real.sqrt (Real.log Z) := by ring
    _ = Cf * (B + 2) * (N ^ (-δ) * Real.sqrt (Real.log Z)) := by
      rw [hNaEq]
      ring
    _ ≤ Cf * (B + 2) * (2 * (1 + 2 / δ) * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 2 * Cf * (B + 2) * (1 + 2 / δ) * Real.sqrt L := by ring

private lemma dp_dyadic_remainder_bound (δ E N Z ell L : ℝ)
    (hδ : 0 < δ) (hN : 1 ≤ N) (hZ : 3 ≤ Z) (hNleZ : N ≤ Z)
    (hell : 1 ≤ ell) (hellLe : ell ≤ Z) (hlogAnn : ell ≤ 2 * L)
    (hL : 1 ≤ L) (hE : 0 ≤ E) :
    N ^ ((1 / 2 : ℝ) - δ) * (E * Z ^ (-4 : ℝ) * ell ^ 2) ≤
      2 * E * Real.sqrt L := by
  have hNpos : 0 < N := by linarith
  have hZpos : 0 < Z := by linarith
  have hscalar : Z ^ (-4 : ℝ) * ell ^ 2 ≤
      N ^ (-(1 / 2 : ℝ)) * Real.sqrt ell :=
    dp_interpolation_scalar Z N ell hZ hN hNleZ hell hellLe
  let a := (1 / 2 : ℝ) - δ
  have hNaLe : N ^ a ≤ N ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by dsimp [a]; linarith)
  have hcancel : N ^ (1 / 2 : ℝ) * N ^ (-(1 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hNpos]
    simp
  have hsqrtEll : Real.sqrt ell ≤ 2 * Real.sqrt L := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · calc
        ell ≤ 2 * L := hlogAnn
        _ ≤ 4 * L := by
          exact mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 4)
            (by linarith [hL])
        _ = (2 * Real.sqrt L) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show 0 ≤ L by linarith)]
          ring
  have hbase : N ^ a * (E * Z ^ (-4 : ℝ) * ell ^ 2) ≤
      N ^ a * (E * (N ^ (-(1 / 2 : ℝ)) * Real.sqrt ell)) := by
    calc
      _ = N ^ a * (E * (Z ^ (-4 : ℝ) * ell ^ 2)) := by ring
      _ ≤ N ^ a * (E * (N ^ (-(1 / 2 : ℝ)) * Real.sqrt ell)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hscalar hE)
          (Real.rpow_nonneg (by linarith [hN]) _)
  have hroot : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
  calc
    N ^ a * (E * Z ^ (-4 : ℝ) * ell ^ 2) ≤
        N ^ a * (E * (N ^ (-(1 / 2 : ℝ)) * Real.sqrt ell)) := hbase
    _ ≤ N ^ (1 / 2 : ℝ) *
        (E * (N ^ (-(1 / 2 : ℝ)) * Real.sqrt ell)) := by
      apply mul_le_mul_of_nonneg_right hNaLe
      positivity
    _ = E * Real.sqrt ell := by
      calc
        _ = E * (N ^ (1 / 2 : ℝ) * N ^ (-(1 / 2 : ℝ))) * Real.sqrt ell := by
          ac_rfl
        _ = E * Real.sqrt ell := by rw [hcancel]; ring
    _ ≤ 2 * E * Real.sqrt L := by
      calc
        E * Real.sqrt ell ≤ E * (2 * Real.sqrt L) :=
          mul_le_mul_of_nonneg_left hsqrtEll hE
        _ = 2 * E * Real.sqrt L := by ring

private lemma dp_dyadic_frequency_point_bound (δ T R α H Cw Cp Cf B : ℝ) (m : ℕ)
    (hT : 1 ≤ T) (hR : 10 ≤ R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hα : 0 < α)
    (hmalpha : 4 ≤ (m : ℝ) * α) (hm : 1 ≤ m) (hH : 0 ≤ H)
    (hCw : 0 < Cw) (hCp : 0 < Cp) (hCf : 1 ≤ Cf) (hB : 0 ≤ B)
    (hLow : ∀ R' : ℝ, 10 ≤ R' → ∀ N' : ℝ, 1 ≤ N' → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      holderNorm 0 (Set.Icc (-R') R') (lowPass N' f) ≤
        ENNReal.ofReal (Cp * N' ^ (0 : ℝ)) *
          holderNorm 0 (Set.Icc (-2 * R') (2 * R')) f +
        ENNReal.ofReal (Cp * (R' * N') ^ (-2 : ℝ)) * weightedL1 2 f)
    (hWeighted : ∀ S' : ℝ, 10 ≤ S' → ∀ B' : ℝ, 0 ≤ B' → ∀ f : ℝ → ℂ,
      (∀ x, ‖f x‖ ≤ B' * Real.log (S' + jp x) ^ (2 : ℝ)) →
      weightedL1 2 f ≤ ENNReal.ofReal (Cw * B' * Real.log S' ^ (2 : ℝ)))
    (u : C(ℝ × ℝ, ℂ)) (P : ℝ) (hP : 0 < P)
    (hper : ∀ t x, u (t, x + P) = u (t, x))
    (hTimes : ∀ k : ℕ,
      mixedHolderNorm α 0 (Set.Icc (-T) T)
        (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) u ≤
          ENNReal.ofReal (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)))
    (hGrid : ∀ k j : ℕ,
      ∀ i : Fin (dpCount T
        ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) + 1),
        holderNorm 0 (Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R))
          (highFreq (j + 1) (fun x ↦ u
            (dpGridTime T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) i.val, x))) ≤
          ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
            Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)))
    (t : ℝ) (ht : t ∈ Set.Icc (-T) T) (j : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ j) ^ ((1 / 2 : ℝ) - δ) *
        ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
      (4 * Cf * (B + 2) * (1 + 2 / δ) +
        4 * (H + Cp * H + Cp * (4 * Cw * H))) *
        Real.sqrt (Real.log (T + R + jp x)) := by
  obtain ⟨k, hRSk, hjpSk, hSkup⟩ := dp_dyadic_scale R x hR
  let S := (2 : ℝ) ^ k * R
  let N := (2 : ℝ) ^ j
  let Z := T * S * N
  let ell := Real.log (T + S)
  have hSupper : S ≤ 2 * (R + jp x) := by simpa [S] using hSkup
  let L := Real.log (T + R + jp x)
  obtain ⟨hS, hN, hZ, hNleZ, hL, hell, hellLe, hlogAnn, hsqrtZ, hsqrtEll⟩ :=
    dp_dyadic_log_controls T R x k j hT hR (by simpa [S] using hRSk) hSupper
  have hZpos : 0 < Z := by linarith [hZ]
  let a := (1 / 2 : ℝ) - δ
  let E := H + Cp * H + Cp * (4 * Cw * H)
  have hhead := dp_dyadic_head_bound δ Cf B N Z L j hδ hδ1 hN rfl
    (by linarith) hB hsqrtZ
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hrem := dp_dyadic_remainder_bound δ E N Z ell L hδ hN hZ hNleZ
    hell hellLe hlogAnn hL hE
  have hx : x ∈ Set.Icc (-S) S := by
    have habs : |x| ≤ S := by
      exact (dp_jp_ge_abs x).trans (by simpa [S] using hjpSk)
    exact abs_le.mp habs
  have hinterp := dp_highFreq_time_interpolation T R α H Cw Cp Cf B m
    hT hR hm hmalpha hB hα hH hCw hCp (by positivity) hLow hWeighted u P hP hper
    hTimes hGrid t ht k j x hx
  have hinterp' : ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
      Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.sqrt (Real.log Z) +
        E * Z ^ (-4 : ℝ) * ell ^ 2 := by
    simpa [Real.sqrt_eq_rpow, N, Z, S, ell, E] using hinterp
  have hfreq : N ^ a * ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
      N ^ a * (Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.sqrt (Real.log Z) +
        E * Z ^ (-4 : ℝ) * ell ^ 2) :=
    mul_le_mul_of_nonneg_left hinterp' (Real.rpow_nonneg (by linarith [hN]) _)
  have hsum := add_le_add hhead hrem
  calc
    N ^ a * ‖highFreq (j + 1) (fun y ↦ u (t, y)) x‖ ≤
        N ^ a * (Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.sqrt (Real.log Z) +
          E * Z ^ (-4 : ℝ) * ell ^ 2) := hfreq
    _ = N ^ a * (Cf * N ^ (-(1 / 2 : ℝ)) * (B + 2) * Real.sqrt (Real.log Z)) +
        N ^ a * (E * Z ^ (-4 : ℝ) * ell ^ 2) := by ring
    _ ≤ (2 * Cf * (B + 2) * (1 + 2 / δ) + 2 * E) * Real.sqrt L := by
      dsimp [E] at hsum ⊢
      linarith only [hsum]
    _ ≤ (4 * Cf * (B + 2) * (1 + 2 / δ) + 4 * E) * Real.sqrt L := by
      have hroot : 0 ≤ Real.sqrt L := Real.sqrt_nonneg _
      have hcf : 0 ≤ Cf * (B + 2) * (1 + 2 / δ) := by positivity
      exact mul_le_mul_of_nonneg_right (by linarith only [hcf, hE]) hroot

private lemma dp_small_real_scale_frequency_bound (p δ T R A Csup : ℝ)
    (hp3 : 3 ≤ p) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hT : 1 ≤ T) (hR : 10 ≤ R) (hA : 0 ≤ A) (hCsup : 0 < Csup)
    (hSup : ∀ S : ℝ, 10 ≤ S → ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      weightedSup (fun x ↦ Real.log (S + jp x) ^ (-(1 / 2 : ℝ))) (lowPass N f) ≤
        ENNReal.ofReal Csup *
          weightedSup (fun x ↦ Real.log (S + jp x) ^ (-(1 / 2 : ℝ))) f)
    (f : C(ℝ, ℂ))
    (hpoint : ∀ x, ‖f x‖ ≤ A * Real.log (T + R + jp x) ^ (2 / (p + 3)))
    (N : ℝ) (hN : 1 ≤ N) (hN4 : N ≤ 4) (x : ℝ) :
    N ^ ((1 / 2 : ℝ) - δ) * ‖f x - lowPass N f x‖ ≤
      4 * (1 + Csup) * A * Real.sqrt (Real.log (T + R + jp x)) := by
  let S := T + R
  let L := Real.log (T + R + jp x)
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hq : 2 / (p + 3) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < p + 3)).2
    nlinarith
  have hpoint' : ∀ y, ‖f y‖ ≤ A * Real.log (S + jp y) ^ (1 / 2 : ℝ) := by
    intro y
    have hlog : 1 ≤ Real.log (S + jp y) := by
      dsimp [S]
      exact dp_log_ge_one (T + R) y (by linarith)
    have hpow := Real.rpow_le_rpow_of_exponent_le hlog hq
    calc
      ‖f y‖ ≤ A * Real.log (S + jp y) ^ (2 / (p + 3)) := by
        simpa [S] using hpoint y
      _ ≤ A * Real.log (S + jp y) ^ (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow hA
      _ = A * Real.log (S + jp y) ^ (1 / 2 : ℝ) := by ring
  have hsource := dp_weightedSup_log_le_of_pointwise (1 / 2 : ℝ) S A hS f hpoint'
  have hsource' : weightedSup (fun y ↦ Real.log (S + jp y) ^ (-(1 / 2 : ℝ))) f ≤
      ENNReal.ofReal A := hsource
  have hlp : weightedSup (fun y ↦ Real.log (S + jp y) ^ (-(1 / 2 : ℝ)))
      (lowPass N f) ≤ ENNReal.ofReal (Csup * A) := by
    calc
      _ ≤ ENNReal.ofReal Csup *
          weightedSup (fun y ↦ Real.log (S + jp y) ^ (-(1 / 2 : ℝ))) f :=
        hSup S hS N hN f f.continuous.aestronglyMeasurable
      _ ≤ ENNReal.ofReal Csup * ENNReal.ofReal A :=
        mul_le_mul_of_nonneg_left hsource' (by positivity)
      _ = ENNReal.ofReal (Csup * A) := by rw [ENNReal.ofReal_mul hCsup.le]
  have hlpPoint := dp_norm_le_weightedSup_log (1 / 2 : ℝ) S (Csup * A) hS
    (mul_nonneg hCsup.le hA) (lowPass N f) hlp x
  have hlog : Real.log (S + jp x) = L := by rfl
  have hLp : ‖lowPass N f x‖ ≤ Csup * A * Real.sqrt L := by
    calc
      ‖lowPass N f x‖ ≤ Csup * A * Real.log (S + jp x) ^ (1 / 2 : ℝ) := hlpPoint
      _ = Csup * A * Real.sqrt L := by rw [hlog, ← Real.sqrt_eq_rpow]
  have hfx : ‖f x‖ ≤ A * Real.sqrt L := by
    calc
      ‖f x‖ ≤ A * Real.log (S + jp x) ^ (1 / 2 : ℝ) := hpoint' x
      _ = A * Real.sqrt L := by rw [hlog, ← Real.sqrt_eq_rpow]
  have ha : 0 ≤ (1 / 2 : ℝ) - δ := by linarith
  have ha1 : (1 / 2 : ℝ) - δ ≤ 1 := by linarith
  have hNpow : N ^ ((1 / 2 : ℝ) - δ) ≤ 4 := by
    calc
      N ^ ((1 / 2 : ℝ) - δ) ≤ N ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hN ha1
      _ = N := Real.rpow_one N
      _ ≤ 4 := hN4
  have hres : ‖f x - lowPass N f x‖ ≤ (1 + Csup) * A * Real.sqrt L := by
    calc
      ‖f x - lowPass N f x‖ ≤ ‖f x‖ + ‖lowPass N f x‖ := norm_sub_le _ _
      _ ≤ A * Real.sqrt L + Csup * A * Real.sqrt L := add_le_add hfx hLp
      _ = (1 + Csup) * A * Real.sqrt L := by ring
  calc
    N ^ ((1 / 2 : ℝ) - δ) * ‖f x - lowPass N f x‖ ≤
        4 * ((1 + Csup) * A * Real.sqrt L) :=
      mul_le_mul hNpow hres (norm_nonneg _) (by positivity)
    _ = 4 * (1 + Csup) * A * Real.sqrt L := by ring

private lemma dp_dyadic_frequency_choice (N : ℝ) (hN : 4 ≤ N) :
    ∃ j : ℕ, N / 8 < (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j ≤ N / 4 := by
  by_cases hN8 : N < 8
  · refine ⟨0, ?_, ?_⟩
    · simp
      linarith
    · simp
      linarith
  · have hz : 1 ≤ N / 8 := by linarith
    obtain ⟨j, hjlo, hjhi⟩ := exists_nat_pow_near hz (by norm_num : (1 : ℝ) < 2)
    have hpow : (2 : ℝ) ^ (j + 1) = (2 : ℝ) ^ j * 2 := by rw [pow_succ]
    refine ⟨j + 1, ?_, ?_⟩
    · rw [hpow]
      linarith
    · rw [hpow]
      nlinarith

private lemma dp_large_real_scale_frequency_bound
    (δ T R α H Cw Cp Cf B Csup : ℝ) (m : ℕ)
    (hT : 1 ≤ T) (hR : 10 ≤ R) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4)
    (hα : 0 < α) (hmalpha : 4 ≤ (m : ℝ) * α) (hm : 1 ≤ m)
    (hH : 0 ≤ H) (hCw : 0 < Cw) (hCp : 0 < Cp) (hCf : 1 ≤ Cf)
    (hB : 0 ≤ B) (hCsup : 0 < Csup)
    (hSup : ∀ S : ℝ, 10 ≤ S → ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      weightedSup (fun x ↦ Real.log (S + jp x) ^ (-(1 / 2 : ℝ))) (lowPass N f) ≤
        ENNReal.ofReal Csup *
          weightedSup (fun x ↦ Real.log (S + jp x) ^ (-(1 / 2 : ℝ))) f)
    (hLow : ∀ R' : ℝ, 10 ≤ R' → ∀ N' : ℝ, 1 ≤ N' → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      holderNorm 0 (Set.Icc (-R') R') (lowPass N' f) ≤
        ENNReal.ofReal (Cp * N' ^ (0 : ℝ)) *
          holderNorm 0 (Set.Icc (-2 * R') (2 * R')) f +
        ENNReal.ofReal (Cp * (R' * N') ^ (-2 : ℝ)) * weightedL1 2 f)
    (hWeighted : ∀ S : ℝ, 10 ≤ S → ∀ B' : ℝ, 0 ≤ B' → ∀ f : ℝ → ℂ,
      (∀ x, ‖f x‖ ≤ B' * Real.log (S + jp x) ^ (2 : ℝ)) →
        weightedL1 2 f ≤ ENNReal.ofReal (Cw * B' * Real.log S ^ (2 : ℝ)))
    (u : C(ℝ × ℝ, ℂ)) (P : ℝ) (hP : 0 < P)
    (hper : ∀ t x, u (t, x + P) = u (t, x))
    (hTimes : ∀ k : ℕ,
      mixedHolderNorm α 0 (Set.Icc (-T) T)
        (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) u ≤
          ENNReal.ofReal (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)))
    (hGrid : ∀ k j : ℕ,
      ∀ i : Fin (dpCount T
        ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) + 1),
        holderNorm 0 (Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R))
          (highFreq (j + 1) (fun x ↦ u
            (dpGridTime T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) i.val, x))) ≤
          ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
            Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)))
    (N : ℝ) (hN4 : 4 ≤ N)
    (t : ℝ) (ht : t ∈ Set.Icc (-T) T) (x : ℝ) :
    N ^ ((1 / 2 : ℝ) - δ) * ‖u (t, x) - lowPass N (fun y ↦ u (t, y)) x‖ ≤
      8 * (1 + Csup) *
        (4 * Cf * (B + 2) * (1 + 2 / δ) +
          4 * (H + Cp * H + Cp * (4 * Cw * H))) *
        Real.sqrt (Real.log (T + R + jp x)) := by
  obtain ⟨j, hjlo, hjhi⟩ := dp_dyadic_frequency_choice N hN4
  let M := (2 : ℝ) ^ j
  let a := (1 / 2 : ℝ) - δ
  let S := T + R
  let f : C(ℝ, ℂ) := u.curry t
  let fM : C(ℝ, ℂ) := ⟨lowPass M f, dp_continuous_lowPass_periodic M (by positivity)
    f (dp_weightedL1_finite_of_periodic T R Cw hT hR hWeighted f P hP (by
      intro y
      simpa [f] using hper t y))⟩
  let g : C(ℝ, ℂ) := f - fM
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMleN : M ≤ N / 4 := by simpa [M] using hjhi
  have hMlow : N / 8 < M := by simpa [M] using hjlo
  have hMN : 9 / 8 * M ≤ N := by
    have hmul : 9 / 8 * M ≤ 9 / 32 * N := by nlinarith [hMleN]
    nlinarith
  have hNpos : 0 < N := by linarith
  have hPfun : Function.Periodic (⇑f) P := by
    intro y
    simpa [f] using hper t y
  have hperM : Function.Periodic (⇑fM) P := by
    simpa [fM] using dp_periodic_lowPass M P (⇑f) hPfun
  have hfiniteF : weightedL1 2 f < ⊤ :=
    dp_weightedL1_finite_of_periodic T R Cw hT hR hWeighted f P hP hPfun
  obtain ⟨Bf, hBf, hBfbound⟩ := dp_periodic_bound f P hP hPfun
  obtain ⟨Bm, hBm, hBmbound⟩ := dp_periodic_bound fM P hP hperM
  have hperG : Function.Periodic (⇑g) P := by
    intro y
    change f (y + P) - fM (y + P) = f y - fM y
    rw [hPfun y, hperM y]
  have hboundG (y : ℝ) : ‖g y‖ ≤ Bf + Bm := by
    change ‖f y - fM y‖ ≤ Bf + Bm
    exact (norm_sub_le _ _).trans (add_le_add (hBfbound y) (hBmbound y))
  have hS : 10 ≤ S := by dsimp [S]; linarith [hT, hR]
  have hpointG : ∀ y, ‖g y‖ ≤ (Bf + Bm) * Real.log (S + jp y) ^ (2 : ℝ) := by
    intro y
    have hlog : 1 ≤ Real.log (S + jp y) := by
      dsimp [S]
      exact dp_log_ge_one (T + R) y (by linarith [hT, hR])
    have hpow : 1 ≤ Real.log (S + jp y) ^ (2 : ℝ) :=
      Real.one_le_rpow (by linarith [hlog]) (by norm_num)
    calc
      ‖g y‖ ≤ Bf + Bm := hboundG y
      _ = (Bf + Bm) * 1 := by ring
      _ ≤ (Bf + Bm) * Real.log (S + jp y) ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left hpow (add_nonneg hBf hBm)
  have hdyad := dp_dyadic_frequency_point_bound δ T R α H Cw Cp Cf B m hT hR
    hδ hδ1 hα hmalpha hm hH hCw hCp hCf hB hLow hWeighted u P hP hper hTimes hGrid
    t ht j x
  have hfreqEq : highFreq (j + 1) (fun y ↦ u (t, y)) x = g x := by
    rw [highFreq, lowFreq_succ]
    change u (t, x) - lowPass M (fun y ↦ u (t, y)) x =
      u (t, x) - lowPass M (fun y ↦ u (t, y)) x
    rfl
  have hL : 1 ≤ Real.log (S + jp x) := by
    dsimp [S]
    exact dp_log_ge_one (T + R) x (by linarith [hT, hR])
  have hMpowPos : 0 < M ^ a := Real.rpow_pos_of_pos hMpos a
  have hMpowCancel : M ^ (-a) * M ^ a = 1 := by
    rw [← Real.rpow_add hMpos]
    simp
  have hpointGlog : ∀ y, ‖g y‖ ≤
      (4 * Cf * (B + 2) * (1 + 2 / δ) +
        4 * (H + Cp * H + Cp * (4 * Cw * H))) * M ^ (-a) *
          Real.sqrt (Real.log (S + jp y)) := by
    intro y
    have hdyadY := dp_dyadic_frequency_point_bound δ T R α H Cw Cp Cf B m
      hT hR hδ hδ1 hα hmalpha hm hH hCw hCp hCf hB hLow hWeighted u P hP hper
      hTimes hGrid t ht j y
    have hfreqY : highFreq (j + 1) (fun z ↦ u (t, z)) y = g y := by
      rw [highFreq, lowFreq_succ]
      change u (t, y) - lowPass M (fun z ↦ u (t, z)) y =
        u (t, y) - lowPass M (fun z ↦ u (t, z)) y
      rfl
    have hweighted := hdyadY
    rw [hfreqY] at hweighted
    have hroot : 0 ≤ Real.sqrt (Real.log (S + jp y)) := Real.sqrt_nonneg _
    have htargetLog :
        Real.sqrt (Real.log (T + R + jp y)) = Real.sqrt (Real.log (S + jp y)) := by
      simp [S]
    have hweighted' : M ^ a * ‖g y‖ ≤
        (4 * Cf * (B + 2) * (1 + 2 / δ) +
          4 * (H + Cp * H + Cp * (4 * Cw * H))) *
            Real.sqrt (Real.log (S + jp y)) := by
      simpa [a, htargetLog] using hweighted
    calc
      ‖g y‖ = 1 * ‖g y‖ := by ring
      _ = (M ^ (-a) * M ^ a) * ‖g y‖ := by rw [hMpowCancel]
      _ = M ^ (-a) * (M ^ a * ‖g y‖) := by ring
      _ ≤ M ^ (-a) *
          ((4 * Cf * (B + 2) * (1 + 2 / δ) +
            4 * (H + Cp * H + Cp * (4 * Cw * H))) *
              Real.sqrt (Real.log (S + jp y))) :=
        mul_le_mul_of_nonneg_left hweighted' (Real.rpow_nonneg hMpos.le _)
      _ = _ := by ring
  let D := 4 * Cf * (B + 2) * (1 + 2 / δ) +
    4 * (H + Cp * H + Cp * (4 * Cw * H))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hpointGlog' : ∀ y, ‖g y‖ ≤ D * M ^ (-a) *
      Real.log (S + jp y) ^ (1 / 2 : ℝ) := by
    intro y
    have hy := hpointGlog y
    simpa [D, Real.sqrt_eq_rpow] using hy
  have hsource := dp_weightedSup_log_le_of_pointwise (1 / 2 : ℝ) S
    (D * M ^ (-a)) hS g hpointGlog'
  have hweightedG : weightedSup
      (fun y ↦ Real.log (S + jp y) ^ (-(1 / 2 : ℝ))) g ≤
        ENNReal.ofReal (D * M ^ (-a)) := hsource
  have hweightedLow : weightedSup
      (fun y ↦ Real.log (S + jp y) ^ (-(1 / 2 : ℝ))) (lowPass N g) ≤
        ENNReal.ofReal (Csup * (D * M ^ (-a))) := by
    calc
      _ ≤ ENNReal.ofReal Csup * weightedSup
          (fun y ↦ Real.log (S + jp y) ^ (-(1 / 2 : ℝ))) g :=
        hSup S hS N (by linarith) g g.continuous.aestronglyMeasurable
      _ ≤ ENNReal.ofReal Csup * ENNReal.ofReal (D * M ^ (-a)) :=
        mul_le_mul_of_nonneg_left hweightedG (by positivity)
      _ = ENNReal.ofReal (Csup * (D * M ^ (-a))) := by
        rw [ENNReal.ofReal_mul hCsup.le]
  have hlowPoint := dp_norm_le_weightedSup_log (1 / 2 : ℝ) S
    (Csup * (D * M ^ (-a))) hS (by positivity) (lowPass N g) hweightedLow x
  have hlogS : Real.log (S + jp x) = Real.log (T + R + jp x) := by
    simp [S]
  have hlowPoint' : ‖lowPass N g x‖ ≤ Csup * (D * M ^ (-a)) *
      Real.sqrt (Real.log (T + R + jp x)) := by
    calc
      ‖lowPass N g x‖ ≤ Csup * (D * M ^ (-a)) *
          Real.log (S + jp x) ^ (1 / 2 : ℝ) := hlowPoint
      _ = Csup * (D * M ^ (-a)) *
          Real.sqrt (Real.log (T + R + jp x)) := by
        rw [hlogS, ← Real.sqrt_eq_rpow]
  have hpointG' : ‖g x‖ ≤ D * M ^ (-a) *
      Real.sqrt (Real.log (T + R + jp x)) := by
    simpa [D, hlogS] using hpointGlog x
  have hres : ‖f x - lowPass N f x‖ ≤
      (1 + Csup) * D * M ^ (-a) * Real.sqrt (Real.log (T + R + jp x)) := by
    have hlin := dp_lowPass_sub_bounded N hNpos f fM Bf Bm
      hBfbound hBmbound x
    have hrepr := lowPass_lowPass_of_le M N hMpos hMN 2 f
      f.continuous.aestronglyMeasurable hfiniteF x
    have hreprM : lowPass N fM x = fM x := by
      simpa [fM] using hrepr
    have hlinG : lowPass N g x = lowPass N f x - fM x := by
      change lowPass N (fun y ↦ f y - fM y) x = lowPass N f x - fM x
      exact hlin.trans (by rw [hreprM])
    have heq : f x - lowPass N f x = g x - lowPass N g x := by
      rw [hlinG]
      change f x - lowPass N f x = (f x - fM x) - (lowPass N f x - fM x)
      ring
    rw [heq]
    calc
      ‖g x - lowPass N g x‖ ≤ ‖g x‖ + ‖lowPass N g x‖ := norm_sub_le _ _
      _ ≤ D * M ^ (-a) * Real.sqrt (Real.log (T + R + jp x)) +
          Csup * (D * M ^ (-a)) * Real.sqrt (Real.log (T + R + jp x)) :=
        add_le_add hpointG' hlowPoint'
      _ = (1 + Csup) * D * M ^ (-a) *
          Real.sqrt (Real.log (T + R + jp x)) := by ring
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hNle8M : N ≤ 8 * M := by linarith only [hMlow]
  have hNaLe : N ^ a ≤ 8 * M ^ a := by
    calc
      N ^ a ≤ (8 * M) ^ a := Real.rpow_le_rpow (by linarith) hNle8M ha0
      _ = (8 : ℝ) ^ a * M ^ a := by rw [Real.mul_rpow (by norm_num) (by linarith)]
      _ ≤ 8 * M ^ a := by
        have h8 : (8 : ℝ) ^ a ≤ 8 := by
          calc
            (8 : ℝ) ^ a ≤ 8 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
            _ = 8 := Real.rpow_one (8 : ℝ)
        exact mul_le_mul_of_nonneg_right h8 (Real.rpow_nonneg hMpos.le _)
  have hcancel : M ^ a * M ^ (-a) = 1 := by
    rw [← Real.rpow_add hMpos]
    simp
  calc
    N ^ a * ‖f x - lowPass N f x‖ ≤
        (8 * M ^ a) * ((1 + Csup) * D * M ^ (-a) *
          Real.sqrt (Real.log (T + R + jp x))) :=
      mul_le_mul hNaLe hres (norm_nonneg _) (by positivity)
    _ = 8 * (1 + Csup) * D * Real.sqrt (Real.log (T + R + jp x)) := by
      calc
        _ = 8 * (1 + Csup) * D * (M ^ a * M ^ (-a)) *
            Real.sqrt (Real.log (T + R + jp x)) := by ring
        _ = _ := by rw [hcancel]; ring

private lemma dp_all_real_scale_frequency_bound
    (p δ T R A Csup α H Cw Cp Cf B A₀ : ℝ) (m : ℕ)
    (hp3 : 3 ≤ p) (hT : 1 ≤ T) (hR : 10 ≤ R)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 4) (hα : 0 < α)
    (hmalpha : 4 ≤ (m : ℝ) * α) (hm : 1 ≤ m) (hH : 0 ≤ H)
    (hCw : 0 < Cw) (hCp : 0 < Cp) (hCf : 1 ≤ Cf) (hB : 0 ≤ B)
    (hA : 0 ≤ A) (hCsup : 0 < Csup)
    (hsmall : 4 * (1 + Csup) * A ≤ A₀)
    (hlarge : 8 * (1 + Csup) *
      (4 * Cf * (B + 2) * (1 + 2 / δ) +
        4 * (H + Cp * H + Cp * (4 * Cw * H))) ≤ A₀)
    (hSup : ∀ S : ℝ, 10 ≤ S → ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      weightedSup (fun x ↦ Real.log (S + jp x) ^ (-(1 / 2 : ℝ))) (lowPass N f) ≤
        ENNReal.ofReal Csup *
          weightedSup (fun x ↦ Real.log (S + jp x) ^ (-(1 / 2 : ℝ))) f)
    (hLow : ∀ R' : ℝ, 10 ≤ R' → ∀ N' : ℝ, 1 ≤ N' → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      holderNorm 0 (Set.Icc (-R') R') (lowPass N' f) ≤
        ENNReal.ofReal (Cp * N' ^ (0 : ℝ)) *
          holderNorm 0 (Set.Icc (-2 * R') (2 * R')) f +
        ENNReal.ofReal (Cp * (R' * N') ^ (-2 : ℝ)) * weightedL1 2 f)
    (hWeighted : ∀ S : ℝ, 10 ≤ S → ∀ B' : ℝ, 0 ≤ B' → ∀ f : ℝ → ℂ,
      (∀ x, ‖f x‖ ≤ B' * Real.log (S + jp x) ^ (2 : ℝ)) →
        weightedL1 2 f ≤ ENNReal.ofReal (Cw * B' * Real.log S ^ (2 : ℝ)))
    (u : C(ℝ × ℝ, ℂ)) (P : ℝ) (hP : 0 < P)
    (hper : ∀ t x, u (t, x + P) = u (t, x))
    (hTimes : ∀ k : ℕ,
      mixedHolderNorm α 0 (Set.Icc (-T) T)
        (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) u ≤
          ENNReal.ofReal (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)))
    (hGrid : ∀ k j : ℕ,
      ∀ i : Fin (dpCount T
        ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) + 1),
        holderNorm 0 (Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R))
          (highFreq (j + 1) (fun x ↦ u
            (dpGridTime T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) i.val, x))) ≤
          ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
            Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)))
    (hpoint : ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
      ‖u (t, x)‖ ≤ A * Real.log (T + R + jp x) ^ (2 / (p + 3)))
    (N : ℝ) (hN : 1 ≤ N) (t : ℝ) (ht : t ∈ Set.Icc (-T) T) (x : ℝ) :
    N ^ ((1 / 2 : ℝ) - δ) * ‖u (t, x) - lowPass N (fun y ↦ u (t, y)) x‖ ≤
      A₀ * Real.sqrt (Real.log (T + R + jp x)) := by
  by_cases hN4 : N ≤ 4
  · have hsmallBound := dp_small_real_scale_frequency_bound p δ T R A Csup hp3
      hδ hδ1 hT hR hA hCsup hSup (u.curry t) (hpoint t ht) N hN hN4 x
    calc
      _ ≤ 4 * (1 + Csup) * A *
          Real.sqrt (Real.log (T + R + jp x)) := hsmallBound
      _ ≤ A₀ * Real.sqrt (Real.log (T + R + jp x)) :=
        mul_le_mul_of_nonneg_right hsmall (Real.sqrt_nonneg _)
  · have hlargeBound := dp_large_real_scale_frequency_bound δ T R α H Cw Cp Cf B Csup
      m hT hR hδ hδ1 hα hmalpha hm hH hCw hCp hCf hB hCsup hSup hLow hWeighted
      u P hP hper hTimes hGrid N (by linarith) t ht x
    calc
      _ ≤ 8 * (1 + Csup) *
          (4 * Cf * (B + 2) * (1 + 2 / δ) +
            4 * (H + Cp * H + Cp * (4 * Cw * H))) *
          Real.sqrt (Real.log (T + R + jp x)) := hlargeBound
      _ ≤ A₀ * Real.sqrt (Real.log (T + R + jp x)) :=
        mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg _)

private lemma dp_linf_bad_bound (p : ℝ) (hp3 : 3 ≤ p)
    (A C c : ℝ) (hA : 1 ≤ A) (hC : 1 ≤ C)
    (hLarge : (16 * C) ^ 4 ≤ A) (hExp : 200 ≤ c * A ^ (1 / 4 : ℝ))
    (L : ℝ) (Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ))
    (T : ℝ) (hT : 1 ≤ T) (R : ℝ) (hR : 10 ≤ R)
    (hLinfty : ∀ T' : ℝ, 1 ≤ T' → ∀ S : ℝ, 10 ≤ S → ∀ lam : ℝ, 0 < lam →
      gibbs p L {φ | ENNReal.ofReal (C * (Real.log (T' + S) + lam) ^ (2 / (p + 3)) +
        C * (T' * S) ^ (-20 : ℝ) * lam ^ 2) <
          spaceTimeHolderNorm 0 T' (Set.Icc (-S) S) (Φ φ)} ≤
        ENNReal.ofReal (C * Real.exp (-c * lam))) :
    gibbs p L {φ | ¬ ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
      ‖(Φ φ) (t, x)‖ ≤ A * Real.log (T + R + jp x) ^ (2 / (p + 3))} ≤
        ENNReal.ofReal (2 * C * (T * R) ^ (-100 : ℝ)) := by
  let q := 2 / (p + 3)
  let S : ℕ → ℝ := fun k ↦ (2 : ℝ) ^ k * R
  let ell : ℕ → ℝ := fun k ↦ Real.log (T + S k)
  let lam : ℕ → ℝ := fun k ↦ A ^ (1 / 4 : ℝ) * ell k
  let cutoff : ℕ → ℝ := fun k ↦
    C * (ell k + lam k) ^ q + C * (T * S k) ^ (-20 : ℝ) * (lam k) ^ 2
  let E : ℕ → Set C(ℝ, ℂ) := fun k ↦
    {φ | ENNReal.ofReal (cutoff k) <
      spaceTimeHolderNorm 0 T (Set.Icc (-S k) (S k)) (Φ φ)}
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q ≤ 1 := by
    dsimp [q]
    rw [div_le_one (by linarith : 0 < p + 3)]
    linarith
  have htail (k : ℕ) : gibbs p L (E k) ≤
      ENNReal.ofReal (C * (T + S k) ^ (-200 : ℝ)) := by
    have hS : 10 ≤ S k := by
      dsimp [S]
      have hpow : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith [hR]
    have hU : 1 ≤ T + S k := by linarith [hT, hS]
    have hlam : 0 < lam k := by
      dsimp [lam, ell]
      have hlog : 0 < Real.log (T + S k) := by
        have h := dp_log_ge_one_sum T (S k) hT hS
        linarith
      positivity
    have hMeasure : gibbs p L (E k) ≤
        ENNReal.ofReal (C * Real.exp (-c * lam k)) := by
      simpa [E, cutoff, ell, q] using hLinfty T hT (S k) hS (lam k) hlam
    have hExp : Real.exp (-c * lam k) ≤ (T + S k) ^ (-200 : ℝ) := by
      have hExp' : Real.exp (-c * lam k) =
          Real.exp (-(c * A ^ (1 / 4 : ℝ)) * Real.log (T + S k)) := by
        congr 1
        dsimp [lam, ell]
        ring
      rw [hExp']
      exact dp_exp_power_le (T + S k) (c * A ^ (1 / 4 : ℝ)) hU hExp
    calc
      gibbs p L (E k) ≤ ENNReal.ofReal (C * Real.exp (-c * lam k)) := hMeasure
      _ ≤ ENNReal.ofReal (C * (T + S k) ^ (-200 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        exact mul_le_mul_of_nonneg_left hExp (by linarith)
  have hbadSub : {φ | ¬ ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
      ‖(Φ φ) (t, x)‖ ≤ A * Real.log (T + R + jp x) ^ q} ⊆ ⋃ k, E k := by
    intro φ hφ
    push Not at hφ
    rcases hφ with ⟨t, ht, x, hx⟩
    obtain ⟨k, hRSk, hjpSk, hSkup⟩ := dp_dyadic_scale R x hR
    have hSx : S k ≤ 2 * (R + jp x) := by simpa [S] using hSkup
    have hlog := dp_log_annular_compare T R x (S k) hT hR (by simpa [S] using hRSk)
      hSx
    have hS : 10 ≤ S k := by
      dsimp [S]
      have hpow : 1 ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith [hR]
    have hlogS : 1 ≤ ell k := by
      dsimp [ell]
      exact dp_log_ge_one_sum T (S k) hT hS
    have hhalfpow : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ q :=
      Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) hq1
    have hfactor : (ell k / 2) ^ q = ell k ^ q * (1 / 2 : ℝ) ^ q := by
      rw [show ell k / 2 = ell k * (1 / 2 : ℝ) by ring,
        Real.mul_rpow (by linarith [hlogS]) (by norm_num)]
    have hsmall : ell k ^ q / 2 ≤ (ell k / 2) ^ q := by
      rw [hfactor]
      nlinarith [Real.rpow_nonneg (by linarith [hlogS] : 0 ≤ ell k) q]
    have hpow : (ell k / 2) ^ q ≤ Real.log (T + R + jp x) ^ q :=
      Real.rpow_le_rpow (by linarith [hlogS]) hlog hq0.le
    have hpointlog : A / 2 * ell k ^ q ≤ A * Real.log (T + R + jp x) ^ q := by
      have hA0 : 0 ≤ A := by linarith
      calc
        A / 2 * ell k ^ q = A * (ell k ^ q / 2) := by ring
        _ ≤ A * (ell k / 2) ^ q := mul_le_mul_of_nonneg_left hsmall hA0
        _ ≤ A * Real.log (T + R + jp x) ^ q := mul_le_mul_of_nonneg_left hpow hA0
    have hcut : cutoff k ≤ A / 2 * ell k ^ q := by
      dsimp [cutoff, ell, lam, q]
      exact dp_linfty_threshold_absorb p C A T (S k) hp3 hC (by linarith)
        hT hS hLarge
    have hnorm : ‖(Φ φ) (t, x)‖ₑ ≤
        spaceTimeHolderNorm 0 T (Set.Icc (-S k) (S k)) (Φ φ) :=
      dp_spaceTime_eval_le (Φ φ) T (S k) t x ht (by
        constructor
        · have habs : |x| ≤ S k := (dp_jp_ge_abs x).trans hjpSk
          exact (abs_le.mp habs).1
        · have habs : |x| ≤ S k := (dp_jp_ge_abs x).trans hjpSk
          exact (abs_le.mp habs).2)
    have hnormstrict : ENNReal.ofReal (A / 2 * ell k ^ q) < ‖(Φ φ) (t, x)‖ₑ := by
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (mul_nonneg (by linarith) (Real.rpow_nonneg (by linarith [hlogS]) _))).2
        (lt_of_le_of_lt hpointlog hx)
    have hmem : φ ∈ E k := by
      change ENNReal.ofReal (cutoff k) <
        spaceTimeHolderNorm 0 T (Set.Icc (-S k) (S k)) (Φ φ)
      apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hcut)
      exact hnormstrict.trans_le hnorm
    exact Set.mem_iUnion.mpr ⟨k, hmem⟩
  have hsumNonneg : ∀ k, 0 ≤ C * (T + S k) ^ (-200 : ℝ) := by
    intro k
    positivity
  have hsum : Summable (fun k : ℕ ↦ C * (T + S k) ^ (-200 : ℝ)) := by
    exact (dp_annular_summable T R hT hR).mul_left C
  calc
    gibbs p L {φ | ¬ ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
        ‖(Φ φ) (t, x)‖ ≤ A * Real.log (T + R + jp x) ^ q} ≤
        gibbs p L (⋃ k, E k) := measure_mono hbadSub
    _ ≤ ∑' k : ℕ, gibbs p L (E k) := measure_iUnion_le _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C * (T + S k) ^ (-200 : ℝ)) :=
      tsum_le_tsum htail
    _ = ENNReal.ofReal (∑' k : ℕ, C * (T + S k) ^ (-200 : ℝ)) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg hsumNonneg hsum]
    _ = ENNReal.ofReal (C * ∑' k : ℕ, (T + S k) ^ (-200 : ℝ)) := by
      rw [tsum_mul_left]
    _ ≤ ENNReal.ofReal (2 * C * (T * R) ^ (-100 : ℝ)) := by
      apply ENNReal.ofReal_le_ofReal
      have hC0 : 0 ≤ C := by linarith
      have hsumBound := dp_annular_tsum T R hT hR
      dsimp [S] at hsumBound ⊢
      calc
        C * ∑' k : ℕ, (T + (2 : ℝ) ^ k * R) ^ (-200 : ℝ) ≤
            C * (2 * (T * R) ^ (-100 : ℝ)) := mul_le_mul_of_nonneg_left hsumBound hC0
        _ = 2 * C * (T * R) ^ (-100 : ℝ) := by ring

theorem gibbs_not_isGoodSolution_le (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4) :
    ∃ A₀₀ : ℝ, 1 ≤ A₀₀ ∧ ∀ A₀ : ℝ,
      A₀₀ ≤ A₀ → ∃ A₁ : ℝ, 1 ≤ A₁ ∧
      ∀ L : ℝ, 10 ≤ L → ∀ Φ : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ), IsGibbsFlow p L Φ →
        ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
          gibbs p L {φ | ¬ IsGoodSolution p δ A₀ T R (Φ φ)} ≤
            ENNReal.ofReal (A₁ / 2 * (T * R) ^ (-100 : ℝ)) := by
  classical
  obtain ⟨Cinf, cinf, hCinf, hcinf, hLinftyTail⟩ := uniform_linfty_tail p hp3 hp5
  obtain ⟨Ch, ch, hCh, hch, hHolderTail⟩ :=
    uniform_hoelder_tail p hp3 hp5 (δ / 8) (by positivity) (by nlinarith [hδ])
  obtain ⟨Cf, cf, hCf, hcf, hGridTail⟩ := gibbs_highFreq_tail p (by linarith)
  obtain ⟨Csup, hCsup, hSup⟩ :=
    weightedSup_log_lowPass_le (1 / 2 : ℝ) (by norm_num)
  obtain ⟨Cp, hCp, hLow⟩ :=
    holderNorm_lowPass_le 0 (by norm_num) (by norm_num) 2 (by norm_num)
  obtain ⟨Cw, hCw, hWeighted⟩ :=
    weightedL1_le_of_norm_le_log 2 2 (by norm_num) (by norm_num)
  let α := δ / 8
  let m : ℕ := Nat.ceil (32 / δ)
  have hα : 0 < α := by dsimp [α]; positivity
  have hαlt : α < 1 / 4 := by dsimp [α]; linarith
  have hceil : 32 / δ ≤ (m : ℝ) := by
    exact_mod_cast (Nat.le_ceil (32 / δ))
  have hm : 1 ≤ m := by
    have hratio : 1 ≤ 32 / δ := by
      apply (le_div_iff₀ hδ0).2
      linarith
    exact_mod_cast hratio.trans hceil
  have hmalpha : 4 ≤ (m : ℝ) * α := by
    have hmdelta : 32 ≤ (m : ℝ) * δ := (div_le_iff₀ hδ0).mp hceil
    dsimp [α]
    nlinarith
  let Bh := 200 / ch
  let H := Ch * (Bh + 2) ^ 2
  let B := ((m : ℝ) + 200) / cf
  let K := 8 * (1 + Csup)
  let D := 4 * Cf * (B + 2) * (1 + 2 / δ) +
    4 * (H + Cp * H + Cp * (4 * Cw * H))
  let M₁ := K * (16 * Cinf) ^ 4
  let M₂ := K * (200 / cinf) ^ 4
  let M₃ := K * D
  let A₀₀ := max 1 (max M₁ (max M₂ M₃))
  let Cprob := 2 * Cinf + 2 * Ch + 12 * Cf
  let A₁ := max 1 (2 * Cprob)
  have hA₀₀ : 1 ≤ A₀₀ := by dsimp [A₀₀]; exact le_max_left _ _
  have hBh : 0 < Bh := by dsimp [Bh]; positivity
  have hHolderExp : 200 ≤ ch * Bh := by
    dsimp [Bh]
    field_simp [hch.ne']
    norm_num
  have hHolderLarge : Ch * (Bh + 2) ^ 2 ≤ H := by rfl
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hRate : cf * B = (m : ℝ) + 200 := by
    dsimp [B]
    field_simp [hcf.ne']
  have hKpos : 0 < K := by dsimp [K]; positivity
  have hKone : 1 ≤ K := by dsimp [K]; linarith [hCsup]
  have hM₁ : M₁ ≤ A₀₀ := by
    change M₁ ≤ max 1 (max M₁ (max M₂ M₃))
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hM₂ : M₂ ≤ A₀₀ := by
    change M₂ ≤ max 1 (max M₁ (max M₂ M₃))
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hM₃ : M₃ ≤ A₀₀ := by
    change M₃ ≤ max 1 (max M₁ (max M₂ M₃))
    exact ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hKleM₁ : K ≤ M₁ := by
    have hbase : 1 ≤ 16 * Cinf := by linarith only [hCinf]
    have h16 : 1 ≤ (16 * Cinf) ^ 4 := one_le_pow₀ hbase
    change K ≤ K * (16 * Cinf) ^ 4
    calc
      K = K * 1 := by ring
      _ ≤ K * (16 * Cinf) ^ 4 := mul_le_mul_of_nonneg_left h16 hKpos.le
  have hKleA₀₀ : K ≤ A₀₀ := hKleM₁.trans hM₁
  have hCprob : 0 ≤ Cprob := by dsimp [Cprob]; positivity
  have hA₁ : 1 ≤ A₁ := by dsimp [A₁]; exact le_max_left _ _
  have hA₁coeff : Cprob ≤ A₁ / 2 := by
    have hmax : 2 * Cprob ≤ A₁ := by dsimp [A₁]; exact le_max_right _ _
    linarith only [hmax]
  refine ⟨A₀₀, hA₀₀, ?_⟩
  intro A₀ hA₀
  have hA₀nonneg : 0 ≤ A₀ := by linarith [hA₀₀.trans hA₀]
  have hKleA₀ : K ≤ A₀ := hKleA₀₀.trans hA₀
  let Ac := A₀ / K
  have hAc : 1 ≤ Ac := by
    dsimp [Ac]
    exact (le_div_iff₀ hKpos).2 (by simpa using hKleA₀)
  have hAcNonneg : 0 ≤ Ac := by linarith
  have hAcLarge : (16 * Cinf) ^ 4 ≤ Ac := by
    dsimp [Ac]
    apply (le_div_iff₀ hKpos).2
    calc
      (16 * Cinf) ^ 4 * K = K * (16 * Cinf) ^ 4 := by ring
      _ = M₁ := by rfl
      _ ≤ A₀ := hM₁.trans hA₀
  have hAcThreshold : (200 / cinf) ^ 4 ≤ Ac := by
    dsimp [Ac]
    apply (le_div_iff₀ hKpos).2
    calc
      (200 / cinf) ^ 4 * K = K * (200 / cinf) ^ 4 := by ring
      _ = M₂ := by rfl
      _ ≤ A₀ := hM₂.trans hA₀
  have hAcRoot : 200 / cinf ≤ Ac ^ (1 / 4 : ℝ) :=
    dp_fourthRoot_ge Ac (200 / cinf) (by linarith) hAcThreshold
  have hAcExp : 200 ≤ cinf * Ac ^ (1 / 4 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hAcRoot hcinf.le
    have hcancel : cinf * (200 / cinf) = 200 := by field_simp [hcinf.ne']
    rw [hcancel] at hmul
    exact hmul
  have hsmallCoeff : 4 * (1 + Csup) * Ac ≤ A₀ := by
    have hfactor : 4 * (1 + Csup) ≤ K := by dsimp [K]; linarith
    calc
      4 * (1 + Csup) * Ac ≤ K * Ac := mul_le_mul_of_nonneg_right hfactor hAcNonneg
      _ = A₀ := by dsimp [Ac]; field_simp [hKpos.ne']
  have hlargeCoeff : 8 * (1 + Csup) * D ≤ A₀ := by
    have hM₃A₀ : M₃ ≤ A₀ := hM₃.trans hA₀
    simpa [M₃, K] using hM₃A₀
  refine ⟨A₁, hA₁, ?_⟩
  intro L hL Φ hflow T hT R hR
  let P := 2 * Real.pi * L
  have hP : 0 < P := by dsimp [P]; positivity
  have hLinfty := hLinftyTail L hL Φ hflow
  have hHolder (S : ℝ) (hS : 10 ≤ S) (lam : ℝ) (hlam : 0 < lam) :
      gibbs p L {φ | ENNReal.ofReal (Ch * (Real.log (T + S) + lam) ^ (2 : ℝ)) <
        mixedHolderNorm α 0 (Set.Icc (-T) T) (Set.Icc (-S) S) (Φ φ)} ≤
          ENNReal.ofReal (Ch * Real.exp (-ch * lam)) := by
    have htwo : (↑(2 : ℕ) : ℝ) = 2 := by norm_num
    simpa only [← Real.rpow_natCast, htwo, α] using
      hHolderTail L hL Φ hflow T hT S hS lam hlam
  have hGrid (j : ℕ) (S : ℝ) (hS : 10 ≤ S) (lam : ℝ) (hlam : 0 < lam) :=
    hGridTail L hL (j + 1) S hS lam hlam
  have hHolderUnion := dp_holder_bad_union_bound p L T R α Ch ch Bh H Φ hT hR
    hCh hBh hHolderLarge hHolderExp hHolder
  have hGridUnion := dp_grid_frequency_union_bound p L T R Cf cf B Φ hflow hT hR
    hCf hcf m hm hRate hGrid
  let Espace : Set C(ℝ, ℂ) := {φ | ¬ ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
    ‖(Φ φ) (t, x)‖ ≤ Ac * Real.log (T + R + jp x) ^ (2 / (p + 3))}
  let Eholder : Set C(ℝ, ℂ) := ⋃ k : ℕ, {φ | ENNReal.ofReal
    (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)) <
      mixedHolderNorm α 0 (Set.Icc (-T) T)
        (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) (Φ φ)}
  let Egrid : Set C(ℝ, ℂ) := ⋃ k : ℕ, ⋃ j : ℕ,
    ⋃ i : Fin (dpCount T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) + 1),
      {φ | ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
        Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R))
            (highFreq (j + 1) (fun x ↦ Φ φ
              (dpGridTime T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) i.val, x)))}
  let Eperiodic : Set C(ℝ, ℂ) :=
    {φ | ¬ IsPeriodicNLSSolution p L φ (Φ φ)}
  let Eunion := (Espace ∪ Eholder) ∪ (Egrid ∪ Eperiodic)
  have hspaceMeasure : gibbs p L Espace ≤
      ENNReal.ofReal (2 * Cinf * (T * R) ^ (-100 : ℝ)) :=
    dp_linf_bad_bound p hp3 Ac Cinf cinf hAc hCinf hAcLarge hAcExp L Φ T hT R hR hLinfty
  have hperiodicMeasure : gibbs p L Eperiodic = 0 := by
    rw [← ae_iff]
    simpa [Eperiodic] using hflow.2.1
  have hbadSub : {φ | ¬ IsGoodSolution p δ A₀ T R (Φ φ)} ⊆ Eunion := by
    intro φ hbad
    by_contra hnot
    have hnspace : φ ∉ Espace := by
      intro hmem
      exact hnot (Or.inl (Or.inl hmem))
    have hnholder : φ ∉ Eholder := by
      intro hmem
      exact hnot (Or.inl (Or.inr hmem))
    have hngrid : φ ∉ Egrid := by
      intro hmem
      exact hnot (Or.inr (Or.inl hmem))
    have hnperiodic : φ ∉ Eperiodic := by
      intro hmem
      exact hnot (Or.inr (Or.inr hmem))
    have hspatialAc : ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
        ‖(Φ φ) (t, x)‖ ≤ Ac * Real.log (T + R + jp x) ^ (2 / (p + 3)) := by
      exact not_not.mp (by simpa [Espace] using hnspace)
    have hspatial : ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
        ‖(Φ φ) (t, x)‖ ≤ A₀ * Real.log (T + R + jp x) ^ (2 / (p + 3)) := by
      intro t ht x
      have hlog : 0 ≤ Real.log (T + R + jp x) := by
        have h := dp_log_ge_one (T + R) x (by linarith [hT, hR])
        linarith
      have hpow : 0 ≤ Real.log (T + R + jp x) ^ (2 / (p + 3)) :=
        Real.rpow_nonneg hlog _
      calc
        ‖(Φ φ) (t, x)‖ ≤ Ac * Real.log (T + R + jp x) ^ (2 / (p + 3)) :=
          hspatialAc t ht x
        _ ≤ A₀ * Real.log (T + R + jp x) ^ (2 / (p + 3)) :=
          mul_le_mul_of_nonneg_right (by
            dsimp [Ac]
            exact div_le_self hA₀nonneg hKone) hpow
    have hTimes : ∀ k : ℕ,
        mixedHolderNorm α 0 (Set.Icc (-T) T)
          (Set.Icc (-2 * ((2 : ℝ) ^ k * R)) (2 * ((2 : ℝ) ^ k * R))) (Φ φ) ≤
            ENNReal.ofReal (H * Real.log (T + (2 : ℝ) ^ k * R) ^ (2 : ℝ)) := by
      intro k
      apply le_of_not_gt
      intro hbadHolder
      apply hnholder
      exact Set.mem_iUnion.mpr ⟨k, hbadHolder⟩
    have hGridPoint : ∀ k j : ℕ,
        ∀ i : Fin (dpCount T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) + 1),
        holderNorm 0 (Set.Icc (-((2 : ℝ) ^ k * R)) ((2 : ℝ) ^ k * R))
          (highFreq (j + 1) (fun x ↦ Φ φ
            (dpGridTime T ((T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ m) i.val, x))) ≤
          ENNReal.ofReal (Cf * ((2 : ℝ) ^ j) ^ (-(1 / 2 : ℝ)) * (B + 2) *
            Real.log (T * ((2 : ℝ) ^ k * R) * (2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) := by
      intro k j i
      apply le_of_not_gt
      intro hbadGrid
      apply hngrid
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨j,
        Set.mem_iUnion.mpr ⟨i, hbadGrid⟩⟩⟩
    have hsol : IsPeriodicNLSSolution p L φ (Φ φ) :=
      not_not.mp (by simpa [Eperiodic] using hnperiodic)
    have hper : ∀ t x, (Φ φ) (t, x + P) = (Φ φ) (t, x) := by
      simpa [P] using hsol.1
    have hGood : IsGoodSolution p δ A₀ T R (Φ φ) := by
      refine ⟨hspatial, ?_⟩
      intro N hN t ht x
      have hfrequency := dp_all_real_scale_frequency_bound p δ T R Ac Csup α H Cw Cp Cf B A₀
        m hp3 hT hR hδ0 (by linarith [hδ]) hα hmalpha hm (by positivity)
        hCw hCp hCf hB hAcNonneg hCsup hsmallCoeff hlargeCoeff hSup hLow hWeighted
        (Φ φ) P hP hper hTimes hGridPoint hspatialAc N hN t ht x
      simpa [Real.sqrt_eq_rpow] using hfrequency
    exact hbad hGood
  have hfactor : 0 ≤ (T * R) ^ (-100 : ℝ) := by positivity
  have hCoeff1 : 0 ≤ 2 * Cinf + 2 * Ch := by positivity
  have hCoeff2 : 0 ≤ 12 * Cf := by positivity
  have hprobUnion : gibbs p L Eunion ≤ ENNReal.ofReal (Cprob * (T * R) ^ (-100 : ℝ)) := by
    calc
      gibbs p L Eunion ≤ gibbs p L (Espace ∪ Eholder) +
          gibbs p L (Egrid ∪ Eperiodic) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((2 * Cinf + 2 * Ch) * (T * R) ^ (-100 : ℝ)) +
          ENNReal.ofReal (12 * Cf * (T * R) ^ (-100 : ℝ)) := by
        apply add_le_add
        · calc
            gibbs p L (Espace ∪ Eholder) ≤ gibbs p L Espace + gibbs p L Eholder :=
              measure_union_le _ _
            _ ≤ ENNReal.ofReal (2 * Cinf * (T * R) ^ (-100 : ℝ)) +
                ENNReal.ofReal (2 * Ch * (T * R) ^ (-100 : ℝ)) :=
              add_le_add hspaceMeasure hHolderUnion
            _ = ENNReal.ofReal ((2 * Cinf + 2 * Ch) * (T * R) ^ (-100 : ℝ)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              ring
        · calc
            gibbs p L (Egrid ∪ Eperiodic) ≤ gibbs p L Egrid + gibbs p L Eperiodic :=
              measure_union_le _ _
            _ ≤ ENNReal.ofReal (12 * Cf * (T * R) ^ (-100 : ℝ)) := by
              simpa [Egrid, hperiodicMeasure] using hGridUnion
      _ = ENNReal.ofReal (Cprob * (T * R) ^ (-100 : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        dsimp [Cprob]
        ring
  have hA₁target : Cprob * (T * R) ^ (-100 : ℝ) ≤
      A₁ / 2 * (T * R) ^ (-100 : ℝ) :=
    mul_le_mul_of_nonneg_right hA₁coeff hfactor
  calc
    gibbs p L {φ | ¬ IsGoodSolution p δ A₀ T R (Φ φ)} ≤ gibbs p L Eunion :=
      measure_mono hbadSub
    _ ≤ ENNReal.ofReal (Cprob * (T * R) ^ (-100 : ℝ)) := hprobUnion
    _ ≤ ENNReal.ofReal (A₁ / 2 * (T * R) ^ (-100 : ℝ)) :=
      ENNReal.ofReal_le_ofReal hA₁target

theorem prob_not_goodEvent_le (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 4) :
    ∃ A₀₀ : ℝ, 1 ≤ A₀₀ ∧ ∀ A₀ : ℝ,
      A₀₀ ≤ A₀ → ∃ A₁ : ℝ, 1 ≤ A₁ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (L : ℝ),
        20 ≤ L → ∀ (φL φM : Ω → C(ℝ, ℂ))
          (ΦL ΦM : C(ℝ, ℂ) → C(ℝ × ℝ, ℂ)),
        Measurable φL → Measurable φM → P.map φL = gibbs p L →
        P.map φM = gibbs p (L / 2) → IsGibbsFlow p L ΦL → IsGibbsFlow p (L / 2) ΦM →
        ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
          P {ω | ¬ goodEvent p δ A₀ T R (ΦL (φL ω)) (ΦM (φM ω))} ≤
            ENNReal.ofReal (A₁ * (T * R) ^ (-100 : ℝ)) := by
  obtain ⟨A₀₀, hA₀₀, hForA₀⟩ := gibbs_not_isGoodSolution_le p hp3 hp5 δ hδ0 hδ
  refine ⟨A₀₀, hA₀₀, ?_⟩
  intro A₀ hA₀
  obtain ⟨A₁, hA₁, hBound⟩ := hForA₀ A₀ hA₀
  refine ⟨A₁, hA₁, ?_⟩
  intro Ω inst P hP L hL φL φM ΦL ΦM hφL hφM hmapL hmapM hflowL hflowM T hT R hR
  have hL2 : 10 ≤ L / 2 := by linarith
  let E_L : Set C(ℝ, ℂ) := {φ | ¬ IsGoodSolution p δ A₀ T R (ΦL φ)}
  let E_M : Set C(ℝ, ℂ) := {φ | ¬ IsGoodSolution p δ A₀ T R (ΦM φ)}
  let F_L : Set Ω := {ω | ¬ IsGoodSolution p δ A₀ T R (ΦL (φL ω))}
  let F_M : Set Ω := {ω | ¬ IsGoodSolution p δ A₀ T R (ΦM (φM ω))}
  have hpreL : P F_L ≤ gibbs p L E_L := by
    calc
      P F_L = P {ω | φL ω ∈ E_L} := by rfl
      _ ≤ P.map φL E_L := Measure.le_map_apply hφL.aemeasurable E_L
      _ = gibbs p L E_L := congrArg (fun μ : Measure C(ℝ, ℂ) ↦ μ E_L) hmapL
  have hpreM : P F_M ≤ gibbs p (L / 2) E_M := by
    calc
      P F_M = P {ω | φM ω ∈ E_M} := by rfl
      _ ≤ P.map φM E_M := Measure.le_map_apply hφM.aemeasurable E_M
      _ = gibbs p (L / 2) E_M := congrArg (fun μ : Measure C(ℝ, ℂ) ↦ μ E_M) hmapM
  have htailL := hBound L (by linarith [hL]) ΦL hflowL T hT R hR
  have htailM := hBound (L / 2) hL2 ΦM hflowM T hT R hR
  have hbadL := hpreL.trans htailL
  have hbadM := hpreM.trans htailM
  have hsubset : {ω | ¬ goodEvent p δ A₀ T R (ΦL (φL ω)) (ΦM (φM ω))} ⊆
      F_L ∪ F_M := by
    intro ω hbad
    by_contra hnot
    have hgoodL : IsGoodSolution p δ A₀ T R (ΦL (φL ω)) := by
      by_contra hnotL
      exact hnot (Or.inl (by simpa [F_L] using hnotL))
    have hgoodM : IsGoodSolution p δ A₀ T R (ΦM (φM ω)) := by
      by_contra hnotM
      exact hnot (Or.inr (by simpa [F_M] using hnotM))
    exact hbad ⟨hgoodL, hgoodM⟩
  have hfactor : 0 ≤ (T * R) ^ (-100 : ℝ) := by positivity
  calc
    P {ω | ¬ goodEvent p δ A₀ T R (ΦL (φL ω)) (ΦM (φM ω))} ≤ P (F_L ∪ F_M) :=
      measure_mono hsubset
    _ ≤ P F_L + P F_M := measure_union_le _ _
    _ ≤ ENNReal.ofReal (A₁ / 2 * (T * R) ^ (-100 : ℝ)) +
        ENNReal.ofReal (A₁ / 2 * (T * R) ^ (-100 : ℝ)) :=
      add_le_add hbadL hbadM
    _ = ENNReal.ofReal (A₁ * (T * R) ^ (-100 : ℝ)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end InfiniteVolume

end
