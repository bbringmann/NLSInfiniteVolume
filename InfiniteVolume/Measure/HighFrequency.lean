module

public import InfiniteVolume.Measure.FieldComparison
public import InfiniteVolume.Measure.Observables
import InfiniteVolume.Probability.GaussianMoments
import InfiniteVolume.Frozen.Prelim.MaximumTail
import InfiniteVolume.Gibbs.Basic
import InfiniteVolume.LittlewoodPaley.LocalConstancy
import InfiniteVolume.LittlewoodPaley.Operators
import InfiniteVolume.Measure.Crude
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Real.Sqrt

/-!
# High-frequency estimates for the Gibbs measure
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma rpow_nat_mul (a : ℝ) (i : ℕ) :
    Real.rpow 2 (a * (i : ℝ)) = (Real.rpow 2 a) ^ i := by
  calc
    Real.rpow 2 (a * (i : ℝ)) = (Real.rpow 2 a) ^ (i : ℝ) :=
      (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) a (i : ℝ))
    _ = (Real.rpow 2 a) ^ i := Real.rpow_natCast _ _

private lemma sqrt_add_le_sqrt_add_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · rw [add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    nlinarith [mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]

private lemma sqrt_nat_le_succ (i : ℕ) :
    Real.sqrt (i : ℝ) ≤ (i : ℝ) + 1 := by
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · nlinarith [sq_nonneg ((i : ℝ) - 1)]

private lemma one_add_nat_div_four_le_pow (i : ℕ) :
    1 + (i : ℝ) / 4 ≤ (5 / 4 : ℝ) ^ i := by
  induction i with
  | zero => norm_num
  | succ i hi =>
      rw [pow_succ]
      push_cast
      have hi0 : 0 ≤ (i : ℝ) := by positivity
      calc
        1 + (↑i + 1) / 4 ≤ (1 + (↑i : ℝ) / 4) * (5 / 4) := by nlinarith [hi0]
        _ ≤ (5 / 4 : ℝ) ^ i * (5 / 4) :=
          mul_le_mul_of_nonneg_right hi (by norm_num)

private lemma one_add_nat_div_four_le_rpow (i : ℕ) :
    1 + (i : ℝ) / 4 ≤ Real.rpow 2 ((i : ℝ) / 2) := by
  have hsqrt : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
    apply (Real.le_sqrt' (by norm_num : (0 : ℝ) < 5 / 4)).2
    norm_num
  have hpow : (5 / 4 : ℝ) ^ i ≤ (Real.sqrt 2) ^ i :=
    pow_le_pow_left₀ (by norm_num) hsqrt i
  calc
    1 + (i : ℝ) / 4 ≤ (5 / 4 : ℝ) ^ i := one_add_nat_div_four_le_pow i
    _ ≤ (Real.sqrt 2) ^ i := hpow
    _ = Real.rpow 2 ((i : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow]
      calc
        (Real.rpow 2 (1 / 2 : ℝ)) ^ i =
            Real.rpow 2 ((1 / 2 : ℝ) * (i : ℝ)) := (rpow_nat_mul _ _).symm
        _ = Real.rpow 2 ((i : ℝ) / 2) := by congr 1; ring

/-- (3.15)–(3.16), the exponential-square moment of one Littlewood–Paley block
under the Gibbs measure. -/
theorem lintegral_exp_lpBlock_gibbs_le :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ p : ℝ, 1 < p → ∀ L : ℝ, 10 ≤ L → ∀ j : ℕ, ∀ x : ℝ,
      ∫⁻ φ, ENNReal.ofReal (Real.exp (c * 2 ^ j * ‖lpBlock j φ x‖ ^ 2)) ∂gibbs p L ≤
        ENNReal.ofReal C := by
  obtain ⟨B, hB, hcoeff⟩ := sum_norm_lpBlockCoeff_sq_le
  let c : ℝ := 1 / (8 * B)
  let C : ℝ := 2 * ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ)))
  refine ⟨c, C, ?_, ?_, ?_⟩
  · dsimp [c]
    positivity
  · dsimp [C]
    positivity
  · intro p hp L hL j x
    have hLpos : 0 < L := by linarith
    let v : ℝ := B * ((2 : ℝ) ^ j)⁻¹
    have hv : ∀ M : ℕ,
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          ‖(lpBlockSymbol j ((k : ℝ) / L) : ℂ) * gffCoeff L x k‖ ^ 2 ≤ v := by
      intro M
      have h := hcoeff L (by linarith) j x M
      simpa only [v] using h
    let Ψ : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (Real.exp (c * (2 : ℝ) ^ j * r ^ 2))
    have hΨc : Continuous Ψ := by
      change Continuous (fun r : ℝ ↦ ENNReal.ofReal (Real.exp (c * (2 : ℝ) ^ j * r ^ 2)))
      exact ENNReal.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))
    have hΨ : MonotoneOn Ψ (Set.Ici 0) := by
      intro a ha b hb hab
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have hsq : a ^ 2 ≤ b ^ 2 := (sq_le_sq₀ ha hb).mpr hab
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hcomp := lintegral_gibbs_comparison p L hp hLpos
      (fun φ : C(ℝ, ℂ) ↦ lpBlock j φ x)
      (continuousOn_lpBlock_apply j x (2 * Real.pi * L) (by positivity))
      (fun k : ℤ ↦ (lpBlockSymbol j ((k : ℝ) / L) : ℂ) * gffCoeff L x k)
      (fun M g ↦ lpBlock_gffPartialSum L hLpos j g M x) v hv Ψ hΨc hΨ
    have harg (s : ℝ) :
        c * (2 : ℝ) ^ j * (Real.sqrt (2 * v) * |s|) ^ 2 = (1 / 4 : ℝ) * s ^ 2 := by
      dsimp [c, v]
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (B * ((2 : ℝ) ^ j)⁻¹)), sq_abs]
      field_simp
      ring
    have hgaussian :
        ∫⁻ s, Ψ (Real.sqrt (2 * v) * |s|) ∂gaussianReal 0 1 =
          ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
      calc
        _ = ∫⁻ s, ENNReal.ofReal (Real.exp ((1 / 4 : ℝ) * s ^ 2)) ∂gaussianReal 0 1 := by
          apply lintegral_congr
          intro s
          simp only [Ψ]
          rw [harg]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
          simpa only [show (1 : ℝ) - 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num] using
            (lintegral_exp_mul_sq_gaussianReal (θ := 1 / 4) (by norm_num))
    rw [hgaussian] at hcomp
    calc
      _ ≤ 2 * ENNReal.ofReal ((1 / 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
        simpa only [Ψ] using hcomp
      _ = ENNReal.ofReal C := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
          ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]

/-- A square-root logarithmic dyadic series bound used to assemble the high-frequency tail. -/
theorem dyadic_log_sqrt_sum_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 10 ≤ R → ∀ j : ℕ, ∀ t : ℝ, 1 ≤ t →
        Summable (fun i : ℕ ↦
          Real.rpow 2 (-(i : ℝ) / 2) *
            Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) +
              Real.rpow 2 ((i : ℝ) / 2) * t)) ∧
        (∑' i : ℕ,
          Real.rpow 2 (-(i : ℝ) / 2) *
            Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) +
              Real.rpow 2 ((i : ℝ) / 2) * t))
          ≤ C * Real.sqrt (Real.log (R * (2 : ℝ) ^ j) + t) := by
  let q : ℝ := Real.rpow 2 (-(1 / 2 : ℝ))
  let r : ℝ := Real.rpow 2 (-(1 / 4 : ℝ))
  let s : ℝ := Real.rpow 2 (1 / 4 : ℝ)
  let a : ℝ := Real.sqrt (Real.log 2)
  let major : ℕ → ℝ := fun i ↦ (1 + a) * q ^ i + a * ((i : ℝ) * q ^ i) + r ^ i
  have hqpos : 0 < q := by
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hq_lt : q < 1 := by
    dsimp [q]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hrpos : 0 < r := by
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hr_lt : r < 1 := by
    dsimp [r]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hspos : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqsum : Summable (fun i : ℕ ↦ q ^ i) :=
    summable_geometric_of_lt_one (by positivity) hq_lt
  have hqnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hqpos]
    exact hq_lt
  have hqmul : Summable (fun i : ℕ ↦ (i : ℝ) * q ^ i) := by
    simpa only [pow_one, Nat.cast_one, one_mul] using
      (summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := q) hqnorm)
  have hrsum : Summable (fun i : ℕ ↦ r ^ i) :=
    summable_geometric_of_lt_one (by positivity) hr_lt
  have hmajor : Summable major := by
    dsimp [major]
    exact ((hqsum.mul_left (1 + a)).add (hqmul.mul_left a)).add hrsum
  have hmajorScaled (U : ℝ) : Summable (fun i : ℕ ↦ major i * Real.sqrt U) :=
    hmajor.mul_right (Real.sqrt U)
  have hweight (i : ℕ) : Real.rpow 2 (-(i : ℝ) / 2) = q ^ i := by
    calc
      Real.rpow 2 (-(i : ℝ) / 2) = Real.rpow 2 ((-(1 / 2 : ℝ)) * (i : ℝ)) := by
        congr 1
        ring
      _ = (Real.rpow 2 (-(1 / 2 : ℝ))) ^ i := rpow_nat_mul _ _
      _ = q ^ i := by simp [q]
  have hquarter (i : ℕ) :
      Real.rpow 2 ((i : ℝ) / 4) = s ^ i := by
    calc
      Real.rpow 2 ((i : ℝ) / 4) = Real.rpow 2 ((1 / 4 : ℝ) * (i : ℝ)) := by
        congr 1
        ring
      _ = (Real.rpow 2 (1 / 4 : ℝ)) ^ i := rpow_nat_mul _ _
      _ = s ^ i := by simp [s]
  have hratio : q * s = r := by
    dsimp [q, s, r]
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),
      Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),
      Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)), ← Real.exp_add]
    congr 1
    ring
  refine ⟨1 + |∑' i : ℕ, major i|, by positivity, ?_⟩
  intro R hR j t ht
  let A : ℝ := Real.log (R * (2 : ℝ) ^ j)
  let U : ℝ := A + t
  have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hRpos : 0 < R := by linarith
  have hbase : 1 < R * (2 : ℝ) ^ j := by
    have hmul := mul_le_mul_of_nonneg_left h2j hRpos.le
    have hRlarge : 1 < R := by linarith
    calc
      1 < R := hRlarge
      _ ≤ R * (2 : ℝ) ^ j := by simpa using hmul
  have hApos : 0 < A := by
    dsimp [A]
    exact Real.log_pos hbase
  have hUone : 1 ≤ U := by
    dsimp [U, A]
    have hA0 : 0 ≤ Real.log (R * (2 : ℝ) ^ j) := hApos.le
    linarith
  have hUroot : 1 ≤ Real.sqrt U := by
    rw [Real.one_le_sqrt]
    exact hUone
  have hlog (i : ℕ) :
      Real.log (R * (2 : ℝ) ^ (j + i)) = A + (i : ℝ) * Real.log 2 := by
    dsimp [A]
    have hpow : (2 : ℝ) ^ (j + i) = (2 : ℝ) ^ j * (2 : ℝ) ^ i := by
      rw [pow_add]
    rw [hpow, ← mul_assoc, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have hlog2nonneg : 0 ≤ Real.log 2 := hlog2.le
  have hpoint (i : ℕ) :
      Real.rpow 2 (-(i : ℝ) / 2) *
          Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) +
            Real.rpow 2 ((i : ℝ) / 2) * t) ≤
        major i * Real.sqrt U := by
    have hroot :
        Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) +
            Real.rpow 2 ((i : ℝ) / 2) * t) ≤
          Real.sqrt A + ((i : ℝ) + 1) * a * Real.sqrt U + s ^ i * Real.sqrt U := by
      rw [hlog i]
      have hB : 0 ≤ (i : ℝ) * Real.log 2 := mul_nonneg (by positivity) hlog2nonneg
      have hD : 0 ≤ Real.rpow 2 ((i : ℝ) / 2) * t :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)
      have hsplit := sqrt_add_le_sqrt_add_sqrt (A + (i : ℝ) * Real.log 2)
        (Real.rpow 2 ((i : ℝ) / 2) * t) (by positivity) hD
      have hsplitA := sqrt_add_le_sqrt_add_sqrt A ((i : ℝ) * Real.log 2) hApos.le hB
      have hBroot :
          Real.sqrt ((i : ℝ) * Real.log 2) ≤ ((i : ℝ) + 1) * a := by
        calc
          Real.sqrt ((i : ℝ) * Real.log 2) = Real.sqrt (i : ℝ) * a := by
            dsimp [a]
            exact Real.sqrt_mul (by positivity) _
          _ ≤ ((i : ℝ) + 1) * a :=
            mul_le_mul_of_nonneg_right (sqrt_nat_le_succ i) ha
      have hBscaled :
          Real.sqrt ((i : ℝ) * Real.log 2) ≤ ((i : ℝ) + 1) * a * Real.sqrt U := by
        calc
          Real.sqrt ((i : ℝ) * Real.log 2) ≤ ((i : ℝ) + 1) * a := hBroot
          _ ≤ ((i : ℝ) + 1) * a * Real.sqrt U := by
            have hcoef : 0 ≤ ((i : ℝ) + 1) * a := by positivity
            have h := mul_le_mul_of_nonneg_left hUroot hcoef
            simpa using h
      have hCroot :
          Real.sqrt (Real.rpow 2 ((i : ℝ) / 2) * t) ≤
            s ^ i * Real.sqrt U := by
        have hrootpow :
            Real.sqrt (Real.rpow 2 ((i : ℝ) / 2)) = Real.rpow 2 ((i : ℝ) / 4) := by
          rw [Real.sqrt_eq_rpow]
          change ((2 : ℝ) ^ ((i : ℝ) / 2)) ^ (1 / 2 : ℝ) =
            (2 : ℝ) ^ ((i : ℝ) / 4)
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          ring
        calc
          Real.sqrt (Real.rpow 2 ((i : ℝ) / 2) * t) =
              Real.sqrt (Real.rpow 2 ((i : ℝ) / 2)) * Real.sqrt t := by
            exact Real.sqrt_mul (Real.rpow_nonneg (by norm_num) _) _
          _ = Real.rpow 2 ((i : ℝ) / 4) * Real.sqrt t := by rw [hrootpow]
          _ = s ^ i * Real.sqrt t := by rw [hquarter]
          _ ≤ s ^ i * Real.sqrt U := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hspos.le _)
            apply Real.sqrt_le_sqrt
            dsimp [U]
            linarith
      calc
        _ ≤ Real.sqrt (A + (i : ℝ) * Real.log 2) +
              Real.sqrt (Real.rpow 2 ((i : ℝ) / 2) * t) := hsplit
        _ ≤ Real.sqrt A + Real.sqrt ((i : ℝ) * Real.log 2) +
              Real.sqrt (Real.rpow 2 ((i : ℝ) / 2) * t) := by
          gcongr
        _ ≤ Real.sqrt A + ((i : ℝ) + 1) * a * Real.sqrt U +
              s ^ i * Real.sqrt U := by
          calc
            _ ≤ Real.sqrt A + ((i : ℝ) + 1) * a * Real.sqrt U +
                Real.sqrt (Real.rpow 2 ((i : ℝ) / 2) * t) :=
              add_le_add (add_le_add le_rfl hBscaled) le_rfl
            _ ≤ Real.sqrt A + ((i : ℝ) + 1) * a * Real.sqrt U +
                s ^ i * Real.sqrt U := add_le_add le_rfl hCroot
        _ ≤ Real.sqrt A + ((i : ℝ) + 1) * a * Real.sqrt U +
              s ^ i * Real.sqrt U := le_rfl
    have hAroot : Real.sqrt A ≤ Real.sqrt U := by
      apply Real.sqrt_le_sqrt
      dsimp [U]
      linarith
    have hweighted :
        q ^ i * (Real.sqrt A + ((i : ℝ) + 1) * a * Real.sqrt U +
          s ^ i * Real.sqrt U) ≤ major i * Real.sqrt U := by
      have hmulpow : q ^ i * s ^ i = r ^ i := by
        calc
          q ^ i * s ^ i = (q * s) ^ i := by rw [← mul_pow]
          _ = r ^ i := by rw [hratio]
      dsimp [major]
      calc
        q ^ i * (Real.sqrt A + ((i : ℝ) + 1) * a * Real.sqrt U + s ^ i * Real.sqrt U) =
          q ^ i * Real.sqrt A + q ^ i * (((i : ℝ) + 1) * a * Real.sqrt U) +
            r ^ i * Real.sqrt U := by
            rw [mul_add, mul_add, ← mul_assoc (q ^ i) (s ^ i) (Real.sqrt U), hmulpow]
        _ ≤ q ^ i * Real.sqrt U + q ^ i * (((i : ℝ) + 1) * a * Real.sqrt U) +
              r ^ i * Real.sqrt U := by
            gcongr
        _ = ((1 + a) * q ^ i + a * ((i : ℝ) * q ^ i) + r ^ i) * Real.sqrt U := by
            ring_nf
    calc
      _ = q ^ i * Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) +
            Real.rpow 2 ((i : ℝ) / 2) * t) := by rw [hweight]
      _ ≤ q ^ i * (Real.sqrt A + ((i : ℝ) + 1) * a * Real.sqrt U +
            s ^ i * Real.sqrt U) := by
        exact mul_le_mul_of_nonneg_left hroot (by positivity)
      _ ≤ major i * Real.sqrt U := hweighted
  let term : ℕ → ℝ := fun i ↦ Real.rpow 2 (-(i : ℝ) / 2) *
    Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) + Real.rpow 2 ((i : ℝ) / 2) * t)
  let scaled : ℕ → ℝ := fun i ↦ major i * Real.sqrt U
  have hscaled : Summable scaled := hmajorScaled U
  have htermNonneg : ∀ i, 0 ≤ term i := by
    intro i
    dsimp [term]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  have hterms : Summable term := hscaled.of_nonneg_of_le htermNonneg (by
    intro i
    simpa only [term, scaled] using hpoint i)
  have hsum : (∑' i : ℕ, term i) ≤ (∑' i : ℕ, major i) * Real.sqrt U := by
    calc
      (∑' i : ℕ, term i) ≤ ∑' i : ℕ, scaled i := hterms.tsum_le_tsum (by
        intro i
        simpa only [term, scaled] using hpoint i) hscaled
      _ = (∑' i : ℕ, major i) * Real.sqrt U := hmajor.tsum_mul_right _
  have hCbound : (∑' i : ℕ, major i) ≤ 1 + |∑' i : ℕ, major i| := by
    exact (le_abs_self _).trans (le_add_of_nonneg_left (by norm_num))
  refine ⟨hterms, ?_⟩
  calc
    (∑' i : ℕ, term i) ≤ (∑' i : ℕ, major i) * Real.sqrt U := hsum
    _ ≤ (1 + |∑' i : ℕ, major i|) * Real.sqrt U :=
      mul_le_mul_of_nonneg_right hCbound (Real.sqrt_nonneg _)

/-- An exponential dyadic series bound used to assemble the high-frequency tail. -/
theorem dyadic_exp_sqrt_sum_le :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      Summable (fun i : ℕ ↦ Real.exp (-(c * Real.rpow 2 ((i : ℝ) / 2) * t))) ∧
      (∑' i : ℕ,
        Real.exp (-(c * Real.rpow 2 ((i : ℝ) / 2) * t)))
        ≤ C * Real.exp (-c * t) := by
  intro c hc
  let r : ℝ := Real.exp (-(c / 4))
  let C : ℝ := 1 + |∑' i : ℕ, r ^ i|
  have hrpos : 0 < r := Real.exp_pos _
  have hrlt : r < 1 := by
    dsimp [r]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hrsum : Summable (fun i : ℕ ↦ r ^ i) :=
    summable_geometric_of_lt_one (by positivity) hrlt
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro t ht
    have hpoint (i : ℕ) :
        Real.exp (-(c * Real.rpow 2 ((i : ℝ) / 2) * t)) ≤
          Real.exp (-c * t) * r ^ i := by
      have hbase : t + (i : ℝ) / 4 ≤ Real.rpow 2 ((i : ℝ) / 2) * t := by
        have hi : 0 ≤ (i : ℝ) / 4 := by positivity
        have hprod : t + (i : ℝ) / 4 ≤ (1 + (i : ℝ) / 4) * t := by
          nlinarith [mul_nonneg hi (sub_nonneg.mpr ht)]
        exact hprod.trans (mul_le_mul_of_nonneg_right
          (one_add_nat_div_four_le_rpow i) (by linarith))
      have hscaled : c * t + c * ((i : ℝ) / 4) ≤
          c * (Real.rpow 2 ((i : ℝ) / 2) * t) := by
        calc
          c * t + c * ((i : ℝ) / 4) = c * (t + (i : ℝ) / 4) := by ring
          _ ≤ c * (Real.rpow 2 ((i : ℝ) / 2) * t) :=
            mul_le_mul_of_nonneg_left hbase hc.le
      have hexp :
          Real.exp (-(c * Real.rpow 2 ((i : ℝ) / 2) * t)) ≤
            Real.exp (-(c * t + c * ((i : ℝ) / 4))) := by
        apply Real.exp_le_exp.mpr
        simpa [mul_assoc] using neg_le_neg hscaled
      calc
        _ ≤ Real.exp (-(c * t + c * ((i : ℝ) / 4))) := hexp
        _ = Real.exp (-c * t) * r ^ i := by
          dsimp [r]
          rw [← Real.exp_nat_mul, ← Real.exp_add]
          congr 1
          ring_nf
    let term : ℕ → ℝ := fun i ↦ Real.exp (-(c * Real.rpow 2 ((i : ℝ) / 2) * t))
    let major : ℕ → ℝ := fun i ↦ Real.exp (-c * t) * r ^ i
    have hmajor : Summable major := by
      dsimp [major]
      exact hrsum.mul_left _
    have htermNonneg : ∀ i, 0 ≤ term i := by
      intro i
      dsimp [term]
      positivity
    have hterms : Summable term := hmajor.of_nonneg_of_le htermNonneg (by
      intro i
      simpa only [term, major] using hpoint i)
    have hsum : (∑' i : ℕ, term i) ≤ Real.exp (-c * t) * ∑' i : ℕ, r ^ i := by
      calc
        (∑' i : ℕ, term i) ≤ ∑' i : ℕ, major i := hterms.tsum_le_tsum (by
          intro i
          simpa only [term, major] using hpoint i) hmajor
        _ = Real.exp (-c * t) * ∑' i : ℕ, r ^ i := by
          exact hrsum.tsum_mul_left _
    have hCbound : (∑' i : ℕ, r ^ i) ≤ C := by
      dsimp [C]
      exact (le_abs_self _).trans (le_add_of_nonneg_left (by norm_num))
    refine ⟨hterms, ?_⟩
    calc
      (∑' i : ℕ, term i) ≤ Real.exp (-c * t) * ∑' i : ℕ, r ^ i := hsum
      _ ≤ C * Real.exp (-c * t) := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hCbound (Real.exp_nonneg _)

/-- The square-root logarithmic dyadic series bound in `ℝ≥0∞`. -/
theorem dyadic_log_sqrt_sum_le_ennreal :
    ∃ C : ℝ, 0 < C ∧
      ∀ R : ℝ, 10 ≤ R → ∀ j : ℕ, ∀ t : ℝ, 1 ≤ t →
        (∑' i : ℕ, ENNReal.ofReal (
          Real.rpow 2 (-(i : ℝ) / 2) *
            Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) +
              Real.rpow 2 ((i : ℝ) / 2) * t)))
          ≤ ENNReal.ofReal (C * Real.sqrt (Real.log (R * (2 : ℝ) ^ j) + t)) := by
  obtain ⟨C, hC, hbound⟩ := dyadic_log_sqrt_sum_le
  refine ⟨C, hC, ?_⟩
  intro R hR j t ht
  obtain ⟨hsum, hle⟩ := hbound R hR j t ht
  let f : ℕ → ℝ := fun i ↦ Real.rpow 2 (-(i : ℝ) / 2) *
    Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) + Real.rpow 2 ((i : ℝ) / 2) * t)
  have hf_nonneg : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f]
    exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)
  change (∑' i : ℕ, ENNReal.ofReal (f i)) ≤
    ENNReal.ofReal (C * Real.sqrt (Real.log (R * (2 : ℝ) ^ j) + t))
  calc
    (∑' i : ℕ, ENNReal.ofReal (f i)) = ENNReal.ofReal (∑' i : ℕ, f i) :=
      (ENNReal.ofReal_tsum_of_nonneg hf_nonneg hsum).symm
    _ ≤ ENNReal.ofReal (C * Real.sqrt (Real.log (R * (2 : ℝ) ^ j) + t)) :=
      ENNReal.ofReal_le_ofReal hle

/-- The exponential dyadic series bound in `ℝ≥0∞`. -/
theorem dyadic_exp_sqrt_sum_le_ennreal :
    ∀ c : ℝ, 0 < c → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      (∑' i : ℕ, ENNReal.ofReal (
        Real.exp (-(c * Real.rpow 2 ((i : ℝ) / 2) * t))))
        ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := by
  intro c hc
  obtain ⟨C, hC, hbound⟩ := dyadic_exp_sqrt_sum_le c hc
  refine ⟨C, hC, ?_⟩
  intro t ht
  obtain ⟨hsum, hle⟩ := hbound t ht
  let f : ℕ → ℝ := fun i ↦ Real.exp (-(c * Real.rpow 2 ((i : ℝ) / 2) * t))
  have hf_nonneg : ∀ i, 0 ≤ f i := by
    intro i
    dsimp [f]
    exact Real.exp_nonneg _
  change (∑' i : ℕ, ENNReal.ofReal (f i)) ≤ ENNReal.ofReal (C * Real.exp (-c * t))
  calc
    (∑' i : ℕ, ENNReal.ofReal (f i)) = ENNReal.ofReal (∑' i : ℕ, f i) :=
      (ENNReal.ofReal_tsum_of_nonneg hf_nonneg hsum).symm
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := ENNReal.ofReal_le_ofReal hle

/-! ## Grid reduction and dyadic assembly -/

/-- The tail of one dyadic Littlewood--Paley block under the Gibbs measure: (3.13),
the tail for one frequency in the proof of Lemma 3.8 (`measure:lem-Gaussian`, source
lines 812–853), for every `t > 0`.
The proof reduces the local supremum to a fine grid, applies the exponential moment at
each grid point, and controls the grid approximation error by the weighted `L¹` tail. -/
theorem gibbs_lpBlock_tail (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ L : ℝ, 10 ≤ L → ∀ j : ℕ, ∀ R : ℝ, 10 ≤ R → ∀ t : ℝ, 0 < t →
      gibbs p L {φ | ENNReal.ofReal (C * (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.log (R * 2 ^ j) + t) ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-R) R) (lpBlock j φ)} ≤
        ENNReal.ofReal (C * Real.exp (-c * t)) := by
  classical
  obtain ⟨cm, Cm, hcm, hCm, hmoment⟩ := lintegral_exp_lpBlock_gibbs_le
  obtain ⟨Cgrid, hCgrid, hgrid⟩ := holderNorm_lpBlock_le_grid 10 (by norm_num)
  obtain ⟨Cw, cw, hCw, hcw, hweighted⟩ := gibbs_weightedL1_tail p hp
  let C₀ : ℝ := Cm + Cw + 2
  let C₁ : ℝ := 2 * Real.rpow cm (-(1 / 2 : ℝ)) * Real.sqrt 23 + 1
  let C₂ : ℝ := 2 * Cgrid * Cw + 2
  let C : ℝ := max (max (max C₀ C₁) C₂) (Real.exp 1)
  let c : ℝ := min 1 cw
  have hC₀C : C₀ ≤ C := by
    dsimp [C]
    exact le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC₁C : C₁ ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))
  have hC₂C : C₂ ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_max_left _ _)
  have hCexpC : Real.exp 1 ≤ C := by dsimp [C]; exact le_max_right _ _
  have hCmom : Cm + Cw ≤ C := by
    have h : Cm + Cw ≤ C₀ := by dsimp [C₀]; linarith
    exact h.trans hC₀C
  have hCpos : 0 < C := lt_of_lt_of_le (Real.exp_pos 1) hCexpC
  have hcpos : 0 < c := by dsimp [c]; exact lt_min (by norm_num) hcw
  have hcle1 : c ≤ 1 := by dsimp [c]; exact min_le_left _ _
  have hclew : c ≤ cw := by dsimp [c]; exact min_le_right _ _
  refine ⟨C, c, hCpos, hcpos, ?_⟩
  intro L hL j R hR t ht
  have hLpos : 0 < L := by linarith
  rcases gibbs_characterization p L hp hLpos with ⟨hprob, _⟩
  have : IsProbabilityMeasure (gibbs p L) := hprob
  by_cases ht1 : 1 ≤ t
  · let N : ℝ := (2 : ℝ) ^ j
    let T : ℝ := R * N
    let K : ℕ := Nat.floor (2 * R * T ^ 20) + 1
    let δ : ℝ := 2 * R / (K : ℝ)
    let point : Fin (K + 1) → ℝ := fun i => -R + δ * (i.val : ℝ)
    let Λ : Finset ℝ := Finset.image point Finset.univ
    let β : ℝ := cm * N
    let target : ℝ := C * N ^ (-(1 / 2 : ℝ)) *
      (Real.log T + t) ^ (1 / 2 : ℝ)
    let a : ℝ := target / 2
    let κ : ℝ := Cgrid * T ^ (-(10 : ℝ))
    let W : ℝ := Cw * t ^ (1 / (p + 1 : ℝ))
    have hN : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
    have hNpos : 0 < N := by linarith
    have hRpos : 0 < R := by linarith
    have hTgeR : R ≤ T := by
      dsimp [T]
      calc
        R = R * 1 := by ring
        _ ≤ R * N := mul_le_mul_of_nonneg_left hN (by linarith)
    have hT : 10 ≤ T := hR.trans hTgeR
    have hTone : 1 ≤ T := by linarith
    have hTpos : 0 < T := by linarith
    have hNleT : N ≤ T := by
      dsimp [T]
      calc
        N = 1 * N := by ring
        _ ≤ R * N := mul_le_mul_of_nonneg_right (by linarith [hR]) hNpos.le
    have hfloorlt : 2 * R * T ^ 20 < (Nat.floor (2 * R * T ^ 20) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hKlower : 2 * R * T ^ 20 ≤ (K : ℝ) := by
      dsimp [K]
      push_cast
      exact hfloorlt.le
    have hKpos : 0 < (K : ℝ) := by
      have hpow : 1 ≤ T ^ 20 := one_le_pow₀ (by linarith [hTone])
      have hbig : 1 < 2 * R * T ^ 20 := by
        have h := mul_le_mul_of_nonneg_left hpow (by linarith only [hR] : (0 : ℝ) ≤ 2 * R)
        linarith only [h, hR]
      linarith
    have hKupper : (K : ℝ) + 1 ≤ 4 * T ^ 21 := by
      have hfloorle : (Nat.floor (2 * R * T ^ 20) : ℝ) ≤ 2 * R * T ^ 20 :=
        Nat.floor_le (by positivity)
      have hmain : 2 * R * T ^ 20 ≤ 2 * T ^ 21 := by
        calc
          2 * R * T ^ 20 ≤ 2 * T * T ^ 20 := by
            exact mul_le_mul_of_nonneg_right (by linarith only [hTgeR]) (by positivity)
          _ = 2 * T ^ 21 := by rw [pow_succ]; ring
      have hpowone : 1 ≤ T ^ 21 := one_le_pow₀ (by linarith [hTone])
      dsimp [K]
      push_cast
      linarith
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hδK : δ * (K : ℝ) = 2 * R := by
      dsimp [δ]
      field_simp
    have hTpow : T ^ (-(20 : ℝ)) = (T ^ 20)⁻¹ := by
      calc
        T ^ (-(20 : ℝ)) = (T ^ (20 : ℝ))⁻¹ := Real.rpow_neg hTpos.le 20
        _ = (T ^ 20)⁻¹ := congrArg Inv.inv (Real.rpow_natCast T 20)
    have hδmesh : δ ≤ T ^ (-(20 : ℝ)) := by
      rw [hTpow]
      apply (div_le_iff₀ hKpos).2
      field_simp
      linarith only [hKlower]
    have hΛsubset : (↑Λ : Set ℝ) ⊆ Set.Icc (-R) R := by
      intro y hy
      rcases (by simpa [Λ] using hy) with ⟨i, hiy⟩
      subst y
      have hi : (i.val : ℝ) ≤ K := by
        exact_mod_cast (Nat.le_of_lt_succ i.isLt)
      have hleft : -R ≤ point i := by
        dsimp [point]
        have : 0 ≤ δ * (i.val : ℝ) := mul_nonneg hδpos.le (by positivity)
        linarith
      have hright : point i ≤ R := by
        dsimp [point]
        have hmul : δ * (i.val : ℝ) ≤ δ * K :=
          mul_le_mul_of_nonneg_left hi hδpos.le
        rw [hδK] at hmul
        linarith
      exact ⟨hleft, hright⟩
    have hΛcover : ∀ x ∈ Set.Icc (-R) R, ∃ y ∈ Λ, |x - y| ≤ T ^ (-(20 : ℝ)) := by
      intro x hx
      let u : ℝ := (x + R) / δ
      let n : ℕ := Nat.floor u
      have hu0 : 0 ≤ u := by
        dsimp [u]
        exact div_nonneg (by linarith [hx.1]) hδpos.le
      have huK : u ≤ K := by
        dsimp [u]
        apply (div_le_iff₀ hδpos).2
        rw [mul_comm, hδK]
        linarith [hx.2]
      have hnfloor : (n : ℝ) ≤ u := by
        dsimp [n]
        exact Nat.floor_le hu0
      have hnK : n ≤ K := by
        exact_mod_cast hnfloor.trans huK
      have hnlt : u < (n : ℝ) + 1 := by
        dsimp [n]
        exact Nat.lt_floor_add_one u
      have hxi : x = -R + δ * u := by
        dsimp [u]
        field_simp
        ring
      let i : Fin (K + 1) := ⟨n, by omega⟩
      refine ⟨point i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      have hdiff : x - point i = δ * (u - n) := by
        rw [hxi]
        dsimp [point, i]
        ring
      have hnonneg : 0 ≤ u - (n : ℝ) := by linarith
      have hltone : u - (n : ℝ) < 1 := by linarith
      rw [hdiff, abs_of_nonneg (mul_nonneg hδpos.le hnonneg)]
      calc
        δ * (u - (n : ℝ)) ≤ δ * 1 := mul_le_mul_of_nonneg_left hltone.le hδpos.le
        _ = δ := by ring
        _ ≤ T ^ (-(20 : ℝ)) := hδmesh
    have hβpos : 0 < β := by dsimp [β]; positivity
    have hβrpow : β ^ (-(1 / 2 : ℝ)) = cm ^ (-(1 / 2 : ℝ)) * N ^ (-(1 / 2 : ℝ)) := by
      dsimp [β]
      rw [Real.mul_rpow hcm.le hNpos.le]
    let X : Fin (K + 1) → C(ℝ, ℂ) → ℝ := fun i φ => ‖lpBlock j φ (point i)‖
    have hX : ∀ s : ℝ, 0 ≤ s → ∀ i : Fin (K + 1),
        gibbs p L {φ | β ^ (-(1 / 2 : ℝ)) * (0 + s) ^ (1 / 2 : ℝ) ≤ |X i φ|} ≤
          ENNReal.ofReal (Cm * Real.exp (-1 * s)) := by
      intro s hs i
      let F : C(ℝ, ℂ) → ℝ≥0∞ := fun ψ =>
        ENNReal.ofReal (Real.exp (cm * N * ‖lpBlock j ψ (point i)‖ ^ 2))
      have hnorm : Measurable (fun ψ : C(ℝ, ℂ) => ‖lpBlock j ψ (point i)‖ ^ 2) :=
        (measurable_lpBlock_apply j (point i)).norm.pow_const 2
      have hFmeas : Measurable F := by
        exact ENNReal.continuous_ofReal.measurable.comp
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul hnorm))
      have hβsq : (β ^ (-(1 / 2 : ℝ))) ^ 2 = β⁻¹ := by
        calc
          (β ^ (-(1 / 2 : ℝ))) ^ 2 = (β ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) :=
            (Real.rpow_natCast _ _).symm
          _ = β ^ ((-(1 / 2 : ℝ)) * 2) := by rw [← Real.rpow_mul hβpos.le]
          _ = β⁻¹ := by
            rw [show (-(1 / 2 : ℝ)) * 2 = -1 by ring,
              Real.rpow_neg hβpos.le, Real.rpow_one]
      have hlevel (φ : C(ℝ, ℂ))
          (hφ : β ^ (-(1 / 2 : ℝ)) * Real.sqrt s ≤ ‖lpBlock j φ (point i)‖) :
          ENNReal.ofReal (Real.exp s) ≤ F φ := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hsq : (β ^ (-(1 / 2 : ℝ)) * Real.sqrt s) ^ 2 ≤
            ‖lpBlock j φ (point i)‖ ^ 2 :=
          (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hφ
        have hsq' : s / β ≤ ‖lpBlock j φ (point i)‖ ^ 2 := by
          have hleft : (β ^ (-(1 / 2 : ℝ)) * Real.sqrt s) ^ 2 = s / β := by
            rw [mul_pow, hβsq, Real.sq_sqrt hs]
            simp [div_eq_mul_inv, mul_comm]
          simpa only [hleft] using hsq
        have hsle : s ≤ β * ‖lpBlock j φ (point i)‖ ^ 2 := by
          simpa only [mul_comm] using (div_le_iff₀ hβpos).mp hsq'
        simpa [β, mul_assoc] using hsle
      have hεpos : ENNReal.ofReal (Real.exp s) ≠ 0 := by positivity
      have hεtop : ENNReal.ofReal (Real.exp s) ≠ ∞ := ENNReal.ofReal_ne_top
      have hmarkov := meas_ge_le_lintegral_div (μ := gibbs p L)
        hFmeas.aemeasurable hεpos hεtop
      have hmom := hmoment p hp L hL j (point i)
      have hsubset :
          {φ : C(ℝ, ℂ) | β ^ (-(1 / 2 : ℝ)) * (0 + s) ^ (1 / 2 : ℝ) ≤ |X i φ|} ⊆
            {φ | ENNReal.ofReal (Real.exp s) ≤ F φ} := by
        intro φ hφ
        change β ^ (-(1 / 2 : ℝ)) * (0 + s) ^ (1 / 2 : ℝ) ≤ |X i φ| at hφ
        have hφ' : β ^ (-(1 / 2 : ℝ)) * Real.sqrt s ≤ ‖lpBlock j φ (point i)‖ := by
          simpa only [X, zero_add, Real.sqrt_eq_rpow, abs_of_nonneg (norm_nonneg _)] using hφ
        exact hlevel φ hφ'
      calc
        gibbs p L {φ | β ^ (-(1 / 2 : ℝ)) * (0 + s) ^ (1 / 2 : ℝ) ≤ |X i φ|} ≤
            gibbs p L {φ | ENNReal.ofReal (Real.exp s) ≤ F φ} := measure_mono hsubset
        _ ≤ (∫⁻ φ, F φ ∂gibbs p L) / ENNReal.ofReal (Real.exp s) := hmarkov
        _ ≤ ENNReal.ofReal Cm / ENNReal.ofReal (Real.exp s) := by gcongr
        _ = ENNReal.ofReal (Cm * Real.exp (-s)) := by
          rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos s)]
          congr 1
          rw [div_eq_mul_inv, ← Real.exp_neg]
        _ = ENNReal.ofReal (Cm * Real.exp (-1 * s)) := by
          rw [show -s = -1 * s by ring]
    have hXmax : ∀ s : ℝ, 0 ≤ s → ∀ i : Fin (K + 1),
        gibbs p L {φ | β ^ (-1 / 2 : ℝ) * (0 + s) ^ (1 / 2 : ℝ) ≤ |X i φ|} ≤
          ENNReal.ofReal (Cm * Real.exp (-1 * s)) := by
      intro s hs i
      simpa only [neg_div, zero_add] using hX s hs i
    have hmax := maximum_tail_estimate (gibbs p L) X 0 Cm β 1 2
      (by norm_num) hCm hβpos (by norm_num) (by norm_num) hXmax
    have hcardbound : (Fintype.card (Fin (K + 1)) : ℝ) ≤ 4 * T ^ 21 := by
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using hKupper
    have hcardpos : (0 : ℝ) < Fintype.card (Fin (K + 1)) := by
      simp only [Fintype.card_fin]
      exact_mod_cast (Nat.succ_pos K)
    have hlogTpos : 0 < Real.log T := Real.log_pos (by linarith [hT])
    have hlogcard : Real.log (Fintype.card (Fin (K + 1)) : ℝ) ≤ 23 * Real.log T := by
      calc
        Real.log (Fintype.card (Fin (K + 1)) : ℝ) ≤ Real.log (4 * T ^ 21) :=
          Real.log_le_log hcardpos hcardbound
        _ = Real.log 4 + 21 * Real.log T := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
          norm_num
        _ ≤ 23 * Real.log T := by
          have hlog4 : Real.log 4 ≤ Real.log T :=
            Real.log_le_log (by norm_num) (by linarith [hT])
          linarith only [hlog4, hlogTpos]
    have hargbound : Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t ≤
        23 * (Real.log T + t) := by
      have hcardone : (1 : ℝ) ≤ Fintype.card (Fin (K + 1)) := by
        exact_mod_cast (show 1 ≤ Fintype.card (Fin (K + 1)) by simp)
      have hlogcard0 : 0 ≤ Real.log (Fintype.card (Fin (K + 1)) : ℝ) :=
        Real.log_nonneg hcardone
      linarith only [hlogcard, ht]
    have hrootbound :
        Real.sqrt (Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t) ≤
          Real.sqrt 23 * Real.sqrt (Real.log T + t) := by
      calc
        _ ≤ Real.sqrt (23 * (Real.log T + t)) := Real.sqrt_le_sqrt hargbound
        _ = Real.sqrt 23 * Real.sqrt (Real.log T + t) :=
          Real.sqrt_mul (by norm_num : 0 ≤ (23 : ℝ)) (Real.log T + t)
    have hmaxThreshold :
        β ^ (-(1 / 2 : ℝ)) *
            (Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t) ^ (1 / 2 : ℝ) ≤ a := by
      have hfactor : Real.rpow cm (-(1 / 2 : ℝ)) * Real.sqrt 23 ≤ C / 2 := by
        have hterm : 2 * (Real.rpow cm (-(1 / 2 : ℝ)) * Real.sqrt 23) ≤ C := by
          calc
            2 * (Real.rpow cm (-(1 / 2 : ℝ)) * Real.sqrt 23) ≤
                2 * (Real.rpow cm (-(1 / 2 : ℝ)) * Real.sqrt 23) + 1 := by linarith
            _ ≤ C := by simpa [C₁, mul_assoc] using hC₁C
        nlinarith only [hterm]
      rw [hβrpow, ← Real.sqrt_eq_rpow (Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t)]
      have hrootscaled : Real.rpow cm (-(1 / 2 : ℝ)) *
          Real.sqrt (Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t) ≤
            C * Real.sqrt (Real.log T + t) / 2 := by
        calc
          _ ≤ Real.rpow cm (-(1 / 2 : ℝ)) *
              (Real.sqrt 23 * Real.sqrt (Real.log T + t)) :=
            mul_le_mul_of_nonneg_left hrootbound (Real.rpow_nonneg (by positivity) _)
          _ ≤ C / 2 * Real.sqrt (Real.log T + t) := by
            calc
              _ = (Real.rpow cm (-(1 / 2 : ℝ)) * Real.sqrt 23) *
                    Real.sqrt (Real.log T + t) := by ac_rfl
              _ ≤ (C / 2) * Real.sqrt (Real.log T + t) :=
                mul_le_mul_of_nonneg_right hfactor (Real.sqrt_nonneg _)
          _ = C * Real.sqrt (Real.log T + t) / 2 := by ring
      have hsqrtT : Real.sqrt (Real.log T + t) =
          (Real.log T + t) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      calc
        Real.rpow cm (-(1 / 2 : ℝ)) * N ^ (-(1 / 2 : ℝ)) *
            Real.sqrt (Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t) =
            N ^ (-(1 / 2 : ℝ)) * (Real.rpow cm (-(1 / 2 : ℝ)) *
              Real.sqrt (Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t)) := by ac_rfl
        _ ≤ N ^ (-(1 / 2 : ℝ)) *
            (C * Real.sqrt (Real.log T + t) / 2) :=
          mul_le_mul_of_nonneg_left hrootscaled (Real.rpow_nonneg hNpos.le _)
        _ = a := by
          dsimp [a, target]
          rw [hsqrtT]
          ring
    let Bgrid : Set C(ℝ, ℂ) := {φ : C(ℝ, ℂ) | β ^ (-(1 / 2 : ℝ)) *
      (Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t) ^ (1 / 2 : ℝ) ≤
        ⨆ i : Fin (K + 1), |X i φ|}
    let Berr : Set C(ℝ, ℂ) := {φ : C(ℝ, ℂ) | ENNReal.ofReal a ≤ ENNReal.ofReal κ * weightedL1 10 φ}
    have hκpos : 0 < κ := by dsimp [κ]; positivity
    have hexpP : 1 / (p + 1 : ℝ) ≤ 1 / 2 := by
      have hp2 : 2 ≤ p + 1 := by linarith only [hp]
      exact one_div_le_one_div_of_le (a := 2) (b := p + 1) (by norm_num) hp2
    have htPow : t ^ (1 / (p + 1 : ℝ)) ≤ t ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 hexpP
    have htRoot : t ^ (1 / 2 : ℝ) ≤ (Real.log T + t) ^ (1 / 2 : ℝ) := by
      have harg : t ≤ Real.log T + t := by
        linarith [hlogTpos]
      exact Real.rpow_le_rpow ht.le harg (by norm_num)
    have hκle : T ^ (-(10 : ℝ)) ≤ N ^ (-(1 / 2 : ℝ)) := by
      calc
        T ^ (-(10 : ℝ)) ≤ T ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hTone (by norm_num)
        _ ≤ N ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos hNpos hNleT (by norm_num)
    have hκW : κ * W < a := by
      have hcoef : Cgrid * Cw < C / 2 := by
        have hbase : C₂ ≤ C := hC₂C
        dsimp [C₂] at hbase
        nlinarith only [hbase]
      have hfactorpos : 0 < N ^ (-(1 / 2 : ℝ)) * (Real.log T + t) ^ (1 / 2 : ℝ) :=
        mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos (by positivity) _)
      have hle : κ * W ≤ Cgrid * Cw *
          (N ^ (-(1 / 2 : ℝ)) * (Real.log T + t) ^ (1 / 2 : ℝ)) := by
        have hprod : T ^ (-(10 : ℝ)) * t ^ (1 / (p + 1 : ℝ)) ≤
            N ^ (-(1 / 2 : ℝ)) * (Real.log T + t) ^ (1 / 2 : ℝ) := by
          calc
            T ^ (-(10 : ℝ)) * t ^ (1 / (p + 1 : ℝ)) ≤
                N ^ (-(1 / 2 : ℝ)) * t ^ (1 / (p + 1 : ℝ)) :=
              mul_le_mul_of_nonneg_right hκle (Real.rpow_nonneg (by positivity) _)
            _ ≤ N ^ (-(1 / 2 : ℝ)) * (Real.log T + t) ^ (1 / 2 : ℝ) :=
              mul_le_mul_of_nonneg_left (htPow.trans htRoot)
                (Real.rpow_nonneg hNpos.le _)
        calc
          κ * W = Cgrid * Cw *
              (T ^ (-(10 : ℝ)) * t ^ (1 / (p + 1 : ℝ))) := by
            dsimp [κ, W]
            ring
          _ ≤ Cgrid * Cw *
              (N ^ (-(1 / 2 : ℝ)) * (Real.log T + t) ^ (1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
      calc
        κ * W ≤ Cgrid * Cw *
            (N ^ (-(1 / 2 : ℝ)) * (Real.log T + t) ^ (1 / 2 : ℝ)) := hle
        _ < (C / 2) *
            (N ^ (-(1 / 2 : ℝ)) * (Real.log T + t) ^ (1 / 2 : ℝ)) :=
          mul_lt_mul_of_pos_right hcoef hfactorpos
        _ = a := by dsimp [a, target]; ring
    have hErrSub : Berr ⊆
        {φ : C(ℝ, ℂ) | ENNReal.ofReal W < weightedL1 10 φ} := by
      intro φ hφ
      by_contra hnot
      have hweight : weightedL1 10 φ ≤ ENNReal.ofReal W := le_of_not_gt hnot
      have hbound : ENNReal.ofReal κ * weightedL1 10 φ ≤ ENNReal.ofReal (κ * W) := by
        calc
          ENNReal.ofReal κ * weightedL1 10 φ ≤ ENNReal.ofReal κ * ENNReal.ofReal W :=
            by gcongr
          _ = ENNReal.ofReal (κ * W) := (ENNReal.ofReal_mul hκpos.le).symm
      have hstrict : ENNReal.ofReal (κ * W) < ENNReal.ofReal a :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hκW
      exact (not_lt_of_ge (le_trans hφ hbound)) hstrict
    have hsetsub :
        {φ : C(ℝ, ℂ) | ENNReal.ofReal target < holderNorm 0 (Set.Icc (-R) R) (lpBlock j φ)} ⊆
          Bgrid ∪ Berr := by
      intro φ hφ
      by_cases hG : φ ∈ Bgrid
      · exact Or.inl hG
      · right
        by_contra hE
        have hmaxlt : (⨆ i : Fin (K + 1), |X i φ|) <
            β ^ (-(1 / 2 : ℝ)) *
              (Real.log (Fintype.card (Fin (K + 1)) : ℝ) + t) ^ (1 / 2 : ℝ) :=
          lt_of_not_ge (by simpa [Bgrid] using hG)
        have hgridSup : (⨆ y ∈ Λ, ‖lpBlock j φ y‖ₑ) ≤
            ENNReal.ofReal (⨆ i : Fin (K + 1), |X i φ|) := by
          refine iSup_le fun y => iSup_le fun hy => ?_
          rcases (by simpa [Λ] using hy) with ⟨i, hiy⟩
          rw [← hiy, ← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          have hnorm : ‖lpBlock j (⇑φ) (point i)‖ = |X i φ| := by
            simp [X, abs_of_nonneg (norm_nonneg _)]
          calc
            ‖lpBlock j (⇑φ) (point i)‖ = |X i φ| := hnorm
            _ ≤ ⨆ k : Fin (K + 1), |X k φ| :=
              le_ciSup (Set.finite_range (fun k : Fin (K + 1) => |X k φ|)).bddAbove i
        have hgridLt : (⨆ y ∈ Λ, ‖lpBlock j φ y‖ₑ) < ENNReal.ofReal a := by
          exact hgridSup.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
            (hmaxlt.trans_le hmaxThreshold))
        have herrLt : ENNReal.ofReal κ * weightedL1 10 φ < ENNReal.ofReal a :=
          lt_of_not_ge (by simpa [Berr] using hE)
        have hcover : ∀ x ∈ Set.Icc (-R) R, ∃ y ∈ Λ,
            |x - y| ≤ (R * 2 ^ j) ^ ((-2 : ℝ) * 10) := by
          simpa only [T, N, show ((-2 : ℝ) * 10) = -20 by norm_num] using hΛcover
        have hgridφ := hgrid R hR j Λ hΛsubset hcover (⇑φ)
          φ.continuous.measurable.aestronglyMeasurable
        have hholder : holderNorm 0 (Set.Icc (-R) R) (lpBlock j φ) ≤
            (⨆ y ∈ Λ, ‖lpBlock j φ y‖ₑ) + ENNReal.ofReal κ * weightedL1 10 φ := by
          simpa [κ, T, N] using hgridφ
        have hsumle : (⨆ y ∈ Λ, ‖lpBlock j φ y‖ₑ) +
            ENNReal.ofReal κ * weightedL1 10 φ ≤ ENNReal.ofReal target := by
          calc
            _ ≤ ENNReal.ofReal a + ENNReal.ofReal a := add_le_add hgridLt.le herrLt.le
            _ = ENNReal.ofReal target := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              dsimp [a]
              ring
        exact (not_lt_of_ge hsumle) (lt_of_lt_of_le hφ hholder)
    have hmaxRaw := hmax t ht
    have hmaxTail : gibbs p L Bgrid ≤ ENNReal.ofReal (Cm * Real.exp (-t)) := by
      simpa only [Bgrid, neg_div, one_div, inv_one, one_mul, neg_one_mul, zero_add,
        Fintype.card_fin] using hmaxRaw
    have hErrRaw := hweighted L hL t (by linarith)
    have hErrTail : gibbs p L Berr ≤ ENNReal.ofReal (Cw * Real.exp (-cw * t)) := by
      calc
        gibbs p L Berr ≤ gibbs p L {φ | ENNReal.ofReal W < weightedL1 10 φ} :=
          measure_mono hErrSub
        _ ≤ ENNReal.ofReal (Cw * Real.exp (-cw * t)) := by
          simpa [Berr, W] using hErrRaw
    have hExp1 : Real.exp (-t) ≤ Real.exp (-c * t) := by
      apply Real.exp_le_exp.mpr
      have hct : c * t ≤ t := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcle1 ht.le
      linarith
    have hExpw : Real.exp (-cw * t) ≤ Real.exp (-c * t) := by
      apply Real.exp_le_exp.mpr
      have hct : c * t ≤ cw * t := by
        exact mul_le_mul_of_nonneg_right hclew ht.le
      linarith
    have hreal : Cm * Real.exp (-t) + Cw * Real.exp (-cw * t) ≤
        C * Real.exp (-c * t) := by
      calc
        Cm * Real.exp (-t) + Cw * Real.exp (-cw * t) ≤
            (Cm + Cw) * Real.exp (-c * t) := by
          calc
            _ ≤ Cm * Real.exp (-c * t) + Cw * Real.exp (-c * t) :=
              add_le_add
                (mul_le_mul_of_nonneg_left hExp1 hCm.le)
                (mul_le_mul_of_nonneg_left hExpw hCw.le)
            _ = (Cm + Cw) * Real.exp (-c * t) := by ring
        _ ≤ C * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_right (by linarith [hCmom]) (Real.exp_nonneg _)
    have hsumEnn : ENNReal.ofReal (Cm * Real.exp (-t)) +
        ENNReal.ofReal (Cw * Real.exp (-cw * t)) ≤
          ENNReal.ofReal (C * Real.exp (-c * t)) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal hreal
    calc
      gibbs p L {φ | ENNReal.ofReal target <
          holderNorm 0 (Set.Icc (-R) R) (lpBlock j φ)} ≤ gibbs p L (Bgrid ∪ Berr) :=
        measure_mono hsetsub
      _ ≤ gibbs p L Bgrid + gibbs p L Berr := measure_union_le _ _
      _ ≤ ENNReal.ofReal (Cm * Real.exp (-t)) +
            ENNReal.ofReal (Cw * Real.exp (-cw * t)) :=
          add_le_add hmaxTail hErrTail
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := hsumEnn
  · have htlt : t < 1 := lt_of_not_ge ht1
    have hct : c * t ≤ 1 := by
      calc
        c * t ≤ 1 * t := mul_le_mul_of_nonneg_right hcle1 ht.le
        _ = t := by ring
        _ ≤ 1 := htlt.le
    have hexp : Real.exp (-1) ≤ Real.exp (-c * t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlarge : 1 ≤ C * Real.exp (-c * t) := by
      calc
        1 = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ C * Real.exp (-1) :=
          mul_le_mul_of_nonneg_right hCexpC (Real.exp_nonneg _)
        _ ≤ C * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_left hexp hCpos.le
    calc
      gibbs p L {φ | ENNReal.ofReal (C * (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (R * 2 ^ j) + t) ^ (1 / 2 : ℝ)) <
        holderNorm 0 (Set.Icc (-R) R) (lpBlock j φ)} ≤ 1 := by
          calc
            _ ≤ gibbs p L Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := ENNReal.one_le_ofReal.mpr hlarge

/-- `measure:lem-Gaussian` (source lines 758–764) for dyadic `N = 2^j`: the high-frequency tail,
by summing the dyadic block tails on periodic samples. -/
theorem gibbs_highFreq_tail (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ L : ℝ, 10 ≤ L → ∀ j : ℕ, ∀ R : ℝ, 10 ≤ R → ∀ t : ℝ, 0 < t →
      gibbs p L {φ | ENNReal.ofReal (C * (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.log (R * 2 ^ j) + t) ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-R) R) (highFreq j φ)} ≤
        ENNReal.ofReal (C * Real.exp (-c * t)) := by
  classical
  obtain ⟨Cb, cb, hCb, hcb, hblock⟩ := gibbs_lpBlock_tail p hp
  obtain ⟨Clog, hClog, hlog⟩ := dyadic_log_sqrt_sum_le
  obtain ⟨Cexp, hCexp, hexp⟩ := dyadic_exp_sqrt_sum_le cb hcb
  let C : ℝ := max (Real.exp 1) (max (Cb * Clog) (Cb * Cexp))
  let c : ℝ := min 1 cb
  have hCexp1 : Real.exp 1 ≤ C := by dsimp [C]; exact le_max_left _ _
  have hCge1 : 1 ≤ C :=
    (Real.one_le_exp (by norm_num : 0 ≤ (1 : ℝ))).trans hCexp1
  have hCblog : Cb * Clog ≤ C := by
    dsimp [C]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  have hCbexp : Cb * Cexp ≤ C := by
    dsimp [C]
    exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le (by norm_num) hCge1
  have hcpos : 0 < c := by dsimp [c]; exact lt_min (by norm_num) hcb
  have hcle1 : c ≤ 1 := min_le_left _ _
  have hcleb : c ≤ cb := min_le_right _ _
  refine ⟨C, c, hCge1, hcpos, ?_⟩
  intro L hL j R hR t ht
  have hLpos : 0 < L := by linarith
  have hprob : IsProbabilityMeasure (gibbs p L) :=
    (gibbs_characterization p L hp hLpos).1
  by_cases ht1 : 1 ≤ t
  · let N : ℝ := (2 : ℝ) ^ j
    let U : ℝ := Real.log (R * N) + t
    let ai : ℕ → ℝ := fun i =>
      Real.rpow 2 (-(i : ℝ) / 2) *
        Real.sqrt (Real.log (R * (2 : ℝ) ^ (j + i)) +
          Real.rpow 2 ((i : ℝ) / 2) * t)
    obtain ⟨haiSummable, haiBound⟩ := hlog R hR j t ht1
    obtain ⟨hexpSummable, hexpBound⟩ := hexp t ht1
    have hscale (i : ℕ) :
        (2 ^ (j + i) : ℝ) ^ (-(1 / 2 : ℝ)) =
          N ^ (-(1 / 2 : ℝ)) * Real.rpow 2 (-(i : ℝ) / 2) := by
      have hpowi : ((2 : ℝ) ^ i) ^ (-(1 / 2 : ℝ)) = Real.rpow 2 (-(i : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      dsimp [N]
      rw [pow_add, Real.mul_rpow (by positivity) (by positivity), hpowi]
      rfl
    have hti (i : ℕ) : 1 ≤ Real.rpow 2 ((i : ℝ) / 2) * t := by
      have hpow : 1 ≤ Real.rpow 2 ((i : ℝ) / 2) := by
        calc
          1 = Real.rpow 2 0 := by simp
          _ ≤ Real.rpow 2 ((i : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by positivity)
      calc
        1 ≤ Real.rpow 2 ((i : ℝ) / 2) := hpow
        _ = Real.rpow 2 ((i : ℝ) / 2) * 1 := by ring
        _ ≤ Real.rpow 2 ((i : ℝ) / 2) * t :=
          mul_le_mul_of_nonneg_left ht1 (by positivity)
    let Ei : ℕ → Set C(ℝ, ℂ) := fun i =>
      {φ | ENNReal.ofReal (Cb * (2 ^ (j + i) : ℝ) ^ (-(1 / 2 : ℝ)) *
        (Real.log (R * 2 ^ (j + i)) + Real.rpow 2 ((i : ℝ) / 2) * t) ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-R) R) (lpBlock (j + i) φ)}
    have hthreshold (i : ℕ) :
        Cb * (2 ^ (j + i) : ℝ) ^ (-(1 / 2 : ℝ)) *
            (Real.log (R * 2 ^ (j + i)) + Real.rpow 2 ((i : ℝ) / 2) * t) ^
              (1 / 2 : ℝ) = Cb * N ^ (-(1 / 2 : ℝ)) * ai i := by
      rw [hscale i, ← Real.sqrt_eq_rpow
        (Real.log (R * 2 ^ (j + i)) + Real.rpow 2 ((i : ℝ) / 2) * t)]
      dsimp [ai]
      ring
    have hperiodicAE := ae_periodic_gibbs p L hp hLpos
    have hperiodicImplies : ∀ φ : C(ℝ, ℂ),
        Function.Periodic (⇑φ) (2 * Real.pi * L) →
          ENNReal.ofReal (C * N ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) <
            holderNorm 0 (Set.Icc (-R) R) (highFreq j φ) → φ ∈ ⋃ i, Ei i := by
      intro φ hperiodic hφ
      by_contra hnot
      have hnoti : ∀ i, φ ∉ Ei i := by
        intro i hi
        exact hnot (Set.mem_iUnion.mpr ⟨i, hi⟩)
      have hperiod : 0 < 2 * Real.pi * L := by positivity
      have hboundedRange : Bornology.IsBounded (Set.range (⇑φ)) :=
        Function.Periodic.isBounded_of_continuous hperiodic hperiod.ne' φ.continuous
      obtain ⟨B, hB⟩ :=
        (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hboundedRange
      have hbound (y : ℝ) : ‖(⇑φ) y‖ ≤ B := by
        have hy : φ y ∈ Set.range (⇑φ) := ⟨y, rfl⟩
        have hy' := hB hy
        simpa [Metric.mem_closedBall, dist_eq_norm] using hy'
      have hhigh := holderNorm_highFreq_le_tsum j (⇑φ) φ.continuous ⟨B, hbound⟩
        (Set.Icc (-R) R)
      have hblockBound (i : ℕ) :
          holderNorm 0 (Set.Icc (-R) R) (lpBlock (j + i) φ) ≤
            ENNReal.ofReal (Cb * N ^ (-(1 / 2 : ℝ)) * ai i) := by
        have hi : ¬ φ ∈ Ei i := hnoti i
        apply le_of_not_gt
        intro hlarge
        apply hi
        change ENNReal.ofReal
            (Cb * (2 ^ (j + i) : ℝ) ^ (-(1 / 2 : ℝ)) *
              (Real.log (R * 2 ^ (j + i)) + Real.rpow 2 ((i : ℝ) / 2) * t) ^
                (1 / 2 : ℝ)) < holderNorm 0 (Set.Icc (-R) R) (lpBlock (j + i) φ)
        rw [hthreshold i]
        exact hlarge
      have haiNonneg (i : ℕ) : 0 ≤ ai i := by
        dsimp [ai]
        positivity
      have hscaledSummable : Summable (fun i : ℕ => Cb * N ^ (-(1 / 2 : ℝ)) * ai i) :=
        haiSummable.mul_left _
      have hscaledNonneg (i : ℕ) : 0 ≤ Cb * N ^ (-(1 / 2 : ℝ)) * ai i := by
        exact mul_nonneg (mul_nonneg hCb.le (Real.rpow_nonneg (by positivity) _))
          (haiNonneg i)
      have hscaledSum :
          (∑' i : ℕ, Cb * N ^ (-(1 / 2 : ℝ)) * ai i) ≤
            Cb * N ^ (-(1 / 2 : ℝ)) * (Clog * Real.sqrt U) := by
        have htsum := haiSummable.tsum_mul_left (Cb * N ^ (-(1 / 2 : ℝ)))
        calc
          _ = (Cb * N ^ (-(1 / 2 : ℝ))) * (∑' i : ℕ, ai i) := by
            simpa only [mul_assoc] using htsum
          _ ≤ (Cb * N ^ (-(1 / 2 : ℝ))) * (Clog * Real.sqrt U) := by
            apply mul_le_mul_of_nonneg_left haiBound
            positivity
      have hscaledENN :
          (∑' i : ℕ, ENNReal.ofReal (Cb * N ^ (-(1 / 2 : ℝ)) * ai i)) ≤
            ENNReal.ofReal (C * N ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hscaledNonneg hscaledSummable]
        apply ENNReal.ofReal_le_ofReal
        have hCbClog : Cb * Clog ≤ C := hCblog
        have hNnonneg : 0 ≤ N ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
        have hUroot : 0 ≤ Real.sqrt U := Real.sqrt_nonneg _
        calc
          _ ≤ (Cb * Clog) * (N ^ (-(1 / 2 : ℝ)) * Real.sqrt U) := by
            simpa [mul_assoc, mul_left_comm, mul_comm] using hscaledSum
          _ ≤ C * (N ^ (-(1 / 2 : ℝ)) * Real.sqrt U) :=
            mul_le_mul_of_nonneg_right hCbClog (mul_nonneg hNnonneg hUroot)
          _ = C * N ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) := by
            rw [Real.sqrt_eq_rpow]
            ring
      have hhighBound :
          holderNorm 0 (Set.Icc (-R) R) (highFreq j φ) ≤
            ENNReal.ofReal (C * N ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) := by
        calc
          _ ≤ ∑' i : ℕ, holderNorm 0 (Set.Icc (-R) R) (lpBlock (j + i) φ) := hhigh
          _ ≤ ∑' i : ℕ, ENNReal.ofReal (Cb * N ^ (-(1 / 2 : ℝ)) * ai i) :=
            tsum_le_tsum hblockBound
          _ ≤ ENNReal.ofReal (C * N ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) := hscaledENN
      exact False.elim (not_lt_of_ge hhighBound hφ)
    have hsubsetAE :
        {φ : C(ℝ, ℂ) | ENNReal.ofReal (C * N ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-R) R) (highFreq j φ)} ≤ᵐ[gibbs p L] (⋃ i, Ei i) := by
      filter_upwards [hperiodicAE] with φ hper
      intro hφ
      exact hperiodicImplies φ hper hφ
    have hprob_i (i : ℕ) : gibbs p L (Ei i) ≤
        ENNReal.ofReal (Cb * Real.exp (-(cb * Real.rpow 2 ((i : ℝ) / 2) * t))) := by
      simpa [Ei, mul_assoc] using hblock L hL (j + i) R hR
        (Real.rpow 2 ((i : ℝ) / 2) * t) (lt_of_lt_of_le (by norm_num) (hti i))
    have hsumProb :
        (∑' i : ℕ, gibbs p L (Ei i)) ≤
          ENNReal.ofReal (C * Real.exp (-c * t)) := by
      have hsumExp : Summable (fun i : ℕ =>
          Real.exp (-(cb * Real.rpow 2 ((i : ℝ) / 2) * t))) := hexpSummable
      have hsumScaled : Summable (fun i : ℕ => Cb *
          Real.exp (-(cb * Real.rpow 2 ((i : ℝ) / 2) * t))) := hsumExp.mul_left _
      have hnonneg (i : ℕ) : 0 ≤ Cb *
          Real.exp (-(cb * Real.rpow 2 ((i : ℝ) / 2) * t)) := by positivity
      have hscaledSumENN :
          (∑' i : ℕ, ENNReal.ofReal (Cb *
            Real.exp (-(cb * Real.rpow 2 ((i : ℝ) / 2) * t)))) =
              ENNReal.ofReal (Cb * (∑' i : ℕ,
                Real.exp (-(cb * Real.rpow 2 ((i : ℝ) / 2) * t)))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsumScaled]
        congr 1
        exact hsumExp.tsum_mul_left Cb
      calc
          _ ≤ ∑' i : ℕ, ENNReal.ofReal (Cb *
            Real.exp (-(cb * Real.rpow 2 ((i : ℝ) / 2) * t))) :=
            tsum_le_tsum hprob_i
        _ = ENNReal.ofReal (Cb * (∑' i : ℕ,
            Real.exp (-(cb * Real.rpow 2 ((i : ℝ) / 2) * t)))) := hscaledSumENN
        _ ≤ ENNReal.ofReal (Cb * (Cexp * Real.exp (-cb * t))) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left hexpBound hCb.le
        _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := by
          apply ENNReal.ofReal_le_ofReal
          have hcoef : Cb * Cexp ≤ C := hCbexp
          have hexpCompare : Real.exp (-cb * t) ≤ Real.exp (-c * t) := by
            apply Real.exp_le_exp.mpr
            have hmul : c * t ≤ cb * t := mul_le_mul_of_nonneg_right hcleb ht.le
            linarith
          calc
            Cb * (Cexp * Real.exp (-cb * t)) =
                (Cb * Cexp) * Real.exp (-cb * t) := by ring
            _ ≤ C * Real.exp (-c * t) := by
              calc
                _ ≤ C * Real.exp (-cb * t) :=
                  mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg _)
                _ ≤ C * Real.exp (-c * t) :=
                  mul_le_mul_of_nonneg_left hexpCompare hCpos.le
    have hmeasure :
        gibbs p L {φ | ENNReal.ofReal (C * N ^ (-(1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ)) <
          holderNorm 0 (Set.Icc (-R) R) (highFreq j φ)} ≤
            ENNReal.ofReal (C * Real.exp (-c * t)) := by
      calc
        _ ≤ gibbs p L (⋃ i, Ei i) := measure_mono_ae hsubsetAE
        _ ≤ ∑' i : ℕ, gibbs p L (Ei i) := measure_iUnion_le Ei
        _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := hsumProb
    simpa [N, U] using hmeasure
  · have htlt : t < 1 := lt_of_not_ge ht1
    have hct : c * t ≤ 1 := by
      calc
        c * t ≤ 1 * t := mul_le_mul_of_nonneg_right hcle1 ht.le
        _ = t := by ring
        _ ≤ 1 := htlt.le
    have hexp : Real.exp (-1) ≤ Real.exp (-c * t) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlarge : 1 ≤ C * Real.exp (-c * t) := by
      calc
        1 = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
        _ ≤ C * Real.exp (-1) :=
          mul_le_mul_of_nonneg_right hCexp1 (Real.exp_nonneg _)
        _ ≤ C * Real.exp (-c * t) :=
          mul_le_mul_of_nonneg_left hexp hCpos.le
    calc
      gibbs p L {φ | ENNReal.ofReal (C * (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.log (R * 2 ^ j) + t) ^ (1 / 2 : ℝ)) <
        holderNorm 0 (Set.Icc (-R) R) (highFreq j φ)} ≤ 1 := by
          calc
            _ ≤ gibbs p L Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := ENNReal.one_le_ofReal.mpr hlarge

end InfiniteVolume

end
