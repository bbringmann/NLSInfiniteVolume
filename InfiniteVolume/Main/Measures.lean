module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import InfiniteVolume.Measure.LowFrequency
public import InfiniteVolume.Measure.HighFrequency

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfiniteVolume.LittlewoodPaley.Operators
import InfiniteVolume.LittlewoodPaley.Norms

/-!
# Proof of the frozen statement `InfiniteVolume.gibbs_tail_estimate`

Implementation module for `InfiniteVolume/Frozen/Main/Measures.lean`. It exports
`InfiniteVolume.Main.gibbs_tail_estimate` with exactly the type of the frozen statement, whose
proof there is `by exact InfiniteVolume.Main.gibbs_tail_estimate p hp`. This module must never
import the frozen file.
-/

@[expose] public section

namespace InfiniteVolume

open MeasureTheory

private theorem exists_dyadic_bounds (X a : ℝ) (hX : 1 < X) (ha : 0 < a) :
    ∃ j : ℕ, (j : ℝ) ≤ a * Real.logb 2 X ∧
      (2 ^ j : ℝ) ≤ X ^ a ∧ X ^ a < 2 * (2 ^ j : ℝ) := by
  let j : ℕ := ⌊a * Real.logb 2 X⌋₊
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogX : 0 < Real.log X := Real.log_pos hX
  have hq : 0 < Real.logb 2 X := div_pos hlogX hlog2
  have hfloor : (j : ℝ) ≤ a * Real.logb 2 X :=
    Nat.floor_le (mul_nonneg ha.le hq.le)
  have hfloor' : a * Real.logb 2 X < (j : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlogb : (2 : ℝ) ^ Real.logb 2 X = X :=
    Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hbase : X ^ a = (2 : ℝ) ^ (a * Real.logb 2 X) := by
    calc
      X ^ a = ((2 : ℝ) ^ Real.logb 2 X) ^ a := by rw [hlogb]
      _ = (2 : ℝ) ^ (Real.logb 2 X * a) := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (a * Real.logb 2 X) := by congr 1; ring
  have hlow : (2 ^ j : ℝ) ≤ X ^ a := by
    rw [← Real.rpow_natCast, hbase]
    exact (Real.rpow_le_rpow_left_iff (by norm_num : 1 < (2 : ℝ))).2 hfloor
  have hhigh : X ^ a < 2 * (2 ^ j : ℝ) := by
    have hpow : (2 : ℝ) ^ (a * Real.logb 2 X) <
        (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) := by
      apply (Real.rpow_lt_rpow_left_iff (by norm_num : 1 < (2 : ℝ))).2
      exact (by exact_mod_cast hfloor')
    calc
      X ^ a = (2 : ℝ) ^ (a * Real.logb 2 X) := hbase
      _ < (2 : ℝ) ^ ((j + 1 : ℕ) : ℝ) := hpow
      _ = (2 : ℝ) ^ (j + 1) := by rw [Real.rpow_natCast]
      _ = 2 * (2 ^ j : ℝ) := by simp [pow_succ, mul_comm]
  exact ⟨j, hfloor, hlow, hhigh⟩

/-- Proof of Theorem 1.3, balancing the frequencies (lines 918–926): the dyadic choice of `N`. -/
theorem exists_dyadic_balance (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 10 ≤ R → ∀ t : ℝ, 1 ≤ t → ∃ j : ℕ,
      (2 ^ j : ℝ) ^ (1 / (p + 1)) * (Real.log R + t) ^ (1 / (p + 1)) ≤
          C * (Real.log R + t) ^ (2 / (p + 3)) ∧
        (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (R * 2 ^ j) + t) ^ (1 / 2 : ℝ) ≤
          C * (Real.log R + t) ^ (2 / (p + 3)) := by
  refine ⟨2, by norm_num, ?_⟩
  intro R hR t ht
  let X : ℝ := Real.log R + t
  let a : ℝ := (p - 1) / (p + 3)
  have hRpos : 0 < R := by linarith
  have hRgt : 1 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hRgt
  have hXpos : 0 < X := by dsimp [X]; linarith
  have hXgt : 1 < X := by dsimp [X]; linarith
  have hp1 : 0 < p + 1 := by linarith
  have hp3 : 0 < p + 3 := by linarith
  have ha : 0 < a := by dsimp [a]; positivity
  have ha_lt : a < 1 := by
    dsimp [a]
    rw [div_lt_one hp3]
    linarith
  have ha_le : a ≤ 1 := ha_lt.le
  have hlowexp : a * (1 / (p + 1)) + 1 / (p + 1) = 2 / (p + 3) := by
    dsimp [a]
    field_simp [ne_of_gt hp1, ne_of_gt hp3]
    ring
  have higheexp : (-a / 2) + 1 / 2 = (1 - a) / 2 := by ring
  have hhighfinal : (1 - a) / 2 = 2 / (p + 3) := by
    dsimp [a]
    field_simp [ne_of_gt hp3]
    ring
  obtain ⟨j, hfloor, hDle, hDlt⟩ := exists_dyadic_bounds X a hXgt ha
  let D : ℝ := (2 ^ j : ℝ)
  have hDpos : 0 < D := by dsimp [D]; positivity
  have hDge : 1 ≤ D := by
    dsimp [D]
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hYpos : 0 < Real.log (R * D) + t := by
    have hRD : 1 < R * D := by nlinarith
    have hlogRD : 0 < Real.log (R * D) := Real.log_pos hRD
    linarith
  have hlogRD : Real.log (R * D) = Real.log R + (j : ℝ) * Real.log 2 := by
    dsimp [D]
    rw [Real.log_mul (ne_of_gt hRpos) (ne_of_gt (by positivity : (0 : ℝ) < (2 ^ j : ℝ))),
      Real.log_pow]
  have hYle : Real.log (R * D) + t ≤ 2 * X := by
    have hlogX : 0 < Real.log X := Real.log_pos hXgt
    have hlogXle : Real.log X ≤ X := Real.log_le_self hXpos.le
    have hjlog0 : (j : ℝ) ≤ a * (Real.log X / Real.log 2) := by
      simpa only [Real.logb] using hfloor
    have hjlog : (j : ℝ) * Real.log 2 ≤ a * Real.log X := by
      calc
        (j : ℝ) * Real.log 2 ≤ (a * (Real.log X / Real.log 2)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right hjlog0 hlog2.le
        _ = a * Real.log X := by field_simp [ne_of_gt hlog2]
    have hax : a * Real.log X ≤ X := by
      calc
        a * Real.log X ≤ 1 * Real.log X := mul_le_mul_of_nonneg_right ha_le hlogX.le
        _ = Real.log X := by ring
        _ ≤ X := hlogXle
    rw [hlogRD]
    dsimp [X]
    linarith
  have hlowbase : D ^ (1 / (p + 1)) ≤ (X ^ a) ^ (1 / (p + 1)) :=
    Real.rpow_le_rpow hDpos.le hDle (by positivity)
  have hlow : D ^ (1 / (p + 1)) * X ^ (1 / (p + 1)) ≤
      2 * X ^ (2 / (p + 3)) := by
    calc
      D ^ (1 / (p + 1)) * X ^ (1 / (p + 1)) ≤
          (X ^ a) ^ (1 / (p + 1)) * X ^ (1 / (p + 1)) :=
        mul_le_mul_of_nonneg_right hlowbase (Real.rpow_nonneg hXpos.le _)
      _ = X ^ (a * (1 / (p + 1))) * X ^ (1 / (p + 1)) := by
        rw [← Real.rpow_mul hXpos.le]
      _ = X ^ (a * (1 / (p + 1)) + 1 / (p + 1)) := by
        rw [← Real.rpow_add hXpos]
      _ = X ^ (2 / (p + 3)) := by rw [hlowexp]
      _ ≤ 2 * X ^ (2 / (p + 3)) := by
        nlinarith [Real.rpow_nonneg hXpos.le (2 / (p + 3))]
  have hDlo : X ^ a / 2 ≤ D := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    simpa [D, mul_comm] using hDlt.le
  have hDneg : D ^ (-(1 / 2 : ℝ)) ≤ (X ^ a / 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (div_pos (Real.rpow_pos_of_pos hXpos a) (by norm_num))
      hDlo (by norm_num)
  have hroot : (X ^ a / 2) ^ (-(1 / 2 : ℝ)) =
      2 ^ (1 / 2 : ℝ) * X ^ (-a / 2) := by
    rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2) (-(1 / 2 : ℝ))]
    rw [← Real.rpow_mul hXpos.le]
    rw [show a * (-(1 / 2 : ℝ)) = -a / 2 by ring]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 : ℝ)]
    field_simp
  have hYsqrt : (Real.log (R * D) + t) ^ (1 / 2 : ℝ) ≤
      (2 * X) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hYpos.le hYle (by norm_num)
  have hYsqrt' : (2 * X) ^ (1 / 2 : ℝ) =
      2 ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) :=
    Real.mul_rpow (by norm_num) hXpos.le
  have hprod : D ^ (-(1 / 2 : ℝ)) * (Real.log (R * D) + t) ^ (1 / 2 : ℝ) ≤
      (2 ^ (1 / 2 : ℝ) * X ^ (-a / 2)) * (2 * X) ^ (1 / 2 : ℝ) :=
    mul_le_mul (hDneg.trans_eq hroot) hYsqrt (by positivity) (by positivity)
  have hprodeq :
      (2 ^ (1 / 2 : ℝ) * X ^ (-a / 2)) * (2 ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)) =
        2 * X ^ ((1 - a) / 2) := by
    calc
      _ = (2 ^ (1 / 2 : ℝ) * 2 ^ (1 / 2 : ℝ)) *
          (X ^ (-a / 2) * X ^ (1 / 2 : ℝ)) := by ring
      _ = (2 : ℝ) ^ ((1 / 2 : ℝ) + 1 / 2) * X ^ ((-a / 2) + 1 / 2) := by
        rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
        rw [← Real.rpow_add hXpos]
      _ = 2 * X ^ ((1 - a) / 2) := by
        rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
        rw [higheexp]
  have hhigh : D ^ (-(1 / 2 : ℝ)) * (Real.log (R * D) + t) ^ (1 / 2 : ℝ) ≤
      2 * X ^ (2 / (p + 3)) := by
    calc
      D ^ (-(1 / 2 : ℝ)) * (Real.log (R * D) + t) ^ (1 / 2 : ℝ) ≤
          (2 ^ (1 / 2 : ℝ) * X ^ (-a / 2)) * (2 * X) ^ (1 / 2 : ℝ) := hprod
      _ = 2 * X ^ ((1 - a) / 2) := by rw [hYsqrt', hprodeq]
      _ = 2 * X ^ (2 / (p + 3)) := by rw [hhighfinal]
  refine ⟨j, ?_, ?_⟩
  · simpa [X, D] using hlow
  · simpa [X, D] using hhigh

namespace Main

/-- Theorem 1.3, exported for the frozen statement `InfiniteVolume.gibbs_tail_estimate`. -/
theorem gibbs_tail_estimate (p : ℝ) (hp : 1 < p) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ R : ℝ, 10 ≤ R → ∀ t : ℝ, 1 ≤ t → ∀ L : ℝ, 10 ≤ L →
        gibbs p L {φ | ENNReal.ofReal (C * (Real.log R + t) ^ (2 / (p + 3))) ≤
            holderNorm 0 (Set.Icc (-R) R) φ} ≤
          ENNReal.ofReal (C * Real.exp (-c * t)) := by
  classical
  obtain ⟨Cbal, hCbal, hbalance⟩ := exists_dyadic_balance p hp
  obtain ⟨Cl, cl, hCl, hcl, hlowTail⟩ := gibbs_lowFreq_tail p hp
  obtain ⟨Ch, ch, hCh, hch, hhighTail⟩ := gibbs_highFreq_tail p hp
  let K : ℝ := Cbal * (Cl + Ch)
  let C₀ : ℝ := 2 * K + 1
  let C : ℝ := max C₀ (Cl + Ch)
  let c : ℝ := min cl ch
  have hClpos : 0 < Cl := lt_of_lt_of_le zero_lt_one hCl
  have hChpos : 0 < Ch := lt_of_lt_of_le zero_lt_one hCh
  have hKnonneg : 0 ≤ K := by dsimp [K]; positivity
  have hC₀pos : 0 < C₀ := by dsimp [C₀]; linarith
  have hCpos : 0 < C := lt_of_lt_of_le hC₀pos (le_max_left _ _)
  have hcpos : 0 < c := by dsimp [c]; exact lt_min hcl hch
  have hClChC : Cl + Ch ≤ C := by dsimp [C]; exact le_max_right _ _
  have hKltC : K < C := by
    calc
      K < C₀ := by dsimp [C₀]; linarith
      _ ≤ C := by dsimp [C]; exact le_max_left _ _
  refine ⟨C, c, hCpos, hcpos, ?_⟩
  intro R hR t ht L hL
  obtain ⟨j, hlowBalance, hhighBalance⟩ := hbalance R hR t ht
  let X : ℝ := Real.log R + t
  let T : ℝ := X ^ (2 / (p + 3))
  let lowScale : ℝ :=
    (2 ^ j : ℝ) ^ (1 / (p + 1)) * X ^ (1 / (p + 1))
  let highScale : ℝ :=
    (2 ^ j : ℝ) ^ (-(1 / 2 : ℝ)) * (Real.log (R * 2 ^ j) + t) ^ (1 / 2 : ℝ)
  let I : Set ℝ := Set.Icc (-R) R
  have hRpos : 0 < R := by linarith
  have hRgt : 1 < R := by linarith
  have hlogR : 0 < Real.log R := Real.log_pos hRgt
  have hXpos : 0 < X := by dsimp [X]; linarith
  have hTpos : 0 < T := by dsimp [T]; exact Real.rpow_pos_of_pos hXpos _
  have hLowScalePos : 0 < lowScale := by dsimp [lowScale]; positivity
  have h2jge : 1 ≤ (2 ^ j : ℝ) := one_le_pow₀ (by norm_num)
  have hR2j : 1 < R * (2 ^ j : ℝ) := by
    calc
      1 < R := by linarith
      _ ≤ R * (2 ^ j : ℝ) := by
        simpa using mul_le_mul_of_nonneg_left h2jge hRpos.le
  have hhighArg : 0 < Real.log (R * 2 ^ j) + t := by
    have hlog : 0 < Real.log (R * (2 ^ j : ℝ)) := Real.log_pos hR2j
    linarith
  have hHighScalePos : 0 < highScale := by dsimp [highScale]; positivity
  have hlowBalance' : lowScale ≤ Cbal * T := by
    simpa [lowScale, T, X] using hlowBalance
  have hhighBalance' : highScale ≤ Cbal * T := by
    simpa [highScale, T, X] using hhighBalance
  have hthresholdSum : Cl * lowScale + Ch * highScale ≤ K * T := by
    calc
      Cl * lowScale + Ch * highScale ≤ Cl * (Cbal * T) + Ch * (Cbal * T) :=
        add_le_add (mul_le_mul_of_nonneg_left hlowBalance' hClpos.le)
          (mul_le_mul_of_nonneg_left hhighBalance' hChpos.le)
      _ = K * T := by dsimp [K]; ring
  have hthresholdStrict : Cl * lowScale + Ch * highScale < C * T := by
    exact lt_of_le_of_lt hthresholdSum (mul_lt_mul_of_pos_right hKltC hTpos)
  let lowEvent : Set C(ℝ, ℂ) :=
    {φ | ENNReal.ofReal (Cl * lowScale) < holderNorm 0 I (lowFreq j φ)}
  let highEvent : Set C(ℝ, ℂ) :=
    {φ | ENNReal.ofReal (Ch * highScale) < holderNorm 0 I (highFreq j φ)}
  let goodEvent : Set C(ℝ, ℂ) :=
    {φ | ENNReal.ofReal (C * T) ≤ holderNorm 0 I φ}
  have hlowProb : gibbs p L lowEvent ≤ ENNReal.ofReal (Cl * Real.exp (-cl * t)) := by
    simpa [lowEvent, lowScale, I, X, mul_assoc] using hlowTail L hL j R hR t (by linarith)
  have hhighProb : gibbs p L highEvent ≤ ENNReal.ofReal (Ch * Real.exp (-ch * t)) := by
    simpa [highEvent, highScale, I, X, mul_assoc] using hhighTail L hL j R hR t (by linarith)
  have hsubset : goodEvent ⊆ lowEvent ∪ highEvent := by
    intro φ hφ
    by_contra hnot
    have hnotLow : φ ∉ lowEvent := fun hmem => hnot (Or.inl hmem)
    have hnotHigh : φ ∉ highEvent := fun hmem => hnot (Or.inr hmem)
    have hlowBound : holderNorm 0 I (lowFreq j φ) ≤ ENNReal.ofReal (Cl * lowScale) := by
      apply le_of_not_gt
      intro hlarge
      exact hnotLow (by simpa [lowEvent] using hlarge)
    have hhighBound : holderNorm 0 I (highFreq j φ) ≤ ENNReal.ofReal (Ch * highScale) := by
      apply le_of_not_gt
      intro hlarge
      exact hnotHigh (by simpa [highEvent] using hlarge)
    have htriangle : holderNorm 0 I φ ≤
        holderNorm 0 I (lowFreq j φ) + holderNorm 0 I (highFreq j φ) := by
      calc
        holderNorm 0 I φ = holderNorm 0 I (lowFreq j φ + highFreq j φ) := by
          rw [lowFreq_add_highFreq j φ]
        _ ≤ holderNorm 0 I (lowFreq j φ) + holderNorm 0 I (highFreq j φ) :=
          holderNorm_zero_add_le I (lowFreq j φ) (highFreq j φ)
    have hnormLt : holderNorm 0 I φ < ENNReal.ofReal (C * T) := by
      calc
        holderNorm 0 I φ ≤ ENNReal.ofReal (Cl * lowScale) +
            ENNReal.ofReal (Ch * highScale) := by
          exact htriangle.trans (add_le_add hlowBound hhighBound)
        _ = ENNReal.ofReal (Cl * lowScale + Ch * highScale) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
        _ ≤ ENNReal.ofReal (K * T) := ENNReal.ofReal_le_ofReal hthresholdSum
        _ < ENNReal.ofReal (C * T) :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2
            (mul_lt_mul_of_pos_right hKltC hTpos)
    have hgood : ENNReal.ofReal (C * T) ≤ holderNorm 0 I φ := by
      simpa [goodEvent] using hφ
    exact (not_lt_of_ge hgood) hnormLt
  have hexpLow' : Real.exp (-cl * t) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right (min_le_left cl ch) (by linarith : 0 ≤ t)
    dsimp [c]
    nlinarith
  have hexpHigh' : Real.exp (-ch * t) ≤ Real.exp (-c * t) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_right (min_le_right cl ch) (by linarith : 0 ≤ t)
    dsimp [c]
    nlinarith
  have hprobScalar :
      Cl * Real.exp (-cl * t) + Ch * Real.exp (-ch * t) ≤ C * Real.exp (-c * t) := by
    calc
      Cl * Real.exp (-cl * t) + Ch * Real.exp (-ch * t) ≤
          Cl * Real.exp (-c * t) + Ch * Real.exp (-c * t) :=
        add_le_add (mul_le_mul_of_nonneg_left hexpLow' hClpos.le)
          (mul_le_mul_of_nonneg_left hexpHigh' hChpos.le)
      _ = (Cl + Ch) * Real.exp (-c * t) := by rw [add_mul]
      _ ≤ C * Real.exp (-c * t) :=
        mul_le_mul_of_nonneg_right hClChC (Real.exp_nonneg _)
  change gibbs p L goodEvent ≤ ENNReal.ofReal (C * Real.exp (-c * t))
  calc
    gibbs p L goodEvent ≤ gibbs p L (lowEvent ∪ highEvent) := measure_mono hsubset
    _ ≤ gibbs p L lowEvent + gibbs p L highEvent := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cl * Real.exp (-cl * t)) +
          ENNReal.ofReal (Ch * Real.exp (-ch * t)) := add_le_add hlowProb hhighProb
    _ = ENNReal.ofReal (Cl * Real.exp (-cl * t) + Ch * Real.exp (-ch * t)) := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * t)) := ENNReal.ofReal_le_ofReal hprobScalar

end Main

end InfiniteVolume
