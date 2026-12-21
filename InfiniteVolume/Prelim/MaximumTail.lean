module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Proof of the frozen statement `InfiniteVolume.maximum_tail_estimate`

Implementation module for `InfiniteVolume/Frozen/Prelim/MaximumTail.lean`. It exports
`InfiniteVolume.Prelim.maximum_tail_estimate` with exactly the type of the frozen statement.

Only the frozen file imports this module, and the module never imports the frozen file.
-/

public section

open MeasureTheory

namespace InfiniteVolume.Prelim

theorem maximum_tail_estimate
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {J : Type*} [Fintype J] [Nonempty J] (X : J → Ω → ℝ)
    (A B β γ q : ℝ) (_hA : 0 ≤ A) (_hB : 0 < B) (_hβ : 0 < β) (hγ : 0 < γ) (_hq : 0 < q)
    (hX : ∀ t : ℝ, 0 ≤ t → ∀ j : J,
      P {ω | β ^ (-1 / q) * (A + t) ^ (1 / q) ≤ |X j ω|} ≤
        ENNReal.ofReal (B * Real.exp (-γ * t))) :
    ∀ t : ℝ, 0 < t →
      P {ω | β ^ (-1 / q) * (A + γ⁻¹ * Real.log (Fintype.card J) + t) ^ (1 / q) ≤
          ⨆ j : J, |X j ω|} ≤
        ENNReal.ofReal (B * Real.exp (-γ * t)) := by
  intro t ht
  simp only [add_assoc]
  let u : ℝ := γ⁻¹ * Real.log (Fintype.card J) + t
  have hcardNat : 0 < Fintype.card J := Fintype.card_pos
  have hcard : (0 : ℝ) < (Fintype.card J : ℝ) := by exact_mod_cast hcardNat
  have hcardOne : (1 : ℝ) ≤ (Fintype.card J : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Fintype.card_ne_zero : Fintype.card J ≠ 0))
  have hlog : 0 ≤ Real.log (Fintype.card J : ℝ) := Real.log_nonneg hcardOne
  have hu : 0 ≤ u := by
    dsimp [u]
    exact add_nonneg (mul_nonneg (le_of_lt (inv_pos.mpr hγ)) hlog) ht.le
  have hsubset :
      {ω | β ^ (-1 / q) * (A + u) ^ (1 / q) ≤ ⨆ j : J, |X j ω|} ⊆
        ⋃ j : J, {ω | β ^ (-1 / q) * (A + u) ^ (1 / q) ≤ |X j ω|} := by
    intro ω hω
    simp only [Set.mem_iUnion]
    obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := fun j : J => |X j ω|)
    exact ⟨j, hω.trans_eq hj.symm⟩
  have hterm : (Fintype.card J : ℝ) * (B * Real.exp (-γ * u)) =
      B * Real.exp (-γ * t) := by
    have hexp_arg : -γ * u =
        -Real.log (Fintype.card J : ℝ) + (-γ * t) := by
      dsimp [u]
      calc
        -γ * (γ⁻¹ * Real.log (Fintype.card J : ℝ) + t) =
            -(γ * (γ⁻¹ * Real.log (Fintype.card J : ℝ) + t)) := by ring
        _ = -(γ * (γ⁻¹ * Real.log (Fintype.card J : ℝ)) + γ * t) := by rw [mul_add]
        _ = -(Real.log (Fintype.card J : ℝ) + γ * t) := by
          rw [← mul_assoc, mul_inv_cancel₀ hγ.ne', one_mul]
        _ = -Real.log (Fintype.card J : ℝ) + (-γ * t) := by ring
    rw [hexp_arg, Real.exp_add, Real.exp_neg, Real.exp_log hcard]
    calc
      (Fintype.card J : ℝ) * (B * ((Fintype.card J : ℝ)⁻¹ * Real.exp (-γ * t))) =
          B * ((Fintype.card J : ℝ) * (Fintype.card J : ℝ)⁻¹ * Real.exp (-γ * t)) := by ring
      _ = B * Real.exp (-γ * t) := by rw [mul_inv_cancel₀ hcard.ne', one_mul]
  calc
    P {ω | β ^ (-1 / q) * (A + u) ^ (1 / q) ≤ ⨆ j : J, |X j ω|} ≤
        P (⋃ j : J, {ω | β ^ (-1 / q) * (A + u) ^ (1 / q) ≤ |X j ω|}) :=
      measure_mono hsubset
    _ ≤ ∑ j : J, P {ω | β ^ (-1 / q) * (A + u) ^ (1 / q) ≤ |X j ω|} :=
      measure_iUnion_fintype_le P _
    _ ≤ ∑ j : J, ENNReal.ofReal (B * Real.exp (-γ * u)) :=
      Finset.sum_le_sum fun j _ => hX u hu j
    _ = ENNReal.ofReal (B * Real.exp (-γ * t)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal hterm

end InfiniteVolume.Prelim

end
