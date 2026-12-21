module

public import InfiniteVolume.Frozen.Prelim.Kolmogorov
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Supremum moments from the frozen Kolmogorov estimate

This module turns eighth-moment increment estimates on the unit interval into
eighth-moment estimates in the space of continuous functions.
-/

public section

open MeasureTheory

namespace InfiniteVolume.GFF

theorem unitInterval_supremum_moment_constant :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → C(unitInterval, ℂ)) (A : ℝ), 0 < A →
        AEStronglyMeasurable X P →
        eLpNorm (fun ω ↦ X ω 0) 8 P ≤ ENNReal.ofReal A →
        (∀ s t : unitInterval, s < t →
          eLpNorm (fun ω ↦ X ω t - X ω s) 8 P ≤
            ENNReal.ofReal (A * ((t : ℝ) - s) ^ (1 / 4 : ℝ))) →
        eLpNorm X 8 P ≤ ENNReal.ofReal (K * A) := by
  obtain ⟨C, hC, hkol⟩ := InfiniteVolume.kolmogorov_continuity_estimate
    (1 / 16) (1 / 8) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨4 * (1 + C), by positivity, ?_⟩
  intro Ω _ P _ X A hA hX hzero hinc
  have heval (t : unitInterval) : AEStronglyMeasurable (fun ω ↦ X ω t) P :=
    (continuous_eval_const t).comp_aestronglyMeasurable hX
  have hnormalized (s t : unitInterval) (hst : s < t) :
      (∫⁻ ω, (‖X ω t - X ω s‖ₑ /
          ENNReal.ofReal (((t : ℝ) - s) ^ ((1 / 8 : ℝ) + 1 / 8))) ^ (8 : ℝ) ∂P) ^
            (1 / 8 : ℝ) ≤ ENNReal.ofReal A := by
    have hδ : 0 < (t : ℝ) - s := sub_pos.mpr hst
    let d := ENNReal.ofReal (((t : ℝ) - s) ^ (1 / 4 : ℝ))
    have hd0 : d ≠ 0 := by dsimp [d]; positivity
    have hdt : d ≠ ⊤ := ENNReal.ofReal_ne_top
    have hincm : AEStronglyMeasurable (fun ω ↦ X ω t - X ω s) P :=
      (heval t).sub (heval s)
    have hm : AEStronglyMeasurable (fun ω ↦ ‖X ω t - X ω s‖ₑ) P :=
      hincm.enorm.aestronglyMeasurable
    have hdiv : AEStronglyMeasurable (fun ω ↦ ‖X ω t - X ω s‖ₑ / d) P :=
      (hm.aemeasurable.div_const d).aestronglyMeasurable
    norm_num only [show (1 / 8 : ℝ) + 1 / 8 = 1 / 4 by norm_num]
    change (∫⁻ ω, (‖X ω t - X ω s‖ₑ / d) ^ (8 : ℝ) ∂P) ^ (1 / 8 : ℝ) ≤ _
    calc
      _ = eLpNorm (fun ω ↦ ‖X ω t - X ω s‖ₑ / d) 8 P := by
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hdiv]
        norm_num only [ENNReal.toReal_ofNat, enorm_eq_self]
      _ = d⁻¹ * eLpNorm (fun ω ↦ X ω t - X ω s) 8 P := by
        simp only [div_eq_mul_inv, mul_comm _ d⁻¹]
        rw [eLpNorm_const_mul_ennreal hm, eLpNorm_enorm _ hincm]
      _ ≤ d⁻¹ * (ENNReal.ofReal A * d) := by
        apply mul_le_mul_right
        simpa only [d, ENNReal.ofReal_mul hA.le] using hinc s t hst
      _ = ENNReal.ofReal A := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hd0 hdt, mul_one]
  let S : Ω → ENNReal := fun ω ↦ ⨆ (s : unitInterval) (t : unitInterval) (_ : s < t),
    ‖X ω t - X ω s‖ₑ / ENNReal.ofReal (((t : ℝ) - s) ^ (1 / 16 : ℝ))
  have hSroot : (∫⁻ ω, S ω ^ (8 : ℝ) ∂P) ^ (1 / 8 : ℝ) ≤
      ENNReal.ofReal (C * A) := by
    have h := hkol 8 (by norm_num) ℂ Ω P (fun t ω ↦ X ω t) A hA
      (fun ω ↦ (X ω).continuous) heval hnormalized
    simpa only [S, ENNReal.iSup_rpow_of_pos (by norm_num : (0 : ℝ) < 8)] using h
  have hS8 : ∫⁻ ω, S ω ^ (8 : ℝ) ∂P ≤ ENNReal.ofReal (C * A) ^ (8 : ℝ) :=
    (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 8)).1
      (by simpa only [one_div] using hSroot)
  have hzero8 : ∫⁻ ω, ‖X ω 0‖ₑ ^ (8 : ℝ) ∂P ≤ ENNReal.ofReal A ^ (8 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) (heval 0)]
      at hzero
    norm_num only [ENNReal.toReal_ofNat] at hzero
    exact (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 8)).1
      (by simpa only [one_div] using hzero)
  have hpoint (ω : Ω) : ‖X ω‖ₑ ≤ ‖X ω 0‖ₑ + S ω := by
    rw [ContinuousMap.enorm_eq_iSup_enorm]
    refine iSup_le fun t ↦ ?_
    by_cases ht : t = 0
    · subst t; exact le_self_add
    have htpos : (0 : unitInterval) < t := lt_of_le_of_ne t.2.1 (Ne.symm ht)
    have hδ : 0 < (t : ℝ) := htpos
    have hd : ENNReal.ofReal ((t : ℝ) ^ (1 / 16 : ℝ)) ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one t.2.1 t.2.2 (by norm_num))
    have hquot : ‖X ω t - X ω 0‖ₑ ≤
        ‖X ω t - X ω 0‖ₑ / ENNReal.ofReal ((t : ℝ) ^ (1 / 16 : ℝ)) := by
      apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl ENNReal.ofReal_ne_top)).2
      exact (mul_le_mul_right hd _).trans_eq (mul_one _)
    calc
      ‖X ω t‖ₑ ≤ ‖X ω 0‖ₑ + ‖X ω t - X ω 0‖ₑ := by
        simpa only [add_sub_cancel] using enorm_add_le (X ω 0) (X ω t - X ω 0)
      _ ≤ ‖X ω 0‖ₑ + S ω := by
        apply add_le_add_right
        apply hquot.trans
        dsimp [S]
        refine le_iSup_of_le (0 : unitInterval) (le_iSup_of_le t ?_)
        refine le_iSup_of_le htpos ?_
        change ‖X ω t - X ω 0‖ₑ / ENNReal.ofReal ((t : ℝ) ^ (1 / 16 : ℝ)) ≤
          ‖X ω t - X ω 0‖ₑ / ENNReal.ofReal (((t : ℝ) - 0) ^ (1 / 16 : ℝ))
        rw [sub_zero]
  let B : ENNReal := ENNReal.ofReal A + ENNReal.ofReal (C * A)
  have hbound : ∫⁻ ω, ‖X ω‖ₑ ^ (8 : ℝ) ∂P ≤ ((4 : ENNReal) * B) ^ (8 : ℝ) := by
    calc
      _ ≤ ∫⁻ ω, (2 : ENNReal) ^ (8 : ℝ) *
          (‖X ω 0‖ₑ ^ (8 : ℝ) + S ω ^ (8 : ℝ)) ∂P := by
        apply lintegral_mono
        intro ω
        exact (ENNReal.rpow_le_rpow (hpoint ω) (by norm_num)).trans
          (ENNReal.add_rpow_le_two_rpow_mul_rpow_add_rpow _ _ (by norm_num))
      _ = (2 : ENNReal) ^ (8 : ℝ) *
          ((∫⁻ ω, ‖X ω 0‖ₑ ^ (8 : ℝ) ∂P) + ∫⁻ ω, S ω ^ (8 : ℝ) ∂P) := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_left' ((heval 0).enorm.pow_const 8)]
      _ ≤ (2 : ENNReal) ^ (8 : ℝ) * (B ^ (8 : ℝ) + B ^ (8 : ℝ)) := by
        gcongr
        · exact hzero8.trans (ENNReal.rpow_le_rpow le_self_add (by norm_num))
        · exact hS8.trans (ENNReal.rpow_le_rpow le_add_self (by norm_num))
      _ ≤ _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        norm_num
        rw [← two_mul, ← mul_assoc]
        gcongr
        norm_num
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hX]
  norm_num only [ENNReal.toReal_ofNat]
  simp only [one_div]
  apply (ENNReal.rpow_inv_le_iff (by norm_num : (0 : ℝ) < 8)).2
  convert hbound using 1
  congr 1
  dsimp [B]
  rw [← ENNReal.ofReal_add hA.le (mul_pos hC hA).le,
    show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

end InfiniteVolume.GFF

end
