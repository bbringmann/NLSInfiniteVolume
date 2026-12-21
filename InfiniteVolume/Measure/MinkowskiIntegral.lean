module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Minkowski's integral inequality

The Lq seminorm of an integral of nonnegative functions is bounded by the integral of their
Lq seminorms.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private theorem lintegral_rpow_lintegral_le_finite {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : α → β → ℝ≥0∞)
    (hk : Measurable (Function.uncurry k)) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ x, (∫⁻ y, k x y ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ y, (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) ∂ν := by
  classical
  by_cases hq1 : q = 1
  · subst q
    simpa only [show (1 : ℝ) / 1 = 1 by norm_num, ENNReal.rpow_one] using
      (lintegral_lintegral_swap (μ := μ) (ν := ν) hk.aemeasurable).le
  · have hqgt : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
    have hqpos : 0 < q := zero_lt_one.trans_le hq
    have hqnonneg : 0 ≤ q := le_trans zero_le_one hq
    let F : α → ℝ≥0∞ := fun x => ∫⁻ y, k x y ∂ν
    let G : β → ℝ≥0∞ := fun y => (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q)
    have hF : Measurable F := by
      exact hk.lintegral_prod_right
    have hG : Measurable G := by
      have hswap : Measurable (Function.uncurry fun y x => k x y ^ q) :=
        measurable_swap_iff.mpr (hk.pow_const q)
      exact (hswap.lintegral_prod_right).pow_const (1 / q)
    let p : ℝ := q / (q - 1)
    have hqden : 0 < q - 1 := by linarith
    have hp : 1 < p := by
      dsimp [p]
      rw [lt_div_iff₀ hqden]
      nlinarith
    have hpq : p.HolderConjugate q := by
      apply (Real.holderConjugate_iff_eq_conjExponent hp).2
      dsimp [p]
      field_simp [ne_of_gt hqden]
      ring
    have hpqmul : p * (q - 1) = q := by
      dsimp [p]
      field_simp [ne_of_gt hqden]
    have hinvsum : 1 / p + 1 / q = 1 := by
      dsimp [p]
      field_simp [ne_of_gt hqden, ne_of_gt hqpos]
      ring
    let R : ℝ≥0∞ := ∫⁻ y, G y ∂ν
    have hcapSup (x : α) : (⨆ n : ℕ, F x ⊓ n) = F x := by
      calc
        (⨆ n : ℕ, F x ⊓ n) = (⨆ n : ℕ, (n : ℝ≥0∞)) ⊓ F x := by
          rw [iSup_inf_eq]
          congr 1
          funext n
          exact inf_comm _ _
        _ = F x := by rw [ENNReal.iSup_natCast, top_inf_eq]
    have hpowSup (x : α) : (⨆ n : ℕ, (F x ⊓ n) ^ q) = F x ^ q := by
      rw [← ENNReal.iSup_rpow_of_pos hqpos, hcapSup]
    have hFnmono : Monotone (fun (n : ℕ) x => (F x ⊓ n) ^ q) := by
      intro n m hnm x
      apply ENNReal.rpow_le_rpow _ hqnonneg
      exact inf_le_inf_left _ (by exact_mod_cast hnm)
    have hFnmeas (n : ℕ) : Measurable fun x => (F x ⊓ n) ^ q := by
      exact (hF.min measurable_const).pow_const q
    have hAeq : ∫⁻ x, F x ^ q ∂μ = ⨆ n : ℕ, ∫⁻ x, (F x ⊓ n) ^ q ∂μ := by
      calc
        ∫⁻ x, F x ^ q ∂μ = ∫⁻ x, ⨆ n : ℕ, (F x ⊓ n) ^ q ∂μ := by
          congr 1
          funext x
          exact (hpowSup x).symm
        _ = ⨆ n : ℕ, ∫⁻ x, (F x ⊓ n) ^ q ∂μ := lintegral_iSup hFnmeas hFnmono
    have hBoundN (n : ℕ) : (∫⁻ x, (F x ⊓ n) ^ q ∂μ) ^ (1 / q) ≤ R := by
      let C : ℝ≥0∞ := n
      let u : α → ℝ≥0∞ := fun x => (F x ⊓ C) ^ (q - 1)
      let A : ℝ≥0∞ := ∫⁻ x, (F x ⊓ C) ^ q ∂μ
      change A ^ (1 / q) ≤ R
      have hu : Measurable u := by
        exact (hF.min measurable_const).pow_const (q - 1)
      have hJoint : Measurable (Function.uncurry fun x y => u x * k x y) := by
        exact (hu.comp measurable_fst).mul hk
      have hAfinite : A ≠ ∞ := by
        have hAupper : A ≤ ∫⁻ _ : α, C ^ q ∂μ := by
          apply lintegral_mono
          intro x
          exact ENNReal.rpow_le_rpow inf_le_right hqnonneg
        exact ne_of_lt (lt_of_le_of_lt hAupper (lintegral_const_lt_top
          (ENNReal.rpow_ne_top_of_nonneg hqnonneg (by simp [C]))))
      have hUeq (x : α) : u x ^ p = (F x ⊓ C) ^ q := by
        change ((F x ⊓ C) ^ (q - 1)) ^ p = (F x ⊓ C) ^ q
        rw [← ENNReal.rpow_mul]
        congr 1
        nlinarith [hpqmul]
      have hHolder (y : β) :
          ∫⁻ x, u x * k x y ∂μ ≤ A ^ (1 / p) * G y := by
        have hksec : AEMeasurable (fun x => k x y) μ :=
          (hk.comp measurable_prodMk_right).aemeasurable
        have hraw := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hu.aemeasurable hksec
        change (∫⁻ x, u x * k x y ∂μ) ≤
          (∫⁻ x, u x ^ p ∂μ) ^ (1 / p) *
            (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) at hraw
        have huInt : ∫⁻ x, u x ^ p ∂μ = A := by
          change ∫⁻ x, u x ^ p ∂μ = ∫⁻ x, (F x ⊓ C) ^ q ∂μ
          apply lintegral_congr_ae
          exact ae_of_all μ hUeq
        rw [huInt] at hraw
        exact hraw
      have hPointProd (x : α) : F x * u x = ∫⁻ y, u x * k x y ∂ν := by
        have hconst : ∫⁻ y, u x * k x y ∂ν = u x * F x := by
          simpa [F] using
            (lintegral_const_mul (μ := ν) (u x)
              (hk.comp (measurable_prodMk_left (x := x))))
        calc
          F x * u x = u x * F x := mul_comm _ _
          _ = ∫⁻ y, u x * k x y ∂ν := hconst.symm
      have hSwap : ∫⁻ x, F x * u x ∂μ = ∫⁻ y, ∫⁻ x, u x * k x y ∂μ ∂ν := by
        calc
          ∫⁻ x, F x * u x ∂μ = ∫⁻ x, ∫⁻ y, u x * k x y ∂ν ∂μ := by
            apply lintegral_congr_ae
            filter_upwards with x
            exact hPointProd x
          _ = ∫⁻ y, ∫⁻ x, u x * k x y ∂μ ∂ν :=
            lintegral_lintegral_swap hJoint.aemeasurable
      have hCapPow (x : α) : (F x ⊓ C) ^ q = (F x ⊓ C) * u x := by
        rw [show q = (q - 1) + 1 by ring, ENNReal.rpow_add_of_nonneg (q - 1) 1
          (by linarith) (by norm_num)]
        simp [u, mul_comm]
      have hMain : A ≤ A ^ (1 / p) * R := by
        calc
          A = ∫⁻ x, (F x ⊓ C) * u x ∂μ := by
            apply lintegral_congr_ae
            filter_upwards with x
            exact hCapPow x
          _ ≤ ∫⁻ x, F x * u x ∂μ := by
            apply lintegral_mono
            intro x
            exact mul_le_mul_of_nonneg_right inf_le_left zero_le
          _ = ∫⁻ y, ∫⁻ x, u x * k x y ∂μ ∂ν := hSwap
          _ ≤ ∫⁻ y, A ^ (1 / p) * G y ∂ν := lintegral_mono fun y => hHolder y
          _ = A ^ (1 / p) * R := lintegral_const_mul _ hG
      by_cases hAzero : A = 0
      · rw [hAzero]
        have hzero : (0 : ℝ≥0∞) ^ (1 / q) = 0 :=
          (ENNReal.rpow_eq_zero_iff_of_pos (by positivity : 0 < 1 / q)).2 rfl
        rw [hzero]
        exact bot_le
      · have hs : A ^ (1 / p) ≠ 0 := by
          intro hz
          exact hAzero ((ENNReal.rpow_eq_zero_iff_of_pos (by positivity : 0 < 1 / p)).mp hz)
        have hsTop : A ^ (1 / p) ≠ ∞ :=
          ENNReal.rpow_ne_top_of_nonneg (by positivity : 0 ≤ 1 / p) hAfinite
        have hfactor : A ^ (1 / p) * A ^ (1 / q) = A := by
          rw [← ENNReal.rpow_add_of_nonneg (1 / p) (1 / q) (by positivity) (by positivity),
            hinvsum, ENNReal.rpow_one]
        have hroot : A ^ (1 / q) ≤ R := by
          apply (ENNReal.mul_le_mul_iff_right hs hsTop).mp
          calc
            A ^ (1 / p) * A ^ (1 / q) = A := hfactor
            _ ≤ A ^ (1 / p) * R := hMain
        exact hroot
    calc
      (∫⁻ x, F x ^ q ∂μ) ^ (1 / q) =
          (⨆ n : ℕ, ∫⁻ x, (F x ⊓ n) ^ q ∂μ) ^ (1 / q) := by rw [hAeq]
      _ = ⨆ n : ℕ, (∫⁻ x, (F x ⊓ n) ^ q ∂μ) ^ (1 / q) := by
        exact ENNReal.iSup_rpow_of_pos (one_div_pos.mpr hqpos) _
      _ ≤ R := iSup_le hBoundN

theorem lintegral_lintegral_rpow_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    (k : α → β → ℝ≥0∞) (hk : Measurable (Function.uncurry k)) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ x, (∫⁻ y, k x y ∂ν) ^ q ∂μ) ^ (1 / q) ≤
      ∫⁻ y, (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) ∂ν := by
  classical
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have hqnonneg : 0 ≤ q := le_trans zero_le_one hq
  obtain ⟨m, hmfin, hμm, hmμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  obtain ⟨n, hnfin, hνn, hnν⟩ := exists_isFiniteMeasure_absolutelyContinuous ν
  let w : α → ℝ≥0∞ := μ.rnDeriv m
  let v : β → ℝ≥0∞ := ν.rnDeriv n
  let H : α → β → ℝ≥0∞ := fun x y => v y * k x y
  let K : α → β → ℝ≥0∞ := fun x y => w x ^ (1 / q) * H x y
  let B : β → ℝ≥0∞ := fun y => ∫⁻ x, w x * k x y ^ q ∂m
  have hmEq : m.withDensity w = μ := by
    exact Measure.withDensity_rnDeriv_eq μ m hμm
  have hnEq : n.withDensity v = ν := by
    exact Measure.withDensity_rnDeriv_eq ν n hνn
  have hw : Measurable w := Measure.measurable_rnDeriv _ _
  have hv : Measurable v := Measure.measurable_rnDeriv _ _
  have hH : Measurable (Function.uncurry H) := by
    change Measurable (fun z : α × β => v z.2 * k z.1 z.2)
    exact (hv.comp measurable_snd).mul hk
  have hK : Measurable (Function.uncurry K) := by
    change Measurable (fun z : α × β => w z.1 ^ (1 / q) * H z.1 z.2)
    exact (hw.comp measurable_fst).pow_const (1 / q) |>.mul hH
  have hBase : Measurable (Function.uncurry fun x y => w x * k x y ^ q) := by
    exact (hw.comp measurable_fst).mul (hk.pow_const q)
  have hB : Measurable B := by
    have hswap : Measurable (Function.uncurry fun y x => w x * k x y ^ q) := by
      change Measurable ((Function.uncurry fun x y => w x * k x y ^ q) ∘ Prod.swap)
      exact measurable_swap_iff.mpr hBase
    exact hswap.lintegral_prod_right
  have hFν : Measurable fun x => ∫⁻ y, k x y ∂ν := hk.lintegral_prod_right
  have hGμ : Measurable fun y => (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) := by
    have hswap : Measurable (Function.uncurry fun y x => k x y ^ q) := by
      change Measurable ((Function.uncurry fun x y => k x y ^ q) ∘ Prod.swap)
      exact measurable_swap_iff.mpr (hk.pow_const q)
    exact (hswap.lintegral_prod_right).pow_const (1 / q)
  have hInnerDensity (x : α) : ∫⁻ y, k x y ∂ν = ∫⁻ y, H x y ∂n := by
    rw [← hnEq]
    have hdens := lintegral_withDensity_eq_lintegral_mul₀ (μ := n) hv.aemeasurable
      ((hk.comp (measurable_prodMk_left (x := x))).aemeasurable)
    simpa only [Function.uncurry, Function.comp_apply, Pi.mul_apply, H] using hdens
  have hKInner (x : α) :
      ∫⁻ y, K x y ∂n = w x ^ (1 / q) * ∫⁻ y, k x y ∂ν := by
    calc
      ∫⁻ y, K x y ∂n = ∫⁻ y, w x ^ (1 / q) * H x y ∂n := by rfl
      _ = w x ^ (1 / q) * ∫⁻ y, H x y ∂n :=
        lintegral_const_mul _ (hH.comp (measurable_prodMk_left (x := x)))
      _ = w x ^ (1 / q) * ∫⁻ y, k x y ∂ν := by rw [← hInnerDensity x]
  have hwPow (x : α) : (w x ^ (1 / q)) ^ q = w x := by
    rw [← ENNReal.rpow_mul]
    have hmul : (1 / q) * q = 1 := by field_simp [ne_of_gt hqpos]
    rw [hmul, ENNReal.rpow_one]
  have hKpow (x : α) :
      (∫⁻ y, K x y ∂n) ^ q = w x * (∫⁻ y, k x y ∂ν) ^ q := by
    rw [hKInner x, ENNReal.mul_rpow_of_nonneg _ _ hqnonneg, hwPow]
  have hLeftIntegral :
      ∫⁻ x, (∫⁻ y, k x y ∂ν) ^ q ∂μ = ∫⁻ x, (∫⁻ y, K x y ∂n) ^ q ∂m := by
    calc
      ∫⁻ x, (∫⁻ y, k x y ∂ν) ^ q ∂μ =
          ∫⁻ x, w x * (∫⁻ y, k x y ∂ν) ^ q ∂m := by
        rw [← hmEq]
        exact lintegral_withDensity_eq_lintegral_mul₀
          hw.aemeasurable (hFν.pow_const q).aemeasurable
      _ = ∫⁻ x, (∫⁻ y, K x y ∂n) ^ q ∂m := by
        apply lintegral_congr_ae
        exact ae_of_all m fun x => (hKpow x).symm
  have hμPow (y : β) :
      ∫⁻ x, k x y ^ q ∂μ = B y := by
    rw [← hmEq]
    exact lintegral_withDensity_eq_lintegral_mul₀ hw.aemeasurable
      ((hk.pow_const q).comp (measurable_prodMk_right (y := y))).aemeasurable
  have hKpowPoint (x : α) (y : β) :
      K x y ^ q = v y ^ q * (w x * k x y ^ q) := by
    calc
      K x y ^ q = (w x ^ (1 / q)) ^ q * (v y * k x y) ^ q := by
        change (w x ^ (1 / q) * (v y * k x y)) ^ q = _
        rw [ENNReal.mul_rpow_of_nonneg _ _ hqnonneg]
      _ = w x * (v y ^ q * k x y ^ q) := by
        rw [hwPow x, ENNReal.mul_rpow_of_nonneg _ _ hqnonneg]
      _ = v y ^ q * (w x * k x y ^ q) := by ac_rfl
  have hKpowIntegral (y : β) :
      ∫⁻ x, K x y ^ q ∂m = v y ^ q * B y := by
    calc
      ∫⁻ x, K x y ^ q ∂m = ∫⁻ x, v y ^ q * (w x * k x y ^ q) ∂m := by
        apply lintegral_congr_ae
        exact ae_of_all m fun x => hKpowPoint x y
      _ = v y ^ q * B y := lintegral_const_mul _ (hBase.comp (measurable_prodMk_right (y := y)))
  have hKRoot (y : β) :
      (∫⁻ x, K x y ^ q ∂m) ^ (1 / q) = v y * (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) := by
    rw [hKpowIntegral y, hμPow y, ENNReal.mul_rpow_of_nonneg _ _ (by positivity : 0 ≤ 1 / q)]
    have hvPow : (v y ^ q) ^ (1 / q) = v y := by
      rw [← ENNReal.rpow_mul]
      have hmul : q * (1 / q) = 1 := by field_simp [ne_of_gt hqpos]
      rw [hmul, ENNReal.rpow_one]
    rw [hvPow]
  have hRightIntegral :
      ∫⁻ y, (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) ∂ν =
        ∫⁻ y, (∫⁻ x, K x y ^ q ∂m) ^ (1 / q) ∂n := by
    calc
      ∫⁻ y, (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) ∂ν =
          ∫⁻ y, v y * (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) ∂n := by
        rw [← hnEq]
        exact lintegral_withDensity_eq_lintegral_mul₀ hv.aemeasurable hGμ.aemeasurable
      _ = ∫⁻ y, (∫⁻ x, K x y ^ q ∂m) ^ (1 / q) ∂n := by
        apply lintegral_congr_ae
        exact ae_of_all n fun y => (hKRoot y).symm
  have hfinite := @lintegral_rpow_lintegral_le_finite α β _ _ m n hmfin hnfin K hK q hq
  calc
    (∫⁻ x, (∫⁻ y, k x y ∂ν) ^ q ∂μ) ^ (1 / q) =
        (∫⁻ x, (∫⁻ y, K x y ∂n) ^ q ∂m) ^ (1 / q) := by rw [← hLeftIntegral]
    _ ≤ ∫⁻ y, (∫⁻ x, K x y ^ q ∂m) ^ (1 / q) ∂n := hfinite
    _ = ∫⁻ y, (∫⁻ x, k x y ^ q ∂μ) ^ (1 / q) ∂ν := hRightIntegral.symm

end InfiniteVolume

