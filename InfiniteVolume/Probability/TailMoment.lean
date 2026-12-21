module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# Tail bounds and moment estimates

Probability estimates relating exponential tails, moments, and sums in `L^r`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

universe u

namespace InfiniteVolume

private lemma gamma_succ_le_two_mul_two_rpow (p : ℝ) (hp : 0 < p) :
    Real.Gamma (p + 1) ≤ 2 * (2 * p) ^ p := by
  let f : ℝ → ℝ := fun x => x ^ p * Real.exp (-x)
  let g : ℝ → ℝ := fun x => (2 * p) ^ p * Real.exp (-x / 2)
  have hf_int : IntegrableOn f (Ioi 0) := by
    simpa [f] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (s := p) (p := 1) (b := 1)
        (by linarith) one_pos one_pos)
  have hg_int : IntegrableOn g (Ioi 0) := by
    have hbase : IntegrableOn (fun x : ℝ => Real.exp (-(1 / 2 : ℝ) * x)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (by norm_num) 0
    change Integrable (fun x : ℝ => g x) (volume.restrict (Ioi 0))
    convert hbase.const_mul ((2 * p) ^ p) using 1
    funext x
    dsimp [g]
    congr 2; ring
  have hfg : ∀ x ∈ Ioi (0 : ℝ), f x ≤ g x := by
    intro x hx
    have hx' : 0 < x := hx
    have hlog := Real.add_one_le_exp (Real.log (x / (2 * p)))
    have hlog' : Real.log (x / (2 * p)) ≤ x / (2 * p) - 1 := by
      have hpos : 0 < x / (2 * p) := by positivity
      rw [Real.exp_log hpos] at hlog
      linarith
    have hpow : x ^ p * Real.exp (-x / 2) ≤ (2 * p) ^ p := by
      rw [Real.rpow_def_of_pos hx', Real.rpow_def_of_pos (by positivity : 0 < 2 * p)]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hlogdiv := Real.log_div (ne_of_gt hx') (ne_of_gt (show 0 < 2 * p by positivity))
      have hmul := mul_le_mul_of_nonneg_left hlog' hp.le
      rw [hlogdiv] at hmul
      have hmul' : p * (Real.log x - Real.log (2 * p)) ≤ x / 2 - p := by
        calc
          p * (Real.log x - Real.log (2 * p)) ≤ p * (x / (2 * p) - 1) := hmul
          _ = x / 2 - p := by field_simp
      nlinarith [hmul']
    dsimp [f, g]
    calc
      x ^ p * Real.exp (-x) =
          (x ^ p * Real.exp (-x / 2)) * Real.exp (-x / 2) := by
            calc
              x ^ p * Real.exp (-x) = x ^ p * Real.exp ((-x / 2) + (-x / 2)) := by
                congr 2; ring
              _ = x ^ p * (Real.exp (-x / 2) * Real.exp (-x / 2)) := by
                rw [Real.exp_add]
              _ = (x ^ p * Real.exp (-x / 2)) * Real.exp (-x / 2) := by ring
      _ ≤ (2 * p) ^ p * Real.exp (-x / 2) := by
            exact mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)
      _ = g x := rfl
  have hInt : ∫ x in Ioi 0, f x ≤ ∫ x in Ioi 0, g x :=
    setIntegral_mono_on hf_int hg_int measurableSet_Ioi hfg
  have hGamma : Real.Gamma (p + 1) = ∫ x in Ioi 0, f x := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < p + 1)]
    apply integral_congr_ae
    filter_upwards with x
    dsimp [f]
    rw [show p + 1 - 1 = p by ring]
    ring
  have hExp : ∫ x in Ioi (0 : ℝ), Real.exp (-x / 2) = 2 := by
    simpa [div_eq_mul_inv, mul_comm] using integral_exp_mul_Ioi (a := -(1 / 2 : ℝ))
      (by norm_num) (0 : ℝ)
  rw [← hGamma] at hInt
  calc
    Real.Gamma (p + 1) ≤ ∫ x in Ioi 0, g x := hInt
    _ = (2 * p) ^ p * 2 := by
      rw [show g = fun x => (2 * p) ^ p * Real.exp (-x / 2) by rfl,
        integral_const_mul, hExp]
    _ = 2 * (2 * p) ^ p := by ring

private lemma lintegral_ofReal_rpow_Ioc_one (p : ℝ) (hp : 0 < p) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1)) ∂volume =
      ENNReal.ofReal (1 / p) := by
  have hInt : Integrable (fun t : ℝ => t ^ (p - 1)) (volume.restrict (Ioc 0 1)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] fun t : ℝ => t ^ (p - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  have hReal : ∫ t in Ioc (0 : ℝ) 1, t ^ (p - 1) ∂volume = 1 / p := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    rw [integral_rpow (Or.inl (by linarith : -1 < p - 1))]
    simp [Real.zero_rpow hp.ne']
  calc
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (t ^ (p - 1)) ∂volume =
        ENNReal.ofReal (∫ t in Ioc (0 : ℝ) 1, t ^ (p - 1) ∂volume) :=
      (ofReal_integral_eq_lintegral_ofReal hInt hnn).symm
    _ = ENNReal.ofReal (1 / p) := by rw [hReal]

private lemma lintegral_rpow_le_of_exp_tail
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (hY : AEMeasurable Y P) (hYnn : 0 ≤ᵐ[P] Y)
    (p B c : ℝ) (hp : 0 < p) (hB : 0 < B) (hc : 0 < c)
    (hTail : ∀ t : ℝ, 1 ≤ t → P {ω | t ≤ Y ω} ≤
      ENNReal.ofReal (B * Real.exp (-c * t))) :
    (∫⁻ ω, ENNReal.ofReal (Y ω ^ p) ∂P) ≤
      ENNReal.ofReal (1 + B * c ^ (-p) * Real.Gamma (p + 1)) := by
  let T : ℝ → ℝ≥0∞ := fun t => P {ω | t ≤ Y ω}
  let w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (t ^ (p - 1))
  have hLayer := lintegral_rpow_eq_lintegral_meas_le_mul P hYnn hY hp
  have hLowPoint : ∀ t ∈ Ioc (0 : ℝ) 1, T t * w t ≤ w t := by
    intro t ht
    have hprob : T t ≤ 1 := by
      dsimp [T]
      calc
        P {ω | t ≤ Y ω} ≤ P Set.univ := measure_mono (Set.subset_univ _)
        _ = 1 := measure_univ
    calc
      T t * w t ≤ 1 * w t := by gcongr
      _ = w t := one_mul _
  have hLow : ∫⁻ t in Ioc (0 : ℝ) 1, T t * w t ∂volume ≤ ENNReal.ofReal (1 / p) := by
    calc
      ∫⁻ t in Ioc (0 : ℝ) 1, T t * w t ∂volume ≤
          ∫⁻ t in Ioc (0 : ℝ) 1, w t ∂volume :=
        setLIntegral_mono' measurableSet_Ioc hLowPoint
      _ = ENNReal.ofReal (1 / p) := by
        simpa [w] using lintegral_ofReal_rpow_Ioc_one p hp
  let q : ℝ → ℝ := fun t => B * (t ^ (p - 1) * Real.exp (-c * t))
  have hqInt : IntegrableOn q (Ioi 0) := by
    have hbase : IntegrableOn (fun t : ℝ => t ^ (p - 1) * Real.exp (-c * t)) (Ioi 0) :=
      by
        simpa only [Real.rpow_one] using
          (integrableOn_rpow_mul_exp_neg_mul_rpow (s := p - 1) (p := 1) (b := c)
            (by linarith) one_pos hc)
    simpa only [IntegrableOn, q] using hbase.const_mul B
  have hqnn : 0 ≤ᵐ[volume.restrict (Ioi 0)] q := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp [q]
    exact mul_nonneg hB.le
      (mul_nonneg (Real.rpow_nonneg (le_of_lt ht) _) (Real.exp_nonneg _))
  have hqIntegral : ∫ t in Ioi (0 : ℝ), q t ∂volume =
      B * c ^ (-p) * Real.Gamma p := by
    rw [show q = fun t => B * (t ^ (p - 1) * Real.exp (-c * t)) by rfl,
      integral_const_mul]
    simp_rw [neg_mul]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi hp hc]
    rw [one_div, Real.inv_rpow hc.le, ← Real.rpow_neg hc.le]
    ring
  have hqLIntegral : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q t) ∂volume =
      ENNReal.ofReal (B * c ^ (-p) * Real.Gamma p) := by
    calc
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q t) ∂volume =
          ENNReal.ofReal (∫ t in Ioi (0 : ℝ), q t ∂volume) :=
        (ofReal_integral_eq_lintegral_ofReal hqInt hqnn).symm
      _ = ENNReal.ofReal (B * c ^ (-p) * Real.Gamma p) := by rw [hqIntegral]
  have hHighPoint : ∀ t ∈ Ioi (1 : ℝ), T t * w t ≤ ENNReal.ofReal (q t) := by
    intro t ht
    have htail := hTail t (le_of_lt ht)
    dsimp [T, w, q]
    calc
      P {ω | t ≤ Y ω} * ENNReal.ofReal (t ^ (p - 1)) ≤
          ENNReal.ofReal (B * Real.exp (-c * t)) * ENNReal.ofReal (t ^ (p - 1)) := by
        gcongr
      _ = ENNReal.ofReal (q t) := by
        calc
          _ = ENNReal.ofReal ((B * Real.exp (-c * t)) * t ^ (p - 1)) :=
            (ENNReal.ofReal_mul (mul_nonneg hB.le (Real.exp_nonneg _))).symm
          _ = ENNReal.ofReal (q t) := by
            congr 1
            dsimp [q]
            ring
  have hHigh : ∫⁻ t in Ioi (1 : ℝ), T t * w t ∂volume ≤
      ENNReal.ofReal (B * c ^ (-p) * Real.Gamma p) := by
    calc
      ∫⁻ t in Ioi (1 : ℝ), T t * w t ∂volume ≤
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (q t) ∂volume :=
        setLIntegral_mono' measurableSet_Ioi hHighPoint
      _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (q t) ∂volume :=
        lintegral_mono_set (Ioi_subset_Ioi (by norm_num))
      _ = ENNReal.ofReal (B * c ^ (-p) * Real.Gamma p) := hqLIntegral
  have hcover : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := by
    intro t ht
    by_cases h : t ≤ 1
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr (lt_of_not_ge h)
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) := by
    rw [disjoint_left]
    intro t ht₁ ht₂
    exact (not_lt_of_ge ht₁.2) ht₂
  have hIntegral : ∫⁻ t in Ioi (0 : ℝ), T t * w t ∂volume ≤
      ENNReal.ofReal (1 / p) + ENNReal.ofReal (B * c ^ (-p) * Real.Gamma p) := by
    calc
      ∫⁻ t in Ioi (0 : ℝ), T t * w t ∂volume ≤
          ∫⁻ t in Ioc (0 : ℝ) 1 ∪ Ioi 1, T t * w t ∂volume :=
        lintegral_mono_set hcover
      _ = ∫⁻ t in Ioc (0 : ℝ) 1, T t * w t ∂volume +
            ∫⁻ t in Ioi 1, T t * w t ∂volume :=
        lintegral_union measurableSet_Ioi hdisj
      _ ≤ ENNReal.ofReal (1 / p) + ENNReal.ofReal (B * c ^ (-p) * Real.Gamma p) :=
        add_le_add hLow hHigh
  have hGamma := Real.Gamma_add_one (ne_of_gt hp)
  have hbound : ENNReal.ofReal p *
      (ENNReal.ofReal (1 / p) + ENNReal.ofReal (B * c ^ (-p) * Real.Gamma p)) ≤
        ENNReal.ofReal (1 + B * c ^ (-p) * Real.Gamma (p + 1)) := by
    rw [← ENNReal.ofReal_add (by positivity : 0 ≤ 1 / p)
      (by positivity : 0 ≤ B * c ^ (-p) * Real.Gamma p)]
    rw [← ENNReal.ofReal_mul hp.le]
    rw [hGamma]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    norm_num
  rw [hLayer]
  calc
    ENNReal.ofReal p * ∫⁻ t in Ioi 0, T t * w t ∂volume ≤
        ENNReal.ofReal p * (ENNReal.ofReal (1 / p) +
          ENNReal.ofReal (B * c ^ (-p) * Real.Gamma p)) := by gcongr
    _ ≤ ENNReal.ofReal (1 + B * c ^ (-p) * Real.Gamma (p + 1)) := hbound

private lemma rpow_threshold_iff (A κ t x : ℝ) (hA : 0 < A) (hκ : 0 < κ)
    (ht : 0 < t) (hx : 0 ≤ x) :
    t ≤ (x / A) ^ κ⁻¹ ↔ A * t ^ κ ≤ x := by
  constructor
  · intro h
    have hpow : t ^ κ ≤ ((x / A) ^ κ⁻¹) ^ κ :=
      Real.rpow_le_rpow ht.le h hκ.le
    rw [Real.rpow_inv_rpow (div_nonneg hx hA.le) hκ.ne'] at hpow
    simpa [mul_comm] using (le_div_iff₀ hA).mp hpow
  · intro h
    have hdiv : t ^ κ ≤ x / A := by
      apply (le_div_iff₀ hA).2
      simpa [mul_comm] using h
    have hpow : t ^ κ ≤ ((x / A) ^ κ⁻¹) ^ κ := by
      rwa [Real.rpow_inv_rpow (div_nonneg hx hA.le) hκ.ne']
    exact (Real.rpow_le_rpow_iff ht.le
      (Real.rpow_nonneg (div_nonneg hx hA.le) _) hκ).mp hpow

private lemma rpow_exp_tail_scalar_bound (M C t a : ℝ) (hM : 0 < M) (hC : 0 < C)
    (ht : 1 ≤ t) (ha : 0 < a) (hMC : Real.exp 1 * M ≤ C) :
    (M * a) ^ t ≤ Real.exp (-t) * (C * a) ^ t := by
  have hrat : M / C ≤ Real.exp (-1) := by
    rw [Real.exp_neg]
    apply (div_le_iff₀ hC).2
    calc
      M ≤ C / Real.exp 1 :=
        (le_div_iff₀ (Real.exp_pos 1)).2 (by simpa [mul_comm] using hMC)
      _ = (Real.exp 1)⁻¹ * C := by ring
  have hratpow : (M / C) ^ t ≤ Real.exp (-t) := by
    calc
      (M / C) ^ t ≤ (Real.exp (-1)) ^ t :=
        Real.rpow_le_rpow (by positivity) hrat (by linarith)
      _ = Real.exp (-t) := by
        rw [Real.rpow_def_of_pos (Real.exp_pos (-1)), Real.log_exp]
        congr 1
        ring
  have hfactor : (M * a) ^ t = (M / C) ^ t * (C * a) ^ t := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [hfactor]
  exact mul_le_mul_of_nonneg_right hratpow
    (Real.rpow_nonneg (mul_nonneg hC.le ha.le) t)

private lemma exp_tail_small_scalar_bound (r₀ C t : ℝ) (hC : Real.exp r₀ ≤ C)
    (ht : ¬r₀ ≤ t) : 1 ≤ C * Real.exp (-t) := by
  calc
    1 = Real.exp 0 := by simp
    _ ≤ Real.exp (r₀ - t) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp r₀ * Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
    _ ≤ C * Real.exp (-t) := mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)

private lemma exp_tail_moment_real_bound (κ B c r : ℝ) (hκ : 0 < κ) (hB : 0 < B)
    (hc : 0 < c) (hr : 1 ≤ r) :
    1 + B * c ^ (-(κ * r)) * Real.Gamma (κ * r + 1) ≤
      ((1 + 2 * B) * (1 + 2 * κ / c) ^ κ * r ^ κ) ^ r := by
  let p : ℝ := κ * r
  let D : ℝ := 1 + 2 * κ / c
  let K : ℝ := 1 + 2 * B
  have hp : 0 < p := by dsimp [p]; positivity
  have hp_eq : p = κ * r := rfl
  have hD1 : 1 ≤ D := by
    dsimp [D]
    exact le_add_of_nonneg_right (by positivity)
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hbase : 1 ≤ D * r := one_le_mul_of_one_le_of_one_le hD1 hr
  have hscaleCoeff : 2 * κ / c ≤ D := by dsimp [D]; linarith
  have hscaleBase : 2 * κ * r / c ≤ D * r := by
    calc
      2 * κ * r / c = (2 * κ / c) * r := by ring
      _ ≤ D * r := mul_le_mul_of_nonneg_right hscaleCoeff (by linarith)
  have hscalePow : c ^ (-p) * (2 * p) ^ p = (2 * κ * r / c) ^ p := by
    rw [Real.rpow_neg hc.le p, ← Real.inv_rpow hc.le, ← Real.mul_rpow
      (inv_nonneg.mpr hc.le) (by positivity : 0 ≤ 2 * p)]
    congr 1
    dsimp [p]
    field_simp
  have hGamma := gamma_succ_le_two_mul_two_rpow p hp
  have hGammaTerm : c ^ (-p) * Real.Gamma (p + 1) ≤ 2 * (D * r) ^ p := by
    calc
      c ^ (-p) * Real.Gamma (p + 1) ≤ c ^ (-p) * (2 * (2 * p) ^ p) :=
        mul_le_mul_of_nonneg_left hGamma (Real.rpow_nonneg hc.le _)
      _ = 2 * (2 * κ * r / c) ^ p := by
        calc
          _ = 2 * (c ^ (-p) * (2 * p) ^ p) := by ring
          _ = 2 * (2 * κ * r / c) ^ p := by rw [hscalePow]
      _ ≤ 2 * (D * r) ^ p := by
        gcongr
  have hpowerOne : 1 ≤ (D * r) ^ p := Real.one_le_rpow hbase hp.le
  have hBterm : B * c ^ (-p) * Real.Gamma (p + 1) ≤ 2 * B * (D * r) ^ p := by
    calc
      B * c ^ (-p) * Real.Gamma (p + 1) = B * (c ^ (-p) * Real.Gamma (p + 1)) := by ring
      _ ≤ B * (2 * (D * r) ^ p) := by gcongr
      _ = 2 * B * (D * r) ^ p := by ring
  have hbaseBound : 1 + B * c ^ (-p) * Real.Gamma (p + 1) ≤ K * (D * r) ^ p := by
    calc
      1 + B * c ^ (-p) * Real.Gamma (p + 1) ≤
          1 + 2 * B * (D * r) ^ p := by nlinarith [hBterm]
      _ ≤ K * (D * r) ^ p := by dsimp [K]; nlinarith [hpowerOne, hB.le]
  have hKpow : K ≤ K ^ r := by
    calc
      K = K ^ (1 : ℝ) := (Real.rpow_one K).symm
      _ ≤ K ^ r := Real.rpow_le_rpow_of_exponent_le hK1 hr
  have hprod : (D * r) ^ p = (D ^ κ * r ^ κ) ^ r := by
    rw [hp_eq, Real.rpow_mul (by positivity : 0 ≤ D * r) κ r,
      Real.mul_rpow (by positivity : 0 ≤ D) (by linarith : 0 ≤ r)]
  have htarget : (K * D ^ κ * r ^ κ) ^ r = K ^ r * (D * r) ^ p := by
    calc
      (K * D ^ κ * r ^ κ) ^ r = (K * (D ^ κ * r ^ κ)) ^ r := by congr 1; ring
      _ = K ^ r * (D ^ κ * r ^ κ) ^ r :=
        Real.mul_rpow (by positivity : 0 ≤ K) (by positivity)
      _ = K ^ r * (D * r) ^ p := by rw [← hprod]
  calc
    1 + B * c ^ (-p) * Real.Gamma (p + 1) ≤ K * (D * r) ^ p := hbaseBound
    _ ≤ K ^ r * (D * r) ^ p :=
      mul_le_mul_of_nonneg_right hKpow (Real.rpow_nonneg (by positivity : 0 ≤ D * r) p)
    _ = (K * D ^ κ * r ^ κ) ^ r := htarget.symm
    _ = ((1 + 2 * B) * (1 + 2 * κ / c) ^ κ * r ^ κ) ^ r := by
      dsimp [K, D]

/-- Vershynin's tail-to-moment estimate, by layer cake and an exponential tail. -/
theorem lintegral_rpow_le_of_tail (κ B c : ℝ) (hκ : 0 < κ) (hB : 0 < B)
    (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞), AEMeasurable X P → ∀ A : ℝ, 0 < A →
      (∀ t : ℝ, 1 ≤ t → P {ω | ENNReal.ofReal (A * t ^ κ) ≤ X ω} ≤
        ENNReal.ofReal (B * Real.exp (-c * t))) →
      ∀ r : ℝ, 1 ≤ r →
        (∫⁻ ω, X ω ^ r ∂P) ^ (1 / r) ≤ ENNReal.ofReal (C * A * r ^ κ) := by
  let C : ℝ := (1 + 2 * B) * (1 + 2 * κ / c) ^ κ
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro Ω hΩ P hP X hX A hA hTail r hr
  have hrpos : 0 < r := by linarith
  let Z : ℕ → Ω → ℝ≥0∞ := fun n ω => min (X ω) (ENNReal.ofReal (n : ℝ))
  let Y : ℕ → Ω → ℝ := fun n ω => ((Z n ω).toReal / A) ^ κ⁻¹
  have hZleX (n : ℕ) (ω : Ω) : Z n ω ≤ X ω := min_le_left _ _
  have hZtop (n : ℕ) (ω : Ω) : Z n ω ≠ ∞ := by
    dsimp [Z]
    exact ne_of_lt (lt_of_le_of_lt (min_le_right _ _) (ENNReal.ofReal_lt_top))
  have hZmeas (n : ℕ) : AEMeasurable (Z n) P := by
    dsimp [Z]
    exact hX.min measurable_const.aemeasurable
  have hYmeas (n : ℕ) : AEMeasurable (Y n) P := by
    dsimp [Y]
    let hToReal : AEMeasurable (fun ω => (Z n ω).toReal) P :=
      ENNReal.measurable_toReal.comp_aemeasurable (hZmeas n)
    exact ((Real.continuous_rpow_const (inv_nonneg.mpr hκ.le)).measurable.comp
      (measurable_id.div_const A)).comp_aemeasurable hToReal
  have hYnn (n : ℕ) : 0 ≤ᵐ[P] Y n := by
    filter_upwards with ω
    dsimp [Y]
    exact Real.rpow_nonneg (div_nonneg ENNReal.toReal_nonneg hA.le) _
  have hZsup (ω : Ω) : (⨆ n, Z n ω) = X ω := by
    apply le_antisymm
    · exact iSup_le fun n => hZleX n ω
    · by_cases htop : X ω = ∞
      · simpa [Z, htop] using (ENNReal.iSup_natCast : (⨆ n : ℕ, (n : ℝ≥0∞)) = ∞)
      · let N : ℕ := Nat.ceil (X ω).toReal
        have hceil : (X ω).toReal ≤ (N : ℝ) := by
          dsimp [N]
          exact Nat.le_ceil _
        have hXN : X ω ≤ ENNReal.ofReal (N : ℝ) := by
          rw [← ENNReal.ofReal_toReal htop]
          exact ENNReal.ofReal_le_ofReal hceil
        have hZN : Z N ω = X ω := by
          dsimp [Z]
          exact min_eq_left hXN
        exact le_iSup_of_le N (by rw [hZN])
  have hYevent (n : ℕ) (t : ℝ) (ht : 1 ≤ t) (ω : Ω) :
      (t ≤ Y n ω) ↔ ENNReal.ofReal (A * t ^ κ) ≤ Z n ω := by
    have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
    rw [ENNReal.ofReal_le_iff_le_toReal (hZtop n ω)]
    exact (rpow_threshold_iff A κ t (Z n ω).toReal hA hκ htpos
      ENNReal.toReal_nonneg)
  have hYtail (n : ℕ) (t : ℝ) (ht : 1 ≤ t) :
      P {ω | t ≤ Y n ω} ≤ ENNReal.ofReal (B * Real.exp (-c * t)) := by
    apply (measure_mono ?_).trans (hTail t ht)
    intro ω hω
    exact (hYevent n t ht ω).mp hω |>.trans (hZleX n ω)
  have hYmoment (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (Y n ω ^ (κ * r)) ∂P ≤
        ENNReal.ofReal (1 + B * c ^ (-(κ * r)) * Real.Gamma (κ * r + 1)) := by
    exact lintegral_rpow_le_of_exp_tail P (Y n) (hYmeas n) (hYnn n) (κ * r) B c
      (mul_pos hκ hrpos) hB hc (hYtail n)
  have hScalar := exp_tail_moment_real_bound κ B c r hκ hB hc hr
  have hScalar' : 1 + B * c ^ (-(κ * r)) * Real.Gamma (κ * r + 1) ≤
      (C * r ^ κ) ^ r := by
    simpa [C, mul_assoc, mul_left_comm, mul_comm] using hScalar
  have hZmoment (n : ℕ) :
      ∫⁻ ω, Z n ω ^ r ∂P ≤ ENNReal.ofReal ((A * C * r ^ κ) ^ r) := by
    have hPoint (ω : Ω) : Z n ω ^ r =
        ENNReal.ofReal (A ^ r) * ENNReal.ofReal (Y n ω ^ (κ * r)) := by
      have hz : 0 ≤ (Z n ω).toReal := ENNReal.toReal_nonneg
      have hyPow : Y n ω ^ (κ * r) = ((Z n ω).toReal / A) ^ r := by
        dsimp [Y]
        rw [Real.rpow_mul (by positivity : 0 ≤ ((Z n ω).toReal / A) ^ κ⁻¹) κ r]
        rw [Real.rpow_inv_rpow (div_nonneg hz hA.le) hκ.ne']
      have hfactor : (Z n ω).toReal = A * ((Z n ω).toReal / A) := by
        field_simp
      have hfactorpow : (Z n ω).toReal ^ r =
          (A * ((Z n ω).toReal / A)) ^ r := by
        exact congrArg (fun z : ℝ => z ^ r) hfactor
      have hreal : (Z n ω).toReal ^ r = A ^ r * Y n ω ^ (κ * r) := by
        calc
          (Z n ω).toReal ^ r = (A * ((Z n ω).toReal / A)) ^ r := hfactorpow
          _ = A ^ r * ((Z n ω).toReal / A) ^ r :=
            Real.mul_rpow hA.le (div_nonneg hz hA.le)
          _ = A ^ r * Y n ω ^ (κ * r) := by rw [← hyPow]
      rw [← ENNReal.ofReal_toReal (hZtop n ω)]
      rw [ENNReal.ofReal_rpow_of_nonneg hz (le_trans zero_le_one hr)]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le r)]
      rw [hreal]
    calc
      ∫⁻ ω, Z n ω ^ r ∂P =
          ∫⁻ ω, ENNReal.ofReal (A ^ r) * ENNReal.ofReal (Y n ω ^ (κ * r)) ∂P := by
        apply lintegral_congr
        exact hPoint
      _ = ENNReal.ofReal (A ^ r) *
          ∫⁻ ω, ENNReal.ofReal (Y n ω ^ (κ * r)) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (A ^ r) *
          ENNReal.ofReal (1 + B * c ^ (-(κ * r)) * Real.Gamma (κ * r + 1)) := by
        gcongr
        exact hYmoment n
      _ ≤ ENNReal.ofReal (A ^ r) * ENNReal.ofReal ((C * r ^ κ) ^ r) := by
        gcongr
      _ = ENNReal.ofReal ((A * C * r ^ κ) ^ r) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hA.le r)]
        congr 1
        calc
          A ^ r * (C * r ^ κ) ^ r = (A * (C * r ^ κ)) ^ r :=
            (Real.mul_rpow hA.le
              (mul_nonneg hC.le (Real.rpow_nonneg (le_trans zero_le_one hr) κ))).symm
          _ = (A * C * r ^ κ) ^ r := by congr 1; ring
  have hZpowMeas (n : ℕ) : AEMeasurable (fun ω => Z n ω ^ r) P :=
    (hZmeas n).pow_const r
  have hZmono : ∀ᵐ ω ∂P, Monotone fun n => Z n ω ^ r := by
    filter_upwards with ω
    intro n m hnm
    exact ENNReal.rpow_le_rpow
      (min_le_min_left (X ω) (ENNReal.ofReal_le_ofReal (by exact_mod_cast hnm)))
      (le_trans zero_le_one hr)
  have hXmoment :
      ∫⁻ ω, X ω ^ r ∂P ≤ ENNReal.ofReal ((A * C * r ^ κ) ^ r) := by
    have hlim : ∫⁻ ω, X ω ^ r ∂P = ⨆ n, ∫⁻ ω, Z n ω ^ r ∂P := by
      calc
        ∫⁻ ω, X ω ^ r ∂P = ∫⁻ ω, (⨆ n, Z n ω) ^ r ∂P := by
          apply lintegral_congr
          intro ω
          rw [hZsup ω]
        _ = ∫⁻ ω, ⨆ n, Z n ω ^ r ∂P := by
          congr 1
          funext ω
          exact ENNReal.iSup_rpow_of_pos hrpos _
        _ = ⨆ n, ∫⁻ ω, Z n ω ^ r ∂P := lintegral_iSup' hZpowMeas hZmono
    rw [hlim]
    exact iSup_le fun n => hZmoment n
  have hroot : (∫⁻ ω, X ω ^ r ∂P) ^ (1 / r) ≤ ENNReal.ofReal (A * C * r ^ κ) := by
    have hPower : ∫⁻ ω, X ω ^ r ∂P ≤ ENNReal.ofReal (A * C * r ^ κ) ^ r := by
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos (mul_pos hA hC)
        (Real.rpow_pos_of_pos (zero_lt_one.trans_le hr) κ))]
      simpa [mul_assoc, mul_left_comm, mul_comm] using hXmoment
    simpa [one_div] using (ENNReal.rpow_inv_le_iff hrpos).2 hPower
  simpa [mul_assoc, mul_left_comm, mul_comm] using hroot

/-- Moments imply an exponential tail (the moment–tail equivalence of [Ver18]). -/
theorem tail_of_lintegral_rpow_le (κ M r₀ : ℝ) (hκ : 0 < κ) (hM : 0 < M)
    (hr₀ : 1 ≤ r₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞), AEMeasurable X P →
      (∀ r : ℝ, r₀ ≤ r →
        (∫⁻ ω, X ω ^ r ∂P) ^ (1 / r) ≤ ENNReal.ofReal (M * r ^ κ)) →
      ∀ t : ℝ, 0 < t → P {ω | ENNReal.ofReal (C * t ^ κ) < X ω} ≤
        ENNReal.ofReal (C * Real.exp (-t)) := by
  let C : ℝ := max 1 (max (Real.exp r₀) (Real.exp 1 * M))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCsmall : Real.exp r₀ ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hClarge : Real.exp 1 * M ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hC1, ?_⟩
  intro Ω hΩ P hP X hX hMom t ht
  by_cases htr : r₀ ≤ t
  · have ht1 : 1 ≤ t := hr₀.trans htr
    have htpos : 0 < t := ht
    let a : ℝ := t ^ κ
    have ha1 : 1 ≤ a := Real.one_le_rpow ht1 hκ.le
    have ha : 0 < a := lt_of_lt_of_le zero_lt_one ha1
    have hroot := hMom t htr
    have hmoment : (∫⁻ ω, X ω ^ t ∂P) ≤ ENNReal.ofReal (M * a) ^ t := by
      have hroot' : (∫⁻ ω, X ω ^ t ∂P) ^ t⁻¹ ≤ ENNReal.ofReal (M * a) := by
        simpa [a, one_div] using hroot
      exact (ENNReal.rpow_inv_le_iff htpos).1 hroot'
    let ε : ℝ≥0∞ := ENNReal.ofReal (C * a)
    have hεpos : 0 < ε := ENNReal.ofReal_pos.2 (mul_pos hCpos ha)
    have hεtop : ε ≠ ∞ := by simp [ε]
    have hεpow : ε ^ t = ENNReal.ofReal ((C * a) ^ t) :=
      ENNReal.ofReal_rpow_of_pos (mul_pos hCpos ha)
    have hεpowpos : ε ^ t ≠ 0 := by
      rw [hεpow]
      exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (mul_pos hCpos ha) t)).ne'
    have hεpowtop : ε ^ t ≠ ∞ := by rw [hεpow]; simp
    have hmark := meas_ge_le_lintegral_div (hX.pow_const t) hεpowpos hεpowtop
    have hsubset : {ω | ε < X ω} ⊆ {ω | ε ^ t ≤ X ω ^ t} := by
      intro ω hω
      exact ENNReal.rpow_le_rpow hω.le (by positivity : 0 ≤ t)
    have hprob := (measure_mono hsubset).trans hmark
    have hscale := rpow_exp_tail_scalar_bound M C t a hM hCpos ht1 ha hClarge
    have hscale' : ENNReal.ofReal (M * a) ^ t ≤
        ENNReal.ofReal (Real.exp (-t)) * ε ^ t := by
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos hM ha), hεpow]
      rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hscale
    have htailExp : P {ω | ε < X ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
      calc
        P {ω | ε < X ω} ≤ (∫⁻ ω, X ω ^ t ∂P) / ε ^ t := hprob
        _ ≤ ENNReal.ofReal (Real.exp (-t)) := by
          apply (ENNReal.div_le_iff hεpowpos hεpowtop).2
          exact hmoment.trans hscale'
    have htail : P {ω | ε < X ω} ≤ ENNReal.ofReal (C * Real.exp (-t)) := by
      apply htailExp.trans
      simpa using ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hC1 (Real.exp_nonneg (-t)))
    simpa [ε, a] using htail
  · have hsmall : 1 ≤ C * Real.exp (-t) := by
      exact exp_tail_small_scalar_bound r₀ C t hCsmall (by assumption)
    calc
      P {ω | ENNReal.ofReal (C * t ^ κ) < X ω} ≤ P Set.univ :=
        measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C * Real.exp (-t)) := by
        simpa using ENNReal.ofReal_le_ofReal hsmall

/-- Countable Minkowski inequality, by finite `L^r` sums and monotone convergence. -/
theorem lintegral_tsum_rpow_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ)
    (hr : 1 ≤ r) (X : ℕ → Ω → ℝ≥0∞) (hX : ∀ n, AEMeasurable (X n) P) :
    (∫⁻ ω, (∑' n, X n ω) ^ r ∂P) ^ (1 / r) ≤
      ∑' n, (∫⁻ ω, X n ω ^ r ∂P) ^ (1 / r) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  let Nsum : ℕ → Ω → ℝ≥0∞ := fun N ω => ∑ n ∈ Finset.range N, X n ω
  let Q : ℕ → ℝ≥0∞ := fun n => (∫⁻ ω, X n ω ^ r ∂P) ^ (1 / r)
  have hNmeas (N : ℕ) : AEMeasurable (Nsum N) P := by
    dsimp [Nsum]
    exact (Finset.range N).aemeasurable_fun_sum fun n _ => hX n
  have hNpowMeas (N : ℕ) : AEMeasurable (fun ω => Nsum N ω ^ r) P :=
    (hNmeas N).pow_const r
  have hpartial (N : ℕ) :
      (∫⁻ ω, Nsum N ω ^ r ∂P) ^ (1 / r) ≤ ∑ n ∈ Finset.range N, Q n := by
    have hsum := eLpNorm'_sum_le (s := Finset.range N)
      (fun n _ => (hX n).aestronglyMeasurable) hr
    calc
      (∫⁻ ω, Nsum N ω ^ r ∂P) ^ (1 / r) =
          eLpNorm' (fun ω => ∑ n ∈ Finset.range N, X n ω) r P := by
        simp [Nsum, eLpNorm'_eq_lintegral_enorm, enorm_eq_self, one_div]
      _ ≤ ∑ n ∈ Finset.range N, eLpNorm' (X n) r P := by
        convert hsum using 1
        congr 1
        funext ω
        simp
      _ = ∑ n ∈ Finset.range N, Q n := by
        apply Finset.sum_congr rfl
        intro n hn
        simp [Q, eLpNorm'_eq_lintegral_enorm, enorm_eq_self]
  have hpartialPow (N : ℕ) :
      ∫⁻ ω, Nsum N ω ^ r ∂P ≤ (∑ n ∈ Finset.range N, Q n) ^ r := by
    have hroot : (∫⁻ ω, Nsum N ω ^ r ∂P) ^ r⁻¹ ≤
        ∑ n ∈ Finset.range N, Q n := by
      simpa [one_div] using hpartial N
    exact (ENNReal.rpow_inv_le_iff hrpos).1 hroot
  have hsucc (ω : Ω) (N : ℕ) : Nsum N ω ≤ Nsum (N + 1) ω := by
    dsimp [Nsum]
    rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right bot_le
  have hNmono : ∀ᵐ ω ∂P, Monotone fun N => Nsum N ω := by
    filter_upwards with ω
    intro N M hNM
    induction M, hNM using Nat.le_induction with
    | base => exact le_rfl
    | succ M hNM ih => exact ih.trans (hsucc ω M)
  have hNpowMono : ∀ᵐ ω ∂P, Monotone fun N => Nsum N ω ^ r := by
    filter_upwards [hNmono] with ω hω N M hNM
    exact ENNReal.rpow_le_rpow (hω hNM) (le_trans zero_le_one hr)
  have hcofinal : ∀ s : Finset ℕ, ∃ N, s ⊆ Finset.range N := by
    intro s
    refine ⟨s.sup id + 1, ?_⟩
    intro n hn
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun i : ℕ => i) hn))
  have hNsum (ω : Ω) : (∑' n, X n ω) = ⨆ N, Nsum N ω := by
    simpa [Nsum] using (tsum_eq_iSup_sum' (fun N : ℕ => Finset.range N) hcofinal
      (f := fun n => X n ω))
  have hlimit :
      ∫⁻ ω, (∑' n, X n ω) ^ r ∂P = ⨆ N, ∫⁻ ω, Nsum N ω ^ r ∂P := by
    calc
      ∫⁻ ω, (∑' n, X n ω) ^ r ∂P = ∫⁻ ω, (⨆ N, Nsum N ω) ^ r ∂P := by
        apply lintegral_congr
        intro ω
        rw [hNsum ω]
      _ = ∫⁻ ω, ⨆ N, Nsum N ω ^ r ∂P := by
        congr 1
        funext ω
        exact ENNReal.iSup_rpow_of_pos hrpos _
      _ = ⨆ N, ∫⁻ ω, Nsum N ω ^ r ∂P := lintegral_iSup' hNpowMeas hNpowMono
  have hsumPow :
      ∫⁻ ω, (∑' n, X n ω) ^ r ∂P ≤ (∑' n, Q n) ^ r := by
    rw [hlimit]
    apply iSup_le
    intro N
    apply (hpartialPow N).trans
    apply ENNReal.rpow_le_rpow _ (le_trans zero_le_one hr)
    calc
      ∑ n ∈ Finset.range N, Q n ≤ ⨆ s : Finset ℕ, ∑ n ∈ s, Q n :=
        le_iSup_of_le (Finset.range N) le_rfl
      _ = ∑' n, Q n := tsum_eq_iSup_sum.symm
  simpa [Q, one_div] using (ENNReal.rpow_inv_le_iff hrpos).2 hsumPow

/-- Hölder in time followed by Tonelli gives the stated integral Minkowski bound. -/
theorem lintegral_rpow_setLIntegral_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [SFinite P] (r : ℝ) (hr : 1 ≤ r) (s t : ℝ) (g : ℝ → Ω → ℝ≥0∞)
    (hg : AEMeasurable (Function.uncurry g) ((volume.restrict (Set.Icc s t)).prod P))
    (M : ℝ≥0∞) (hM : ∀ τ ∈ Set.Icc s t, ∫⁻ ω, g τ ω ^ r ∂P ≤ M ^ r) :
    (∫⁻ ω, (∫⁻ τ in Set.Icc s t, g τ ω) ^ r ∂P) ^ (1 / r) ≤
      ENNReal.ofReal (t - s) * M := by
  by_cases hst : s ≤ t
  · let μ : Measure ℝ := volume.restrict (Set.Icc s t)
    let L : ℝ≥0∞ := ENNReal.ofReal (t - s)
    have hμuniv : μ Set.univ = L := by
      simp [μ, L, Real.volume_Icc]
    have hProduct :
        ∫⁻ ω, ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume ∂P ≤ L * M ^ r := by
      have hpowJoint : AEMeasurable (Function.uncurry fun τ ω => g τ ω ^ r) (μ.prod P) := by
        change AEMeasurable (fun z : ℝ × Ω => g z.1 z.2 ^ r) (μ.prod P)
        exact hg.pow_const r
      calc
        ∫⁻ ω, ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume ∂P =
            ∫⁻ τ in Set.Icc s t, ∫⁻ ω, g τ ω ^ r ∂P ∂volume :=
          (lintegral_lintegral_swap hpowJoint).symm
        _ ≤ ∫⁻ τ in Set.Icc s t, M ^ r ∂volume :=
          setLIntegral_mono' measurableSet_Icc fun τ hτ => hM τ hτ
        _ = L * M ^ r := by
          rw [setLIntegral_const]
          simp [L, Real.volume_Icc, mul_comm]
    by_cases hrEq : r = 1
    · subst r
      simpa [L, one_div] using hProduct
    · have hrgt : 1 < r := lt_of_le_of_ne hr (Ne.symm hrEq)
      have hrpos : 0 < r := zero_lt_one.trans_le hr
      have hrnonneg : 0 ≤ r := le_trans zero_le_one hr
      let p : ℝ := r / (r - 1)
      have hrden : 0 < r - 1 := by linarith
      have hp : 1 < p := by
        dsimp [p]
        rw [lt_div_iff₀ hrden]
        nlinarith
      have hpq : p.HolderConjugate r := by
        apply (Real.holderConjugate_iff_eq_conjExponent hp).2
        dsimp [p]
        field_simp [ne_of_gt hrden]
        ring
      have hpinv : (1 / p) * r = r - 1 := by
        dsimp [p]
        field_simp [ne_of_gt hrden]
      have hrinv : (1 / r) * r = 1 := by
        field_simp [ne_of_gt hrpos]
      have hSection :
          ∀ᵐ ω ∂P, AEMeasurable (fun τ => g τ ω) μ := by
        obtain ⟨G, hGmeas, hGeq⟩ := hg.prod_swap
        have hEq : (fun z : Ω × ℝ => g z.2 z.1) =ᵐ[P.prod μ] G := by
          simpa [Function.uncurry] using hGeq
        have hFub : ∀ᵐ ω ∂P, ∀ᵐ τ ∂μ, g τ ω = G (ω, τ) :=
          Measure.ae_ae_of_ae_prod hEq
        filter_upwards [hFub] with ω hω
        have hGsection : Measurable (fun τ : ℝ => G (ω, τ)) := by fun_prop
        exact hGsection.aemeasurable.congr (Filter.EventuallyEq.symm hω)
      have hHolderPoint (ω : Ω) (hsec : AEMeasurable (fun τ => g τ ω) μ) :
          (∫⁻ τ in Set.Icc s t, g τ ω ∂volume) ^ r ≤
            L ^ (r - 1) * ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume := by
        have hHolder := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
          (f := fun _ : ℝ => (1 : ℝ≥0∞)) (g := fun τ => g τ ω)
          aemeasurable_const hsec
        have hOne : ∫⁻ τ, (1 : ℝ≥0∞) ^ p ∂μ = L := by
          simp [hμuniv]
        have hHolder' :
            ∫⁻ τ in Set.Icc s t, g τ ω ∂volume ≤
              L ^ (1 / p) * (∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume) ^ (1 / r) := by
          simpa [μ, hOne, one_mul] using hHolder
        calc
          (∫⁻ τ in Set.Icc s t, g τ ω ∂volume) ^ r ≤
              (L ^ (1 / p) *
                (∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume) ^ (1 / r)) ^ r :=
            ENNReal.rpow_le_rpow hHolder' hrnonneg
          _ = L ^ (r - 1) * ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume := by
            rw [ENNReal.mul_rpow_of_nonneg _ _ hrnonneg,
              ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hpinv, hrinv,
              ENNReal.rpow_one]
      have hLtop : L ≠ ∞ := by simp [L]
      have hLpowTop : L ^ (r - 1) ≠ ∞ :=
        ENNReal.rpow_ne_top_of_nonneg (by linarith) hLtop
      have hHolderAE :
          ∀ᵐ ω ∂P,
            (∫⁻ τ in Set.Icc s t, g τ ω ∂volume) ^ r ≤
              L ^ (r - 1) * ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume := by
        filter_upwards [hSection] with ω hsec
        exact hHolderPoint ω hsec
      have hIntBound :
          ∫⁻ ω, (∫⁻ τ in Set.Icc s t, g τ ω ∂volume) ^ r ∂P ≤
            L ^ (r - 1) * ∫⁻ ω, ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume ∂P := by
        calc
          ∫⁻ ω, (∫⁻ τ in Set.Icc s t, g τ ω ∂volume) ^ r ∂P ≤
              ∫⁻ ω, L ^ (r - 1) *
                ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume ∂P := lintegral_mono_ae hHolderAE
          _ = L ^ (r - 1) *
              ∫⁻ ω, ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume ∂P :=
            lintegral_const_mul' _ _ hLpowTop
      have hLmul : L ^ (r - 1) * L = L ^ r := by
        calc
          L ^ (r - 1) * L = L ^ (r - 1) * L ^ (1 : ℝ) := by simp
          _ = L ^ ((r - 1) + 1) :=
            (ENNReal.rpow_add_of_nonneg (r - 1) 1 (by linarith)
              (by norm_num : 0 ≤ (1 : ℝ))).symm
          _ = L ^ r := by congr 1; ring
      have hPower :
          ∫⁻ ω, (∫⁻ τ in Set.Icc s t, g τ ω ∂volume) ^ r ∂P ≤ (L * M) ^ r := by
        calc
          ∫⁻ ω, (∫⁻ τ in Set.Icc s t, g τ ω ∂volume) ^ r ∂P ≤
              L ^ (r - 1) * ∫⁻ ω, ∫⁻ τ in Set.Icc s t, g τ ω ^ r ∂volume ∂P :=
            hIntBound
          _ ≤ L ^ (r - 1) * (L * M ^ r) :=
            mul_le_mul_of_nonneg_left hProduct (by positivity)
          _ = L ^ r * M ^ r := by rw [← mul_assoc, hLmul]
          _ = (L * M) ^ r := (ENNReal.mul_rpow_of_nonneg L M hrnonneg).symm
      have hroot := (ENNReal.rpow_inv_le_iff hrpos).2 hPower
      simpa [L, one_div] using hroot
  · have hts : t < s := lt_of_not_ge hst
    have hrpos : 0 < r := zero_lt_one.trans_le hr
    simp [Set.Icc_eq_empty_of_lt hts, hrpos, one_div]

end InfiniteVolume
