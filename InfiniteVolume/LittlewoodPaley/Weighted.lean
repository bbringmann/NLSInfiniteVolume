module

public import InfiniteVolume.LittlewoodPaley.Operators
public import InfiniteVolume.LittlewoodPaley.Derivatives
public import InfiniteVolume.LittlewoodPaley.Norms
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import InfiniteVolume.LittlewoodPaley.Reproducing
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weighted norms and the frequency-truncated localized mass

The weighted supremum `‖w f‖_{L^∞}`, the weight `σ_R(x) = e^{-⟨x/R⟩}` (prelim:eq-sigma,
lines 323–325), the weighted `L²` norm `‖√σ_R f‖_{L²}` and the mass
`M_R(f) = ∫ |P_{≤R} f|² σ_R` (intro:eq-MR, lines 116–118; difference:eq-mass-sigma,
lines 1479–1482).

Junk-value conventions: `weightedSup` is a pointwise supremum (not an essential supremum) and
truncates negative weights to `0` through `ENNReal.ofReal`; `sigmaL2 R f = ⊤` when `f` is not
a.e. strongly measurable (Mathlib's `eLpNorm`), so the lemmas assume measurability; `sigmaWeight 0`
is the constant `e^{-1}` (lemmas assume `R ≥ 10` or `0 < R`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

/-- `‖w f‖_{L^∞(ℝ)}` for a weight `w`, as a pointwise supremum in `[0, ∞]`. -/
noncomputable def weightedSup (w : ℝ → ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ x : ℝ, ENNReal.ofReal (w x) * ‖f x‖ₑ

/-- `σ_R(x) = exp(-⟨x/R⟩)` (prelim:eq-sigma, lines 323–325). -/
noncomputable def sigmaWeight (R x : ℝ) : ℝ := Real.exp (-jp (x / R))

/-- `‖√σ_R f‖_{L²(ℝ)}`. -/
noncomputable def sigmaL2 (R : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  eLpNorm f 2 (volume.withDensity fun x ↦ ENNReal.ofReal (sigmaWeight R x))

/-- `M_R(f) = ∫ |P_{≤R} f|² σ_R dx` (intro:eq-MR, lines 116–118; difference:eq-mass-sigma,
lines 1479–1482), in `[0, ∞]`. -/
noncomputable def weightedMass (R : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ‖lowPass R f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x)

end InfiniteVolume

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma aestronglyMeasurable_lowPass (R : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) : AEStronglyMeasurable (lowPass R f) volume := by
  have hkernel : Continuous fun p : ℝ × ℝ => lpKernel R (p.1 - p.2) := by
    have hcont : Continuous (lpKernel R) := by
      change Continuous fun z : ℝ => (R : ℂ) * lpKernelOne (R * z)
      fun_prop
    exact hcont.comp (continuous_fst.sub continuous_snd)
  have hprod : AEStronglyMeasurable
      (fun p : ℝ × ℝ => lpKernel R (p.1 - p.2) * f p.2) (volume.prod volume) :=
    hkernel.aestronglyMeasurable.mul hf.comp_snd
  have hmeas := hprod.integral_prod_right'
  have hEq : (fun x : ℝ => ∫ y : ℝ, lpKernel R (x - y) * f y) = lowPass R f := by
    funext x
    rfl
  rw [← hEq]
  exact hmeas

theorem weightedMass_eq_sigmaL2_sq (R : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) :
    weightedMass R f = sigmaL2 R (lowPass R f) ^ 2 := by
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (sigmaWeight R x)
  have hd : Measurable d := by
    apply ENNReal.measurable_ofReal.comp
    apply (Real.continuous_exp.comp ?_).measurable
    have hjp : Continuous jp := by fun_prop [jp]
    exact (hjp.comp (continuous_id.div_const R)).neg
  have hdFinite : ∀ᵐ x ∂volume, d x < ∞ := by
    filter_upwards with x
    simp only [d, ENNReal.ofReal_lt_top]
  have hlow : AEStronglyMeasurable (lowPass R f) volume :=
    aestronglyMeasurable_lowPass R f hf
  have hlow' : AEStronglyMeasurable (lowPass R f) (volume.withDensity d) :=
    hlow.mono_ac (withDensity_absolutelyContinuous volume d)
  have hnorm : sigmaL2 R (lowPass R f) =
      (∫⁻ x, ‖lowPass R f x‖ₑ ^ (2 : ℝ) ∂(volume.withDensity d)) ^ (1 / 2 : ℝ) := by
    change eLpNorm (lowPass R f) 2 (volume.withDensity d) = _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.coe_ne_top hlow']
    norm_num
  have hpow (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [weightedMass, hnorm, hpow]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume hd hdFinite]
  apply lintegral_congr
  intro x
  simp [d, mul_comm]

theorem abs_deriv_sigmaWeight_le (R : ℝ) (hR : 0 < R) (x : ℝ) :
    |deriv (sigmaWeight R) x| ≤ R⁻¹ * sigmaWeight R x := by
  have hsq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * (x / R)) (x / R) := by
    convert ((hasDerivAt_id (x / R)).pow 2).const_add 1 using 1
    · ext t
      simp
    · simp
  have hjpD : HasDerivAt jp ((x / R) / jp (x / R)) (x / R) := by
    convert (Real.hasDerivAt_sqrt (by positivity : 1 + (x / R) ^ 2 ≠ 0)).comp
      (x / R) hsq using 1
    · ext t
      simp [jp]
    · simp [jp]
      field_simp
  have hquot : HasDerivAt (fun t : ℝ => t / R) (R⁻¹) x := by
    simpa using (hasDerivAt_id x).div_const R
  have hinner := (hjpD.comp x hquot).neg
  have hexp := (Real.hasDerivAt_exp (-jp (x / R))).comp x hinner
  have hderiv : deriv (sigmaWeight R) x =
      sigmaWeight R x * (-(x / R ^ 2) / jp (x / R)) := by
    have h := hexp.deriv
    change deriv (Real.exp ∘ (-jp ∘ fun t : ℝ => t / R)) x = _
    rw [h]
    rw [sigmaWeight]
    field_simp [hR.ne']
  have hjp_lower : |x / R| ≤ jp (x / R) := by
    unfold jp
    have hsq : (Real.sqrt (1 + (x / R) ^ 2)) ^ 2 = 1 + (x / R) ^ 2 := by
      rw [Real.sq_sqrt]
      positivity
    have hroot := Real.sqrt_nonneg (1 + (x / R) ^ 2)
    nlinarith [sq_abs (x / R)]
  have hjp_pos : 0 < jp (x / R) := by
    unfold jp
    positivity
  have hratio₀ : |x / R| / jp (x / R) ≤ 1 := (div_le_one hjp_pos).2 hjp_lower
  have hratio_eq : |x / R ^ 2| / jp (x / R) =
      (|x / R| / jp (x / R)) * R⁻¹ := by
    simp only [abs_div, abs_of_pos hR, abs_of_pos (sq_pos_of_pos hR)]
    field_simp [hR.ne', hjp_pos.ne']
  have hratio : |x / R ^ 2| / jp (x / R) ≤ R⁻¹ := by
    rw [hratio_eq]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hratio₀ (inv_nonneg.mpr hR.le)
  rw [hderiv]
  have hsig : 0 < sigmaWeight R x := by
    rw [sigmaWeight]
    exact Real.exp_pos _
  rw [abs_mul, abs_of_pos hsig, abs_div, abs_neg, abs_of_pos hjp_pos]
  calc
    sigmaWeight R x * (|x / R ^ 2| / jp (x / R)) ≤
        R⁻¹ * sigmaWeight R x := by
      calc
        sigmaWeight R x * (|x / R ^ 2| / jp (x / R)) ≤
            sigmaWeight R x * R⁻¹ :=
          mul_le_mul_of_nonneg_left hratio hsig.le
        _ = R⁻¹ * sigmaWeight R x := by ring

private lemma jp_sq (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
  rw [jp, Real.sq_sqrt]
  positivity

private lemma jp_one_le (x : ℝ) : 1 ≤ jp x := by
  have h := jp_sq x
  have hn : 0 ≤ jp x := by unfold jp; positivity
  nlinarith

private lemma jp_pos (x : ℝ) : 0 < jp x := lt_of_lt_of_le (by norm_num) (jp_one_le x)

private lemma log_le_inv_mul_rpow {ε t : ℝ} (hε : 0 < ε) (ht : 1 ≤ t) :
    Real.log t ≤ ε⁻¹ * t ^ ε := by
  have htpos : 0 < t := by linarith
  calc
    Real.log t = ε⁻¹ * (ε * Real.log t) := by field_simp [hε.ne']
    _ = ε⁻¹ * Real.log (t ^ ε) := by rw [Real.log_rpow htpos]
    _ ≤ ε⁻¹ * (t ^ ε - 1) := by
      exact mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos htpos ε)) (inv_nonneg.mpr hε.le)
    _ ≤ ε⁻¹ * t ^ ε := by
      gcongr
      linarith

private lemma log_add_jp_rpow_le (γ ε S x : ℝ) (hγ : 0 ≤ γ) (hε : 0 < ε)
    (hS : 10 ≤ S) :
    Real.log (S + jp x) ^ γ ≤
      Real.log S ^ γ * (1 + (ε⁻¹ * 2 ^ ε) / Real.log 10) ^ γ *
        jp x ^ (ε * γ) := by
  let K : ℝ := ε⁻¹ * 2 ^ ε
  let A : ℝ := K / Real.log 10
  have hSpos : 0 < S := by linarith
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogS : 0 < Real.log S := Real.log_pos (by linarith)
  have hlogS10 : Real.log 10 ≤ Real.log S := Real.log_le_log (by norm_num) hS
  have hjp : 1 ≤ jp x := jp_one_le x
  have hjppos : 0 < jp x := lt_of_lt_of_le (by norm_num) hjp
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hlogsum : Real.log (S + jp x) = Real.log S + Real.log (1 + jp x / S) := by
    have heq : S + jp x = S * (1 + jp x / S) := by
      field_simp [hSpos.ne']
    rw [heq, Real.log_mul hSpos.ne' (by positivity)]
  have hratio : 1 + jp x / S ≤ 2 * jp x := by
    have hdiv : jp x / S ≤ jp x := by
      apply (div_le_iff₀ hSpos).2
      nlinarith [hjp]
    nlinarith [hjp]
  have hratio_log : Real.log (1 + jp x / S) ≤ K * jp x ^ ε := by
    have hquot_nonneg : 0 ≤ jp x / S := div_nonneg hjppos.le hSpos.le
    calc
      Real.log (1 + jp x / S) ≤ ε⁻¹ * (1 + jp x / S) ^ ε :=
        log_le_inv_mul_rpow hε (by linarith [hquot_nonneg])
      _ ≤ ε⁻¹ * (2 * jp x) ^ ε := by
        gcongr
      _ = K * jp x ^ ε := by
        rw [Real.mul_rpow (by norm_num) hjppos.le]
        dsimp [K]
        ring
  have hcoeff : K ≤ Real.log S * A := by
    dsimp [A]
    have hfactor : 1 ≤ Real.log S / Real.log 10 :=
      (le_div_iff₀ hlog10).2 (by simpa using hlogS10)
    calc
      K = K * 1 := by ring
      _ ≤ K * (Real.log S / Real.log 10) :=
        mul_le_mul_of_nonneg_left hfactor hK
      _ = Real.log S * (K / Real.log 10) := by ring
  have hrpow : 1 ≤ jp x ^ ε := Real.one_le_rpow hjp hε.le
  have hlog_upper : Real.log (S + jp x) ≤ Real.log S * ((1 + A) * jp x ^ ε) := by
    rw [hlogsum]
    calc
      Real.log S + Real.log (1 + jp x / S) ≤ Real.log S + K * jp x ^ ε :=
        add_le_add_right hratio_log _
      _ ≤ Real.log S * (1 + A * jp x ^ ε) := by
        have hmul := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hjppos.le ε)
        nlinarith [hmul]
      _ ≤ Real.log S * ((1 + A) * jp x ^ ε) := by
        gcongr
        nlinarith [hrpow]
  have hbase_nonneg : 0 ≤ Real.log (S + jp x) := Real.log_nonneg (by linarith)
  have htarget_nonneg : 0 ≤ Real.log S * ((1 + A) * jp x ^ ε) := by positivity
  calc
    Real.log (S + jp x) ^ γ ≤
        (Real.log S * ((1 + A) * jp x ^ ε)) ^ γ :=
      Real.rpow_le_rpow hbase_nonneg hlog_upper hγ
    _ = Real.log S ^ γ * (1 + A) ^ γ * jp x ^ (ε * γ) := by
      rw [Real.mul_rpow hlogS.le (mul_nonneg (by linarith) (Real.rpow_nonneg hjppos.le _)),
        Real.mul_rpow (by linarith) (Real.rpow_nonneg hjppos.le _), ← Real.rpow_mul hjppos.le]
      ring_nf

private lemma integrable_jp_neg_three_halves :
    Integrable (fun x : ℝ => jp x ^ (-(3 / 2 : ℝ))) volume := by
  have hHaar : MeasureTheory.Measure.IsAddHaarMeasure (volume : Measure ℝ) := by
    infer_instance
  have h := integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ))
    (E := ℝ) (by norm_num : (Module.finrank ℝ ℝ : ℝ) < 3 / 2)
  apply h.congr
  filter_upwards with x
  change (1 + ‖x‖ ^ 2) ^ (-(3 / 2 : ℝ) / 2) = jp x ^ (-(3 / 2 : ℝ))
  rw [jp, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs]
  congr 1
  ring_nf

private lemma lintegral_jp_neg_three_halves_eq :
    (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(3 / 2 : ℝ)))) =
      ENNReal.ofReal (∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))) := by
  have hInt := integrable_jp_neg_three_halves
  have hnonneg (x : ℝ) : 0 ≤ jp x ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le x)) _
  have hnorm : (∫⁻ x : ℝ, ‖jp x ^ (-(3 / 2 : ℝ))‖ₑ) =
      ∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(3 / 2 : ℝ))) :=
    lintegral_enorm_of_nonneg hnonneg
  have hfinite :
      (∫⁻ x : ℝ, ENNReal.ofReal (jp x ^ (-(3 / 2 : ℝ)))) < ⊤ := by
    rw [← hnorm]
    exact (hasFiniteIntegral_iff_enorm).mp hInt.hasFiniteIntegral
  have hreal := integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall hnonneg) hInt.aestronglyMeasurable
  rw [hreal, ENNReal.ofReal_toReal (ne_of_lt hfinite)]

private lemma sigmaL2_sq_eq_lintegral (R : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) :
    sigmaL2 R f ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x) := by
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (sigmaWeight R x)
  have hd : Measurable d := by
    apply ENNReal.measurable_ofReal.comp
    apply (Real.continuous_exp.comp ?_).measurable
    have hjp : Continuous jp := by fun_prop [jp]
    exact (hjp.comp (continuous_id.div_const R)).neg
  have hdFinite : ∀ᵐ x ∂volume, d x < ∞ := by
    filter_upwards with x
    simp only [d, ENNReal.ofReal_lt_top]
  have hf' : AEStronglyMeasurable f (volume.withDensity d) :=
    hf.mono_ac (withDensity_absolutelyContinuous volume d)
  have hnorm : sigmaL2 R f =
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂(volume.withDensity d)) ^ (1 / 2 : ℝ) := by
    change eLpNorm f 2 (volume.withDensity d) = _
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (p := (2 : ℝ≥0∞)) (by norm_num) ENNReal.coe_ne_top hf']
    norm_num
  have hpow (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [hnorm, hpow]
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable volume hd hdFinite]
  apply lintegral_congr
  intro x
  simp [d, mul_comm]

private lemma lintegral_jp_scale (R : ℝ) (hR : 0 < R) :
    (∫⁻ x : ℝ, ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ)))) =
      ENNReal.ofReal R * ENNReal.ofReal
        (∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))) := by
  have hcont : Measurable fun x : ℝ =>
      ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := by
    have hjp : Continuous jp := by fun_prop [jp]
    fun_prop
  conv_lhs => rw [← Real.smul_map_volume_mul_left hR.ne']
  rw [lintegral_smul_measure]
  rw [lintegral_map hcont (by fun_prop : Measurable fun y : ℝ => R * y)]
  have hchange : ∀ y : ℝ,
      ENNReal.ofReal (jp (R * y / R) ^ (-(3 / 2 : ℝ))) =
        ENNReal.ofReal (jp y ^ (-(3 / 2 : ℝ))) := by
    intro y
    congr 2
    field_simp [hR.ne']
  simp_rw [hchange]
  rw [lintegral_jp_neg_three_halves_eq]
  simp [smul_eq_mul, abs_of_pos hR]

private lemma lintegral_jp_scale_mul (R c : ℝ) (hR : 0 < R) (hc : 0 ≤ c) :
    (∫⁻ x : ℝ, ENNReal.ofReal c *
        ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ)))) =
      ENNReal.ofReal
        (c * R * ∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))) := by
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_jp_scale R hR]
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ R)]
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  ring_nf

private lemma abs_le_jp (x : ℝ) : |x| ≤ jp x := by
  have hjp : 0 ≤ jp x := by unfold jp; positivity
  have hsquare := jp_sq x
  nlinarith [sq_abs x, abs_nonneg x]

private lemma jp_sub_le (x z : ℝ) : jp (x - z) ≤ jp x + |z| := by
  have hleft : 0 ≤ jp (x - z) := by unfold jp; positivity
  have hright : 0 ≤ jp x + |z| := add_nonneg (jp_pos x).le (abs_nonneg z)
  have habsprod : |x * z| ≤ jp x * |z| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_le_jp x) (abs_nonneg z)
  have hnegprod : -(x * z) ≤ jp x * |z| := by
    calc
      -(x * z) ≤ |x * z| := neg_le_abs _
      _ ≤ jp x * |z| := habsprod
  have hsq : 1 + (x - z) ^ 2 ≤ (jp x + |z|) ^ 2 := by
    rw [show (jp x + |z|) ^ 2 = jp x ^ 2 + 2 * jp x * |z| + |z| ^ 2 by ring,
      jp_sq x, sq_abs z]
    nlinarith [hnegprod]
  apply (sq_le_sq₀ hleft hright).mp
  rw [jp_sq (x - z)]
  exact hsq

private lemma jp_mul_scale (R y : ℝ) (hR : 1 ≤ R) : jp (R * y) ≤ R * jp y := by
  have hRpos : 0 ≤ R := le_trans (by norm_num) hR
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  have hjp : 0 ≤ jp (R * y) := by unfold jp; positivity
  have hRjp : 0 ≤ R * jp y := mul_nonneg hRpos (le_of_lt (jp_pos y))
  have hsq : jp (R * y) ^ 2 ≤ (R * jp y) ^ 2 := by
    rw [jp_sq (R * y), show (R * jp y) ^ 2 = R ^ 2 * jp y ^ 2 by ring,
      jp_sq y]
    nlinarith [sq_nonneg y, hR2]
  exact (sq_le_sq₀ hjp hRjp).mp hsq

private lemma rpow_sq_eq (x y : ℝ) (hx : 0 < x) :
    (x ^ y) ^ 2 = x ^ (2 * y) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
  congr 1
  ring_nf

private lemma enorm_sq_eq_ofReal_norm_sq (z : ℂ) :
    ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg z) 2]

private lemma log_mul_one_add_jp_rpow_le (κ ε A y : ℝ) (hκ : 0 ≤ κ)
    (hε : 0 < ε) (hA : 10 ≤ A) :
    Real.log (A * (1 + jp y)) ^ κ ≤
      Real.log A ^ κ * (1 + (ε⁻¹ * 2 ^ ε) / Real.log 10) ^ κ *
        jp y ^ (ε * κ) := by
  let K : ℝ := ε⁻¹ * 2 ^ ε
  let C : ℝ := 1 + K / Real.log 10
  have hApos : 0 < A := by linarith
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hjp : 1 ≤ jp y := jp_one_le y
  have hjppos : 0 < jp y := jp_pos y
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlogmul : Real.log (A * (1 + jp y)) =
      Real.log A + Real.log (1 + jp y) := by
    rw [Real.log_mul hApos.ne' (by positivity)]
  have hlogratio : Real.log (1 + jp y) ≤ K * jp y ^ ε := by
    have hsum : 1 + jp y ≤ 2 * jp y := by nlinarith [hjp]
    calc
      Real.log (1 + jp y) ≤ ε⁻¹ * (1 + jp y) ^ ε :=
        log_le_inv_mul_rpow hε (by linarith)
      _ ≤ ε⁻¹ * (2 * jp y) ^ ε := by
        gcongr
      _ = K * jp y ^ ε := by
        rw [Real.mul_rpow (by norm_num) hjppos.le]
        dsimp [K]
        ring
  have hcoeff : K ≤ Real.log A * (K / Real.log 10) := by
    have hfactor : 1 ≤ Real.log A / Real.log 10 :=
      (le_div_iff₀ hlog10).2 (by simpa using Real.log_le_log (by norm_num) hA)
    calc
      K = K * 1 := by ring
      _ ≤ K * (Real.log A / Real.log 10) := mul_le_mul_of_nonneg_left hfactor hK
      _ = Real.log A * (K / Real.log 10) := by ring
  have hpow : 1 ≤ jp y ^ ε := Real.one_le_rpow hjp hε.le
  have hlogbound : Real.log (A * (1 + jp y)) ≤ Real.log A * (C * jp y ^ ε) := by
    rw [hlogmul]
    calc
      Real.log A + Real.log (1 + jp y) ≤ Real.log A + K * jp y ^ ε := by
        nlinarith [hlogratio]
      _ ≤ Real.log A * (1 + (K / Real.log 10) * jp y ^ ε) := by
        have hm := mul_le_mul_of_nonneg_right hcoeff (Real.rpow_nonneg hjppos.le ε)
        nlinarith
      _ ≤ Real.log A * (C * jp y ^ ε) := by
        dsimp [C]
        have hM : 0 ≤ K / Real.log 10 := div_nonneg hK hlog10.le
        nlinarith [hpow]
  have hlognonneg : 0 ≤ Real.log (A * (1 + jp y)) :=
    Real.log_nonneg (by nlinarith [hA, hjp])
  have huppernonneg : 0 ≤ Real.log A * (C * jp y ^ ε) := by positivity
  calc
    Real.log (A * (1 + jp y)) ^ κ ≤
        (Real.log A * (C * jp y ^ ε)) ^ κ :=
      Real.rpow_le_rpow hlognonneg hlogbound hκ
    _ = Real.log A ^ κ * C ^ κ * jp y ^ (ε * κ) := by
      rw [Real.mul_rpow hlogA.le (mul_nonneg hC (Real.rpow_nonneg hjppos.le _)),
        Real.mul_rpow hC (Real.rpow_nonneg hjppos.le _), ← Real.rpow_mul hjppos.le]
      ring_nf

private lemma rpow_mul_exp_neg_le (t q b : ℝ) (ht : 1 ≤ t) (hq : q ≤ 1 / 2)
    (hb : 0 < b) :
    t ^ q * Real.exp (-b * t) ≤ (4 / b ^ 2) * t ^ (-(3 / 2 : ℝ)) := by
  have htpos : 0 < t := by linarith
  have hlinear := Real.add_one_le_exp (b * t / 2)
  have hbase : (b * t / 2) ^ 2 ≤ Real.exp (b * t) := by
    have hsmall : b * t / 2 ≤ Real.exp (b * t / 2) := by linarith
    have hsq := (sq_le_sq₀ (by positivity) (by positivity)).2 hsmall
    calc
      (b * t / 2) ^ 2 ≤ Real.exp (b * t / 2) ^ 2 := hsq
      _ = Real.exp (b * t) := by
        rw [pow_two, ← Real.exp_add]
        congr 1
        ring_nf
  have hprod : (b * t / 2) ^ 2 * Real.exp (-b * t) ≤ 1 := by
    calc
      (b * t / 2) ^ 2 * Real.exp (-b * t) ≤
          Real.exp (b * t) * Real.exp (-b * t) :=
        mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add]; simp
  have hexp : Real.exp (-b * t) ≤ (4 / (b ^ 2 * t ^ 2)) := by
    apply (le_div_iff₀ (by positivity : 0 < b ^ 2 * t ^ 2)).2
    calc
      Real.exp (-b * t) * (b ^ 2 * t ^ 2) =
          4 * ((b * t / 2) ^ 2 * Real.exp (-b * t)) := by ring
      _ ≤ 4 := by nlinarith [hprod]
  have hqpow : t ^ q ≤ t ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht hq
  have hfrac : t ^ (1 / 2 : ℝ) / t ^ 2 = t ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_sub_natCast htpos.ne' (1 / 2 : ℝ) 2]
    congr 1
    ring_nf
  calc
    t ^ q * Real.exp (-b * t) ≤ t ^ (1 / 2 : ℝ) * Real.exp (-b * t) :=
      mul_le_mul_of_nonneg_right hqpow (Real.exp_nonneg _)
    _ ≤ t ^ (1 / 2 : ℝ) * (4 / (b ^ 2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg htpos.le _)
    _ = (4 / b ^ 2) * (t ^ (1 / 2 : ℝ) / t ^ 2) := by ring
    _ = (4 / b ^ 2) * t ^ (-(3 / 2 : ℝ)) := by rw [hfrac]

theorem weightedL1_le_of_norm_le_log (D κ : ℝ) (hD : 2 ≤ D) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ B : ℝ, 0 ≤ B → ∀ f : ℝ → ℂ,
      (∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ κ) →
      weightedL1 D f ≤ ENNReal.ofReal (C * B * Real.log S ^ κ) := by
  let ε : ℝ := 1 / (2 * (κ + 1))
  let A : ℝ := (ε⁻¹ * 2 ^ ε) / Real.log 10
  let I : ℝ := ∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))
  let C : ℝ := (1 + A) ^ κ * I + 1
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hεκ : ε * κ ≤ 1 / 2 := by
    dsimp [ε]
    have hκ1 : 0 < κ + 1 := by linarith
    calc
      1 / (2 * (κ + 1)) * κ = κ / (2 * (κ + 1)) := by ring
      _ ≤ 1 / 2 := by
        apply (div_le_iff₀ (by positivity : 0 < 2 * (κ + 1))).2
        nlinarith [hκ]
  have hA : 0 ≤ A := by
    dsimp [A]
    positivity
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun x =>
      Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le x)) _)
  have hC : 0 < C := by
    dsimp [C]
    have hpow : 0 ≤ (1 + A) ^ κ := Real.rpow_nonneg (by linarith) _
    nlinarith
  have hlintegral := lintegral_jp_neg_three_halves_eq
  refine ⟨C, hC, ?_⟩
  intro S hS B hB f hf
  let K : ℝ := B * Real.log S ^ κ * (1 + A) ^ κ
  have hlogS : 0 < Real.log S := Real.log_pos (by linarith)
  have hK : 0 ≤ K := by
    dsimp [K]
    positivity
  have hpoint (x : ℝ) : jp x ^ (-D) * ‖f x‖ ≤ K * jp x ^ (-(3 / 2 : ℝ)) := by
    have hlog := log_add_jp_rpow_le κ ε S x hκ hε hS
    have hfx := hf x
    have hlogmul : B * Real.log (S + jp x) ^ κ ≤
        B * Real.log S ^ κ * (1 + A) ^ κ * jp x ^ (ε * κ) := by
      simpa [A, ε, mul_assoc] using mul_le_mul_of_nonneg_left hlog hB
    have hweight : 0 ≤ jp x ^ (-D) := Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le x)) _
    have hdecay : jp x ^ (ε * κ - D) ≤ jp x ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (jp_one_le x) (by linarith)
    have hcombine : jp x ^ (-D) * jp x ^ (ε * κ) = jp x ^ (ε * κ - D) := by
      rw [← Real.rpow_add (jp_pos x)]
      congr 1
      ring
    calc
      jp x ^ (-D) * ‖f x‖ ≤ jp x ^ (-D) * (B * Real.log (S + jp x) ^ κ) :=
        mul_le_mul_of_nonneg_left hfx hweight
      _ ≤ jp x ^ (-D) *
          (B * Real.log S ^ κ * (1 + A) ^ κ * jp x ^ (ε * κ)) :=
        mul_le_mul_of_nonneg_left hlogmul hweight
      _ = K * jp x ^ (ε * κ - D) := by
        dsimp [K]
        calc
          jp x ^ (-D) *
              (B * Real.log S ^ κ * (1 + A) ^ κ * jp x ^ (ε * κ)) =
              B * Real.log S ^ κ * (1 + A) ^ κ *
                (jp x ^ (-D) * jp x ^ (ε * κ)) := by ring
          _ = B * Real.log S ^ κ * (1 + A) ^ κ * jp x ^ (ε * κ - D) := by
            rw [hcombine]
      _ ≤ K * jp x ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdecay hK
  rw [weightedL1]
  calc
    (∫⁻ x, ENNReal.ofReal (jp x ^ (-D)) * ‖f x‖ₑ) ≤
        ∫⁻ x, ENNReal.ofReal K * ENNReal.ofReal (jp x ^ (-(3 / 2 : ℝ))) := by
      apply lintegral_mono
      intro x
      have hweight : 0 ≤ jp x ^ (-D) := Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le x)) _
      change ENNReal.ofReal (jp x ^ (-D)) * ‖f x‖ₑ ≤
        ENNReal.ofReal K * ENNReal.ofReal (jp x ^ (-(3 / 2 : ℝ)))
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hweight,
        ← ENNReal.ofReal_mul hK]
      exact ENNReal.ofReal_le_ofReal (hpoint x)
    _ = ENNReal.ofReal K * ENNReal.ofReal I := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hlintegral]
    _ ≤ ENNReal.ofReal (C * B * Real.log S ^ κ) := by
      rw [← ENNReal.ofReal_mul hK]
      apply ENNReal.ofReal_le_ofReal
      have hcoeff : (1 + A) ^ κ * I ≤ C := by
        dsimp [C]
        linarith
      dsimp [K]
      have hscale : 0 ≤ B * Real.log S ^ κ := by positivity
      calc
        B * Real.log S ^ κ * (1 + A) ^ κ * I =
            ((1 + A) ^ κ * I) * (B * Real.log S ^ κ) := by ring
        _ ≤ C * (B * Real.log S ^ κ) :=
          mul_le_mul_of_nonneg_right hcoeff hscale
        _ = C * B * Real.log S ^ κ := by ring

private lemma sigmaDensity_restrict_le (N : ℝ) (hN : 1 ≤ N) (E : Set ℝ)
    (hE : MeasurableSet E) (hEI : E ⊆ Set.Icc (-4 * N) (4 * N)) :
    volume.restrict E ≤ ENNReal.ofReal (Real.exp 6) •
      volume.withDensity (fun x => ENNReal.ofReal (sigmaWeight N x)) := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp 6)
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (sigmaWeight N x)
  have hd : Measurable d := by
    apply ENNReal.measurable_ofReal.comp
    apply (Real.continuous_exp.comp ?_).measurable
    have hjp : Continuous jp := by fun_prop [jp]
    exact (hjp.comp (continuous_id.div_const N)).neg
  have hdom : E.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) ≤ᵐ[volume] c • d := by
    filter_upwards with x
    by_cases hx : x ∈ E
    · have hxI := hEI hx
      have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
      have hxN : |x / N| ≤ 4 := by
        rw [abs_div, abs_of_pos hNpos]
        apply (div_le_iff₀ hNpos).2
        exact abs_le.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
      have hjp : jp (x / N) ≤ 5 := by
        have hsq : (x / N) ^ 2 ≤ 16 := by
          calc
            (x / N) ^ 2 = |x / N| ^ 2 := by rw [sq_abs]
            _ ≤ 4 ^ 2 := by gcongr
            _ = 16 := by norm_num
        unfold jp
        apply Real.sqrt_le_iff.mpr
        constructor
        · norm_num
        · nlinarith
      have hweight : 1 ≤ Real.exp 6 * sigmaWeight N x := by
        rw [sigmaWeight]
        calc
          1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
          _ = Real.exp 6 * Real.exp (-5) := by
            rw [← Real.exp_add]
            congr 1
            ring
          _ ≤ Real.exp 6 * Real.exp (-jp (x / N)) := by
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by linarith [hjp])) (Real.exp_nonneg 6)
      have hweight' : ENNReal.ofReal 1 ≤ c * d x := by
        dsimp [c, d]
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.exp 6)]
        exact ENNReal.ofReal_le_ofReal hweight
      simpa [Set.indicator_of_mem hx, smul_eq_mul] using hweight'
    · simp [Set.indicator, hx, smul_eq_mul]
  calc
    volume.restrict E = volume.withDensity (E.indicator 1) :=
      (withDensity_indicator_one hE).symm
    _ ≤ volume.withDensity (c • d) := withDensity_mono hdom
    _ = c • volume.withDensity d := withDensity_smul c hd

theorem localLpNorm_two_le_sigmaL2 :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      localLpNorm 2 (Set.Icc (-4 * N) (4 * N)) f ≤ ENNReal.ofReal C * sigmaL2 N f := by
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.exp 6)
  let cHalf : ℝ≥0∞ := c ^ (1 / 2 : ℝ)
  let C : ℝ := cHalf.toReal
  have hc : c ≠ ⊤ := by simp [c]
  have hcHalf : cHalf ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hc
  have hcHalfPos : 0 < cHalf := by
    apply ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hc
  have hC : 0 < C := by
    dsimp [C]
    exact ENNReal.toReal_pos hcHalfPos.ne' hcHalf
  have hCeq : ENNReal.ofReal C = cHalf := by
    dsimp [C]
    exact ENNReal.ofReal_toReal hcHalf
  refine ⟨C, hC, ?_⟩
  intro N hN f
  rw [localLpNorm]
  refine iSup_le fun x₀ => ?_
  let E := Set.Icc (-4 * N) (4 * N) ∩ Set.Icc (x₀ - 1) (x₀ + 1)
  have hE : MeasurableSet E := measurableSet_Icc.inter measurableSet_Icc
  have hEI : E ⊆ Set.Icc (-4 * N) (4 * N) := Set.inter_subset_left
  have hμ := sigmaDensity_restrict_le N hN E hE hEI
  have hbound := eLpNorm_le_of_measure_le_smul hμ (f := f) (p := 2)
  change eLpNorm f 2 (volume.restrict E) ≤ _ at hbound
  simpa [E, sigmaL2, cHalf, c, C, smul_eq_mul, hCeq] using hbound

/-- Weighted `L²` bounds for logarithmic growth, including the far tail. -/
theorem sigmaL2_le_of_norm_le_log (κ : ℝ) (hκ : 0 ≤ κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ R : ℝ, 10 ≤ R → ∀ B : ℝ, 0 ≤ B →
      ∀ f : ℝ → ℂ, AEStronglyMeasurable f volume →
      (∀ x, ‖f x‖ ≤ B * Real.log (S + R + jp x) ^ κ) →
      sigmaL2 R f ≤
        ENNReal.ofReal (C * B * R ^ (1 / 2 : ℝ) * Real.log (S + R) ^ κ) ∧
      sigmaL2 R ((Set.Icc (-R ^ 2) (R ^ 2))ᶜ.indicator f) ≤
        ENNReal.ofReal (C * B * Real.exp (-R / 4) * Real.log (S + R) ^ κ) := by
  let ε : ℝ := 1 / (4 * (κ + 1))
  let K : ℝ := 1 + (ε⁻¹ * 2 ^ ε) / Real.log 10
  let E : ℝ := K ^ κ
  let I : ℝ := ∫ x : ℝ, jp x ^ (-(3 / 2 : ℝ))
  let C : ℝ := 16 * E * Real.sqrt (I + 1)
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have hE : 0 < E := Real.rpow_pos_of_pos hK κ
  have hI : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg_of_ae (Filter.Eventually.of_forall fun x =>
      Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le x)) _)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hCstrong : 256 * E ^ 2 * I ≤ C ^ 2 := by
    have hsqrt : Real.sqrt (I + 1) ^ 2 = I + 1 := by
      rw [Real.sq_sqrt]
      linarith
    have hEI : 0 ≤ E ^ 2 * I := mul_nonneg (sq_nonneg E) hI
    change 256 * E ^ 2 * I ≤ (16 * E * Real.sqrt (I + 1)) ^ 2
    calc
      256 * E ^ 2 * I ≤ 256 * E ^ 2 * (I + 1) := by nlinarith [hEI]
      _ = (16 * E * Real.sqrt (I + 1)) ^ 2 := by
        rw [mul_pow, mul_pow, hsqrt]
        ring_nf
  refine ⟨C, hC, ?_⟩
  intro S hS R hR B hB f hf hbound
  let A : ℝ := S + R
  let G : ℝ := B * Real.log A ^ κ
  let L : ℝ := G * E
  let q : ℝ := ε * κ
  let F : Set ℝ := Set.Icc (-R ^ 2) (R ^ 2)
  have hRpos : 0 < R := by linarith
  have hRone : 1 ≤ R := by linarith
  have hA : 10 ≤ A := by dsimp [A]; linarith
  have hApos : 0 < A := by linarith
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hq0 : 0 ≤ q := mul_nonneg hε.le hκ
  have hq : 2 * q ≤ 1 / 2 := by
    dsimp [q, ε]
    have hden : 0 < 4 * (κ + 1) := by positivity
    field_simp
    linarith only [hκ]
  have hjpScale (x : ℝ) : jp x ≤ R * jp (x / R) := by
    have hx : R * (x / R) = x := by field_simp [hRpos.ne']
    conv_lhs => rw [← hx]
    exact jp_mul_scale R (x / R) hRone
  have hlogBound (x : ℝ) :
      Real.log (S + R + jp x) ^ κ ≤
        Real.log A ^ κ * K ^ κ * jp (x / R) ^ q := by
    have ht : 1 ≤ jp (x / R) := jp_one_le _
    have hterm : jp x ≤ A * jp (x / R) := by
      calc
        jp x ≤ R * jp (x / R) := hjpScale x
        _ ≤ A * jp (x / R) :=
          mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (by positivity)
    have harg : S + R + jp x ≤ A * (1 + jp (x / R)) := by
      calc
        S + R + jp x = A + jp x := by dsimp [A]
        _ ≤ A + A * jp (x / R) := by linarith only [hterm]
        _ = A * (1 + jp (x / R)) := by ring
    have hargpos : 0 < S + R + jp x := by
      linarith only [hS, hR, jp_one_le x]
    have hlogarg : 0 ≤ Real.log (S + R + jp x) :=
      Real.log_nonneg (by linarith only [hS, hR, jp_one_le x])
    calc
      Real.log (S + R + jp x) ^ κ ≤
          Real.log (A * (1 + jp (x / R))) ^ κ :=
        Real.rpow_le_rpow hlogarg
          (Real.log_le_log hargpos harg) hκ
      _ ≤ Real.log A ^ κ * K ^ κ * jp (x / R) ^ q := by
        simpa [K, q] using log_mul_one_add_jp_rpow_le κ ε A (x / R) hκ hε hA
  have hnormBound (x : ℝ) : ‖f x‖ ≤ L * jp (x / R) ^ q := by
    calc
      ‖f x‖ ≤ B * Real.log (S + R + jp x) ^ κ := hbound x
      _ ≤ B * (Real.log A ^ κ * K ^ κ * jp (x / R) ^ q) :=
        mul_le_mul_of_nonneg_left (hlogBound x) hB
      _ = L * jp (x / R) ^ q := by dsimp [L, G, E]; ring_nf
  have hnormSq (x : ℝ) :
      ‖f x‖ ^ 2 ≤ L ^ 2 * jp (x / R) ^ (2 * q) := by
    have hnonneg : 0 ≤ L * jp (x / R) ^ q :=
      mul_nonneg hL (Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le _)) _)
    calc
      ‖f x‖ ^ 2 ≤ (L * jp (x / R) ^ q) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hnonneg).2 (hnormBound x)
      _ = L ^ 2 * jp (x / R) ^ (2 * q) := by
        rw [mul_pow, rpow_sq_eq (jp (x / R)) q (jp_pos _)]
  have htotalReal (x : ℝ) :
      ‖f x‖ ^ 2 * sigmaWeight R x ≤
        4 * L ^ 2 * jp (x / R) ^ (-(3 / 2 : ℝ)) := by
    let t := jp (x / R)
    have hdecay := rpow_mul_exp_neg_le t (2 * q) 1 (jp_one_le _) hq (by norm_num)
    have hdecay' : t ^ (2 * q) * Real.exp (-t) ≤
        4 * t ^ (-(3 / 2 : ℝ)) := by simpa [one_mul] using hdecay
    rw [sigmaWeight]
    calc
      ‖f x‖ ^ 2 * Real.exp (-t) ≤
          (L ^ 2 * t ^ (2 * q)) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right (hnormSq x) (Real.exp_nonneg _)
      _ = L ^ 2 * (t ^ (2 * q) * Real.exp (-t)) := by ring
      _ ≤ L ^ 2 * (4 * t ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left hdecay' (sq_nonneg L)
      _ = 4 * L ^ 2 * t ^ (-(3 / 2 : ℝ)) := by ring_nf
  have htailNormBound (x : ℝ) : ‖Fᶜ.indicator f x‖ ≤ L * jp (x / R) ^ q := by
    by_cases hx : x ∈ Fᶜ
    · simpa [Set.indicator_of_mem hx] using hnormBound x
    · simpa [Set.indicator_of_notMem hx] using
        (mul_nonneg hL (Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le _)) _))
  have htailSq (x : ℝ) :
      ‖Fᶜ.indicator f x‖ ^ 2 ≤ L ^ 2 * jp (x / R) ^ (2 * q) := by
    have hnonneg : 0 ≤ L * jp (x / R) ^ q :=
      mul_nonneg hL (Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le _)) _)
    calc
      ‖Fᶜ.indicator f x‖ ^ 2 ≤ (L * jp (x / R) ^ q) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) hnonneg).2 (htailNormBound x)
      _ = L ^ 2 * jp (x / R) ^ (2 * q) := by
        rw [mul_pow, rpow_sq_eq (jp (x / R)) q (jp_pos _)]
  have htailReal (x : ℝ) :
      ‖Fᶜ.indicator f x‖ ^ 2 * sigmaWeight R x ≤
        64 * L ^ 2 * Real.exp (-3 * R / 4) *
          jp (x / R) ^ (-(3 / 2 : ℝ)) := by
    let t := jp (x / R)
    by_cases hx : x ∈ Fᶜ
    · have hxnot : ¬ (-R ^ 2 ≤ x ∧ x ≤ R ^ 2) := by
        simpa [F, Set.mem_Icc] using hx
      have habs : R ^ 2 < |x| := by
        by_cases hxpos : 0 ≤ x
        · have hxupper : R ^ 2 < x := by
            by_contra h
            exact hxnot ⟨by linarith only [hxpos, sq_nonneg R], le_of_not_gt h⟩
          simpa [abs_of_nonneg hxpos] using hxupper
        · have hxlower : x < -R ^ 2 := by
            by_contra h
            exact hxnot ⟨le_of_not_gt h, by linarith⟩
          rw [abs_of_neg (lt_of_not_ge hxpos)]
          linarith
      have hdiv : R < |x / R| := by
        rw [abs_div, abs_of_pos hRpos]
        apply (lt_div_iff₀ hRpos).2
        linarith only [habs]
      have ht : R < t := lt_of_lt_of_le hdiv (abs_le_jp _)
      have hexp : Real.exp (-t) ≤
          Real.exp (-3 * R / 4) * Real.exp (-t / 4) := by
        calc
          Real.exp (-t) ≤ Real.exp (-3 * R / 4 + -t / 4) :=
            Real.exp_le_exp.mpr (by linarith only [ht])
          _ = Real.exp (-3 * R / 4) * Real.exp (-t / 4) :=
            Real.exp_add _ _
      have hdecay := rpow_mul_exp_neg_le t (2 * q) (1 / 4) (jp_one_le _) hq
        (by norm_num)
      have hdecay' : t ^ (2 * q) * Real.exp (-t / 4) ≤
          64 * t ^ (-(3 / 2 : ℝ)) := by
        have h := hdecay
        have hexpArg : (-(1 / 4 : ℝ)) * t = -t / 4 := by ring
        calc
          t ^ (2 * q) * Real.exp (-t / 4) =
              t ^ (2 * q) * Real.exp (-(1 / 4 : ℝ) * t) := by rw [hexpArg]
          _ ≤ 4 / (1 / 4 : ℝ) ^ 2 * t ^ (-(3 / 2 : ℝ)) := h
          _ = 64 * t ^ (-(3 / 2 : ℝ)) := by norm_num
      have hboundExp : t ^ (2 * q) * Real.exp (-t) ≤
          Real.exp (-3 * R / 4) * (64 * t ^ (-(3 / 2 : ℝ))) := by
        calc
          t ^ (2 * q) * Real.exp (-t) ≤
              t ^ (2 * q) *
                (Real.exp (-3 * R / 4) * Real.exp (-t / 4)) :=
            mul_le_mul_of_nonneg_left hexp
              (Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le _)) _)
          _ = Real.exp (-3 * R / 4) *
              (t ^ (2 * q) * Real.exp (-t / 4)) := by ring
          _ ≤ Real.exp (-3 * R / 4) * (64 * t ^ (-(3 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hdecay' (Real.exp_nonneg _)
      rw [sigmaWeight]
      calc
        ‖Fᶜ.indicator f x‖ ^ 2 * Real.exp (-t) ≤
            (L ^ 2 * t ^ (2 * q)) * Real.exp (-t) :=
          mul_le_mul_of_nonneg_right (htailSq x) (Real.exp_nonneg _)
        _ = L ^ 2 * (t ^ (2 * q) * Real.exp (-t)) := by ring
        _ ≤ L ^ 2 * (Real.exp (-3 * R / 4) *
            (64 * t ^ (-(3 / 2 : ℝ)))) :=
          mul_le_mul_of_nonneg_left hboundExp (sq_nonneg L)
        _ = 64 * L ^ 2 * Real.exp (-3 * R / 4) *
            t ^ (-(3 / 2 : ℝ)) := by ring_nf
    · have hz : Fᶜ.indicator f x = 0 := Set.indicator_of_notMem hx f
      simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        sigmaWeight, zero_mul, neg_mul, ge_iff_le]
      exact mul_nonneg (by positivity)
        (Real.rpow_nonneg (le_trans (by norm_num) (jp_one_le _)) _)
  have hRexp : R * Real.exp (-3 * R / 4) ≤ 4 * Real.exp (-R / 2) := by
    have hlin := Real.add_one_le_exp (R / 4)
    have hRle : R ≤ 4 * Real.exp (R / 4) := by linarith only [hlin]
    calc
      R * Real.exp (-3 * R / 4) ≤
          4 * Real.exp (R / 4) * Real.exp (-3 * R / 4) :=
        mul_le_mul_of_nonneg_right hRle (Real.exp_nonneg _)
      _ = 4 * (Real.exp (R / 4) * Real.exp (-3 * R / 4)) := by ring
      _ = 4 * Real.exp (-R / 2) := by
        rw [← Real.exp_add]
        congr 1
        ring_nf
  let d : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (sigmaWeight R x)
  have hd : Measurable d := by
    apply ENNReal.measurable_ofReal.comp
    apply (Real.continuous_exp.comp ?_).measurable
    have hjp : Continuous jp := by fun_prop [jp]
    exact (hjp.comp (continuous_id.div_const R)).neg
  have hlow : AEStronglyMeasurable (Fᶜ.indicator f) volume :=
    hf.indicator measurableSet_Icc.compl
  have htotalENN (x : ℝ) :
      ‖f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x) ≤
        ENNReal.ofReal (4 * L ^ 2) *
          ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := by
    calc
      ‖f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x) =
          ENNReal.ofReal (‖f x‖ ^ 2 * sigmaWeight R x) := by
        rw [enorm_sq_eq_ofReal_norm_sq, ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal
          (4 * L ^ 2 * jp (x / R) ^ (-(3 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (htotalReal x)
      _ = ENNReal.ofReal (4 * L ^ 2) *
          ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * L ^ 2)]
  have htailENN (x : ℝ) :
      ‖Fᶜ.indicator f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x) ≤
        ENNReal.ofReal (64 * L ^ 2 * Real.exp (-3 * R / 4)) *
          ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := by
    calc
      ‖Fᶜ.indicator f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x) =
          ENNReal.ofReal (‖Fᶜ.indicator f x‖ ^ 2 * sigmaWeight R x) := by
        rw [enorm_sq_eq_ofReal_norm_sq, ← ENNReal.ofReal_mul (sq_nonneg _)]
      _ ≤ ENNReal.ofReal
          (64 * L ^ 2 * Real.exp (-3 * R / 4) *
            jp (x / R) ^ (-(3 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (htailReal x)
      _ = ENNReal.ofReal (64 * L ^ 2 * Real.exp (-3 * R / 4)) *
          ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
  have htotalInt :
      sigmaL2 R f ^ 2 ≤ ENNReal.ofReal (4 * L ^ 2 * R * I) := by
    rw [sigmaL2_sq_eq_lintegral R f hf]
    calc
      (∫⁻ x, ‖f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
          ∫⁻ x, ENNReal.ofReal (4 * L ^ 2) *
            ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) :=
        lintegral_mono htotalENN
      _ = ENNReal.ofReal (4 * L ^ 2 * R * I) := by
        simpa only [I] using lintegral_jp_scale_mul R (4 * L ^ 2) hRpos
          (by positivity)
  have htailInt :
      sigmaL2 R (Fᶜ.indicator f) ^ 2 ≤
        ENNReal.ofReal (64 * L ^ 2 * Real.exp (-3 * R / 4) * R * I) := by
    rw [sigmaL2_sq_eq_lintegral R (Fᶜ.indicator f)
      (hf.indicator measurableSet_Icc.compl)]
    calc
      (∫⁻ x, ‖Fᶜ.indicator f x‖ₑ ^ 2 * ENNReal.ofReal (sigmaWeight R x)) ≤
          ∫⁻ x, ENNReal.ofReal (64 * L ^ 2 * Real.exp (-3 * R / 4)) *
            ENNReal.ofReal (jp (x / R) ^ (-(3 / 2 : ℝ))) :=
        lintegral_mono htailENN
      _ = ENNReal.ofReal (64 * L ^ 2 * Real.exp (-3 * R / 4) * R * I) := by
        simpa only [I] using lintegral_jp_scale_mul R
          (64 * L ^ 2 * Real.exp (-3 * R / 4)) hRpos (by positivity)
  have htailRealConst :
      64 * L ^ 2 * Real.exp (-3 * R / 4) * R * I ≤
        256 * L ^ 2 * Real.exp (-R / 2) * I := by
    calc
      64 * L ^ 2 * Real.exp (-3 * R / 4) * R * I =
          64 * L ^ 2 * (R * Real.exp (-3 * R / 4)) * I := by ring
      _ ≤ 64 * L ^ 2 * (4 * Real.exp (-R / 2)) * I := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hRexp (by positivity)) hI
      _ = 256 * L ^ 2 * Real.exp (-R / 2) * I := by ring_nf
  have htotalCoeff : 4 * E ^ 2 * I ≤ C ^ 2 := by
    have hnonneg : 0 ≤ E ^ 2 * I := mul_nonneg (sq_nonneg E) hI
    linarith only [hCstrong, hnonneg]
  have hRhalf : (R ^ (1 / 2 : ℝ)) ^ 2 = R := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRpos.le]
    norm_num
  have hexpHalf : Real.exp (-R / 4) ^ 2 = Real.exp (-R / 2) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring_nf
  have hGpos : 0 ≤ G := hG
  let T : ℝ := C * G * R ^ (1 / 2 : ℝ)
  let Ttail : ℝ := C * G * Real.exp (-R / 4)
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hTtail : 0 ≤ Ttail := by dsimp [Ttail]; positivity
  have htotalSq : sigmaL2 R f ^ 2 ≤ ENNReal.ofReal (T ^ 2) := by
    calc
      sigmaL2 R f ^ 2 ≤ ENNReal.ofReal (4 * L ^ 2 * R * I) := htotalInt
      _ ≤ ENNReal.ofReal (T ^ 2) := ENNReal.ofReal_le_ofReal (by
        dsimp [T, L]
        have hscale := mul_le_mul_of_nonneg_right htotalCoeff
          (mul_nonneg (sq_nonneg G) hRpos.le)
        calc
          4 * (G * E) ^ 2 * R * I = (4 * E ^ 2 * I) * (G ^ 2 * R) := by ring_nf
          _ ≤ C ^ 2 * (G ^ 2 * R) := hscale
          _ = C ^ 2 * G ^ 2 * R := by ring
          _ = (C * G) ^ 2 * R := by ring
          _ = (C * G) ^ 2 * (R ^ (1 / 2 : ℝ)) ^ 2 := by rw [hRhalf]
          _ = (C * G * R ^ (1 / 2 : ℝ)) ^ 2 := by rw [← mul_pow])
  have htailL2Sq : sigmaL2 R (Fᶜ.indicator f) ^ 2 ≤
      ENNReal.ofReal (Ttail ^ 2) := by
    calc
      sigmaL2 R (Fᶜ.indicator f) ^ 2 ≤
          ENNReal.ofReal
            (64 * L ^ 2 * Real.exp (-3 * R / 4) * R * I) := htailInt
      _ ≤ ENNReal.ofReal (Ttail ^ 2) := ENNReal.ofReal_le_ofReal (by
        dsimp [Ttail, L]
        have hscale := mul_le_mul_of_nonneg_right hCstrong
          (mul_nonneg (sq_nonneg G) (Real.exp_nonneg (-R / 2)))
        calc
          64 * (G * E) ^ 2 * Real.exp (-3 * R / 4) * R * I ≤
              256 * (G * E) ^ 2 * Real.exp (-R / 2) * I := htailRealConst
          _ = (256 * E ^ 2 * I) * (G ^ 2 * Real.exp (-R / 2)) := by ring_nf
          _ ≤ C ^ 2 * (G ^ 2 * Real.exp (-R / 2)) := hscale
          _ = C ^ 2 * G ^ 2 * Real.exp (-R / 2) := by ring
          _ = (C * G) ^ 2 * Real.exp (-R / 2) := by ring
          _ = (C * G) ^ 2 * Real.exp (-R / 4) ^ 2 := by rw [hexpHalf]
          _ = (C * G * Real.exp (-R / 4)) ^ 2 := by rw [← mul_pow])
  have htotalFinal : sigmaL2 R f ≤ ENNReal.ofReal T := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    have hpow : sigmaL2 R f ^ (2 : ℝ) ≤ ENNReal.ofReal T ^ (2 : ℝ) := by
      have h := htotalSq
      rw [← ENNReal.rpow_natCast, ENNReal.ofReal_pow hT 2,
        ← ENNReal.rpow_natCast] at h
      exact h
    exact hpow
  have htailFinal : sigmaL2 R (Fᶜ.indicator f) ≤ ENNReal.ofReal Ttail := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    have hpow : sigmaL2 R (Fᶜ.indicator f) ^ (2 : ℝ) ≤
        ENNReal.ofReal Ttail ^ (2 : ℝ) := by
      have h := htailL2Sq
      rw [← ENNReal.rpow_natCast, ENNReal.ofReal_pow hTtail 2,
        ← ENNReal.rpow_natCast] at h
      exact h
    exact hpow
  have hTform : T = C * B * R ^ (1 / 2 : ℝ) * Real.log (S + R) ^ κ := by
    dsimp [T, G, A]
    ring_nf
  have hTtailForm : Ttail =
      C * B * Real.exp (-R / 4) * Real.log (S + R) ^ κ := by
    dsimp [Ttail, G, A]
    ring_nf
  constructor
  · rw [← hTform]
    exact htotalFinal
  · rw [← hTtailForm]
    simpa [F] using htailFinal

private lemma norm_le_weightedSup_div (w : ℝ → ℝ) (f : ℝ → ℂ) (x : ℝ)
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

private lemma lpKernel_jp_moment (E : ℝ) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      Integrable (fun z : ℝ => ‖lpKernel N z‖ * jp z ^ E) volume ∧
      ∫ z : ℝ, ‖lpKernel N z‖ * jp z ^ E ≤ C := by
  obtain ⟨C₀, hC₀, hK₀⟩ := lpKernelD_weighted_bound 0 1 (E + 2) (by norm_num)
  have hJmeas : AEStronglyMeasurable (fun z : ℝ => jp z ^ (-2 : ℝ)) volume := by
    have hjp : Continuous jp := by fun_prop [jp]
    exact (hjp.rpow_const fun z => Or.inl (jp_pos z).ne').aestronglyMeasurable
  have hJ : Integrable (fun z : ℝ => jp z ^ (-2 : ℝ)) volume := by
    apply integrable_jp_neg_three_halves.mono' hJmeas
    filter_upwards with z
    have hpos2 : 0 ≤ jp z ^ (-2 : ℝ) :=
      Real.rpow_nonneg (jp_pos z).le _
    have hpos3 : 0 ≤ jp z ^ (-(3 / 2 : ℝ)) :=
      Real.rpow_nonneg (jp_pos z).le _
    calc
      ‖jp z ^ (-2 : ℝ)‖ = jp z ^ (-2 : ℝ) := Real.norm_of_nonneg hpos2
      _ ≤ jp z ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (jp_one_le z) (by norm_num)
  have hJnonneg (z : ℝ) : 0 ≤ jp z ^ (-2 : ℝ) :=
    Real.rpow_nonneg (jp_pos z).le _
  let G₀ : ℝ → ℝ := fun z => ‖lpKernel 1 z‖ * jp z ^ E
  have hG₀bound (z : ℝ) : G₀ z ≤ C₀ * jp z ^ (-2 : ℝ) := by
    have hK := hK₀ z
    have hK' : ‖lpKernel 1 z‖ ≤ C₀ * jp z ^ (-(E + 2)) := by
      simpa only [← lpKernelD_zero] using hK
    have hcombo : jp z ^ (-(E + 2)) * jp z ^ E = jp z ^ (-2 : ℝ) := by
      rw [← Real.rpow_add (jp_pos z), show -(E + 2) + E = (-2 : ℝ) by ring_nf]
    dsimp [G₀]
    calc
      ‖lpKernel 1 z‖ * jp z ^ E ≤
          (C₀ * jp z ^ (-(E + 2))) * jp z ^ E :=
        mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg (jp_pos z).le _)
      _ = C₀ * jp z ^ (-2 : ℝ) := by rw [mul_assoc, hcombo]
  have hG₀meas : AEStronglyMeasurable G₀ volume := by
    have hKcont : Continuous (lpKernel 1) := by
      change Continuous fun z : ℝ => (1 : ℂ) * lpKernelOne (1 * z)
      fun_prop
    have hjp : Continuous jp := by fun_prop [jp]
    have hpow : Continuous fun z : ℝ => jp z ^ E :=
      hjp.rpow_const fun z => Or.inl (jp_pos z).ne'
    exact (hKcont.norm.mul hpow).aestronglyMeasurable
  have hG₀ : Integrable G₀ volume := by
    apply (hJ.const_mul C₀).mono' hG₀meas
    filter_upwards with z
    have hnonneg : 0 ≤ G₀ z :=
      mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos z).le _)
    calc
      ‖G₀ z‖ = G₀ z := Real.norm_of_nonneg hnonneg
      _ ≤ C₀ * jp z ^ (-2 : ℝ) := hG₀bound z
  have hI₀nonneg : 0 ≤ ∫ z : ℝ, jp z ^ (-2 : ℝ) :=
    integral_nonneg_of_ae (Filter.Eventually.of_forall hJnonneg)
  have hG₀moment : ∫ z : ℝ, G₀ z ≤ C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ) := by
    calc
      ∫ z : ℝ, G₀ z ≤ ∫ z : ℝ, C₀ * jp z ^ (-2 : ℝ) :=
        integral_mono_ae hG₀ (hJ.const_mul C₀)
          (Filter.Eventually.of_forall hG₀bound)
      _ = C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ) := by rw [integral_const_mul]
  let C : ℝ := 1 + C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ)
  have hC : 0 < C := by
    dsimp [C]
    have hI₀ : 0 ≤ ∫ z : ℝ, jp z ^ (-2 : ℝ) := hI₀nonneg
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hC₀.le hI₀)
  refine ⟨C, hC, ?_⟩
  intro N hN
  have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN
  let G : ℝ → ℝ := fun z => ‖lpKernel N z‖ * jp z ^ E
  have hGmeas : AEStronglyMeasurable G volume := by
    have hKcont : Continuous (lpKernel N) := by
      change Continuous fun z : ℝ => (N : ℂ) * lpKernelOne (N * z)
      fun_prop
    have hjp : Continuous jp := by fun_prop [jp]
    have hpow : Continuous fun z : ℝ => jp z ^ E :=
      hjp.rpow_const fun z => Or.inl (jp_pos z).ne'
    exact (hKcont.norm.mul hpow).aestronglyMeasurable
  have hbracket (z : ℝ) : jp z ≤ jp (N * z) := by
    unfold jp
    apply Real.sqrt_le_sqrt
    have hN2 : 1 ≤ N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
    nlinarith [sq_nonneg z]
  have hkernelScale (z : ℝ) :
      ‖lpKernel N z‖ = N * ‖lpKernel 1 (N * z)‖ := by
    rw [lpKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_trans (by norm_num) hN)]
    simp [lpKernel]
  have hpoint (z : ℝ) : G z ≤ N * G₀ (N * z) := by
    dsimp [G, G₀]
    rw [hkernelScale]
    calc
      N * ‖lpKernel 1 (N * z)‖ * jp z ^ E ≤
          N * ‖lpKernel 1 (N * z)‖ * jp (N * z) ^ E :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (jp_pos z).le (hbracket z) hE)
          (mul_nonneg hNpos.le (norm_nonneg _))
      _ = N * (‖lpKernel 1 (N * z)‖ * jp (N * z) ^ E) := by ring_nf
  have hGscaled : Integrable (fun z : ℝ => N * G₀ (N * z)) volume := by
    have hcomp := hG₀.comp_mul_left' hNpos.ne'
    simpa only [mul_comm] using hcomp.const_mul N
  have hG : Integrable G volume := hGscaled.mono' hGmeas
    (Filter.Eventually.of_forall fun z => by
      have hnonnegG : 0 ≤ G z :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (jp_pos z).le _)
      calc
        ‖G z‖ = G z := Real.norm_of_nonneg hnonnegG
        _ ≤ N * G₀ (N * z) := hpoint z)
  have hmoment : ∫ z : ℝ, G z ≤ ∫ z : ℝ, N * G₀ (N * z) :=
    integral_mono_ae hG hGscaled (Filter.Eventually.of_forall hpoint)
  have hchange : ∫ z : ℝ, N * G₀ (N * z) = ∫ z : ℝ, G₀ z := by
    calc
      _ = N * ∫ z : ℝ, G₀ (N * z) := by rw [← integral_const_mul]
      _ = N * (N⁻¹ * ∫ z : ℝ, G₀ z) := by
        rw [Measure.integral_comp_mul_left G₀ N]
        simp [abs_of_pos hNpos, smul_eq_mul]
      _ = ∫ z : ℝ, G₀ z := by field_simp [hNpos.ne']
  refine ⟨hG, ?_⟩
  calc
    ∫ z : ℝ, G z ≤ ∫ z : ℝ, G₀ z := hmoment.trans_eq hchange
    _ ≤ C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ) := hG₀moment
    _ ≤ C := by
      change C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ) ≤
        1 + C₀ * ∫ z : ℝ, jp z ^ (-2 : ℝ)
      exact le_add_of_nonneg_left (by norm_num)

private lemma log_lowPass_ratio (γ S x z : ℝ) (hγ : 0 ≤ γ) (hS : 10 ≤ S) :
    Real.log (S + jp (x - z)) ^ γ ≤
      Real.log (S + jp x) ^ γ *
        (1 + Real.log (1 + |z|) / Real.log 10) ^ γ := by
  let A := S + jp x
  let t := |z|
  have hA : 10 ≤ A := by dsimp [A]; linarith [jp_one_le x]
  have hApos : 0 < A := by linarith
  have ht : 0 ≤ t := abs_nonneg z
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  have hlogA10 : Real.log 10 ≤ Real.log A :=
    Real.log_le_log (by norm_num) hA
  have hlogT : 0 ≤ Real.log (1 + t) :=
    Real.log_nonneg (by nlinarith)
  have hjpSub : jp (x - z) ≤ jp x + t := by
    simpa [t] using jp_sub_le x z
  have harg : S + jp (x - z) ≤ A * (1 + t) := by
    have hAone : 1 ≤ A := le_trans (by norm_num) hA
    have hAt : t ≤ A * t := by
      calc
        t = 1 * t := by ring
        _ ≤ A * t := mul_le_mul_of_nonneg_right hAone ht
    dsimp [A]
    calc
      S + jp (x - z) ≤ S + jp x + t := by linarith [hjpSub]
      _ ≤ (S + jp x) + (S + jp x) * t := by nlinarith [hAt]
      _ = (S + jp x) * (1 + t) := by ring_nf
  have hleftpos : 0 < S + jp (x - z) := by
    nlinarith [hS, jp_one_le (x - z)]
  have hprodlog :
      Real.log (A * (1 + t)) = Real.log A + Real.log (1 + t) := by
    rw [Real.log_mul hApos.ne' (by positivity)]
  have hlogbase : Real.log (S + jp (x - z)) ≤
      Real.log A + Real.log (1 + t) := by
    calc
      Real.log (S + jp (x - z)) ≤ Real.log (A * (1 + t)) :=
        Real.log_le_log hleftpos harg
      _ = Real.log A + Real.log (1 + t) := hprodlog
  have hfactor : 1 ≤ Real.log A / Real.log 10 :=
    (le_div_iff₀ hlog10).2 (by simpa only [one_mul] using hlogA10)
  have hlogTbound : Real.log (1 + t) ≤
      Real.log A * (Real.log (1 + t) / Real.log 10) := by
    calc
      Real.log (1 + t) = 1 * Real.log (1 + t) := by ring
      _ ≤ (Real.log A / Real.log 10) * Real.log (1 + t) :=
        mul_le_mul_of_nonneg_right hfactor hlogT
      _ = Real.log A * (Real.log (1 + t) / Real.log 10) := by ring
  have hlogfinal : Real.log (S + jp (x - z)) ≤
      Real.log A * (1 + Real.log (1 + t) / Real.log 10) := by
    calc
      Real.log (S + jp (x - z)) ≤ Real.log A + Real.log (1 + t) := hlogbase
      _ ≤ Real.log A + Real.log A * (Real.log (1 + t) / Real.log 10) :=
        by nlinarith [hlogTbound]
      _ = Real.log A * (1 + Real.log (1 + t) / Real.log 10) := by ring_nf
  have hlognonneg : 0 ≤ Real.log (S + jp (x - z)) :=
    Real.log_nonneg (by nlinarith [hS, jp_one_le (x - z)])
  have hrightnonneg :
      0 ≤ Real.log A * (1 + Real.log (1 + t) / Real.log 10) := by
    positivity
  calc
    Real.log (S + jp (x - z)) ^ γ ≤
        (Real.log A * (1 + Real.log (1 + t) / Real.log 10)) ^ γ :=
      Real.rpow_le_rpow hlognonneg hlogfinal hγ
    _ = Real.log A ^ γ * (1 + Real.log (1 + t) / Real.log 10) ^ γ := by
      rw [Real.mul_rpow hlogA.le (by positivity)]

private lemma log_weight_growth (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ,
      (1 + Real.log (1 + |z|) / Real.log 10) ^ γ ≤ C * jp z := by
  let ε := 1 / (γ + 1)
  let A := ε⁻¹ * 2 ^ ε / Real.log 10
  let K := 1 + A
  let C := K ^ γ + 1
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεγ : ε * γ ≤ 1 := by
    dsimp [ε]
    have hden : 0 < γ + 1 := by linarith
    field_simp [hden.ne']
    nlinarith [hγ]
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith
  have hC : 0 < C := by
    dsimp [C]
    have hpow : 0 ≤ K ^ γ := Real.rpow_nonneg (by linarith) _
    linarith
  refine ⟨C, hC, ?_⟩
  intro z
  have ht : 1 ≤ 1 + |z| := le_add_of_nonneg_right (abs_nonneg z)
  have hjp : 1 ≤ jp z := jp_one_le z
  have hjppos : 0 < jp z := jp_pos z
  have hsum : 1 + |z| ≤ 2 * jp z := by
    have habs := abs_le_jp z
    nlinarith [hjp]
  have hlog : Real.log (1 + |z|) ≤ ε⁻¹ * (1 + |z|) ^ ε :=
    log_le_inv_mul_rpow hε ht
  have hlogbound : Real.log (1 + |z|) / Real.log 10 ≤ A * jp z ^ ε := by
    have hpow : (1 + |z|) ^ ε ≤ (2 * jp z) ^ ε :=
      Real.rpow_le_rpow (by positivity) hsum hε.le
    calc
      Real.log (1 + |z|) / Real.log 10 ≤
          (ε⁻¹ * (1 + |z|) ^ ε) / Real.log 10 :=
        div_le_div_of_nonneg_right hlog hlog10.le
      _ ≤ (ε⁻¹ * (2 * jp z) ^ ε) / Real.log 10 := by
        gcongr
      _ = A * jp z ^ ε := by
        rw [Real.mul_rpow (by norm_num) hjppos.le]
        dsimp [A]
        ring_nf
  have hjppow : 1 ≤ jp z ^ ε := Real.one_le_rpow hjp hε.le
  have hbase : 1 + Real.log (1 + |z|) / Real.log 10 ≤ K * jp z ^ ε := by
    dsimp [K, A] at *
    nlinarith [hlogbound, hjppow]
  have hpow :
      (1 + Real.log (1 + |z|) / Real.log 10) ^ γ ≤
        (K * jp z ^ ε) ^ γ :=
    Real.rpow_le_rpow
      (by
        have hlognonneg : 0 ≤ Real.log (1 + |z|) :=
          Real.log_nonneg (by nlinarith [abs_nonneg z])
        exact add_nonneg (by norm_num)
          (div_nonneg hlognonneg (Real.log_pos (by norm_num)).le))
      hbase hγ
  have hexpand : (K * jp z ^ ε) ^ γ = K ^ γ * jp z ^ (ε * γ) := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hjppos.le _),
      ← Real.rpow_mul hjppos.le]
  have hpowjp : jp z ^ (ε * γ) ≤ jp z := by
    calc
      jp z ^ (ε * γ) ≤ jp z ^ 1 :=
        Real.rpow_le_rpow_of_exponent_le hjp hεγ
      _ = jp z := by rw [Real.rpow_one]
  calc
    (1 + Real.log (1 + |z|) / Real.log 10) ^ γ ≤
        K ^ γ * jp z ^ (ε * γ) := by rw [← hexpand]; exact hpow
    _ ≤ C * jp z := by
      rw [show C = K ^ γ + 1 by rfl]
      calc
        K ^ γ * jp z ^ (ε * γ) ≤ K ^ γ * jp z :=
          mul_le_mul_of_nonneg_left hpowjp (Real.rpow_nonneg (by linarith) _)
        _ ≤ (K ^ γ + 1) * jp z := by
          have hmul := mul_nonneg
            (Real.rpow_nonneg (by linarith : 0 ≤ K) γ)
            (sub_nonneg.mpr (jp_one_le z))
          nlinarith [hmul]

private lemma lpKernel_log_moment (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℝ, 1 ≤ N →
      Integrable
        (fun z : ℝ => ‖lpKernel N z‖ *
          (1 + Real.log (1 + |z|) / Real.log 10) ^ γ) volume ∧
      ∫ z : ℝ, ‖lpKernel N z‖ *
        (1 + Real.log (1 + |z|) / Real.log 10) ^ γ ≤ C := by
  obtain ⟨Cg, hCg, hgrowth⟩ := log_weight_growth γ hγ
  obtain ⟨Cj, hCj, hj⟩ := lpKernel_jp_moment 1 (by norm_num)
  let C := 1 + Cg * Cj
  have hC : 0 < C := by
    dsimp [C]
    exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hCg.le hCj.le)
  refine ⟨C, hC, ?_⟩
  intro N hN
  obtain ⟨hkernel, hmoment⟩ := hj N hN
  let G : ℝ → ℝ := fun z =>
    ‖lpKernel N z‖ * (1 + Real.log (1 + |z|) / Real.log 10) ^ γ
  have hGmeas : AEStronglyMeasurable G volume := by
    have hKcont : Continuous (lpKernel N) := by
      change Continuous fun z : ℝ => (N : ℂ) * lpKernelOne (N * z)
      fun_prop
    have hweight : Continuous fun z : ℝ =>
        (1 + Real.log (1 + |z|) / Real.log 10) ^ γ := by
      have harg : Continuous fun z : ℝ => 1 + |z| := by fun_prop
      have hlog : Continuous fun z : ℝ => Real.log (1 + |z|) :=
        harg.log fun z => by positivity
      have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
      have hbase : Continuous fun z : ℝ =>
          1 + Real.log (1 + |z|) / Real.log 10 :=
        continuous_const.add (hlog.div_const (Real.log 10))
      have hbasepos (z : ℝ) : 0 < 1 + Real.log (1 + |z|) / Real.log 10 := by
        have hlogz : 0 ≤ Real.log (1 + |z|) :=
          Real.log_nonneg (by nlinarith [abs_nonneg z])
        exact add_pos_of_pos_of_nonneg zero_lt_one
          (div_nonneg hlogz hlog10.le)
      apply Continuous.rpow_const hbase
      exact fun z => Or.inl (ne_of_gt (hbasepos z))
    exact (hKcont.norm.mul hweight).aestronglyMeasurable
  have hpoint (z : ℝ) :
      G z ≤ Cg * (‖lpKernel N z‖ * jp z ^ (1 : ℝ)) := by
    have hh := hgrowth z
    have hnonneg := norm_nonneg (lpKernel N z)
    dsimp [G]
    calc
      ‖lpKernel N z‖ *
          (1 + Real.log (1 + |z|) / Real.log 10) ^ γ ≤
          ‖lpKernel N z‖ * (Cg * jp z) :=
        mul_le_mul_of_nonneg_left hh hnonneg
      _ = Cg * (‖lpKernel N z‖ * jp z) := by ring_nf
      _ = Cg * (‖lpKernel N z‖ * jp z ^ (1 : ℝ)) := by
        rw [Real.rpow_one]
  have hG : Integrable G volume := by
    apply (hkernel.const_mul Cg).mono' hGmeas
    filter_upwards with z
    have hnonneg : 0 ≤ ‖lpKernel N z‖ := norm_nonneg _
    calc
      ‖G z‖ = G z := by
        apply Real.norm_of_nonneg
        have hlognonneg : 0 ≤ Real.log (1 + |z|) :=
          Real.log_nonneg (by nlinarith [abs_nonneg z])
        have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
        have hweight : 0 ≤ 1 + Real.log (1 + |z|) / Real.log 10 :=
          add_nonneg (by norm_num) (div_nonneg hlognonneg hlog10.le)
        exact mul_nonneg hnonneg
          (Real.rpow_nonneg hweight _)
      _ ≤ Cg * (‖lpKernel N z‖ * jp z ^ (1 : ℝ)) := hpoint z
  have hmoment' : ∫ z : ℝ, G z ≤ Cg * Cj := by
    calc
      ∫ z : ℝ, G z ≤
          ∫ z : ℝ, Cg * (‖lpKernel N z‖ * jp z ^ (1 : ℝ)) :=
        integral_mono_ae hG (hkernel.const_mul Cg)
          (Filter.Eventually.of_forall hpoint)
      _ = Cg * ∫ z : ℝ, ‖lpKernel N z‖ * jp z ^ (1 : ℝ) := by
        rw [integral_const_mul]
      _ ≤ Cg * Cj := mul_le_mul_of_nonneg_left hmoment hCg.le
  refine ⟨hG, ?_⟩
  calc
    ∫ z : ℝ, G z ≤ Cg * Cj := hmoment'
    _ ≤ C := by
      change Cg * Cj ≤ 1 + Cg * Cj
      exact le_add_of_nonneg_left (by norm_num)

/-- The logarithmic weight is preserved by low pass convolution. -/
theorem weightedSup_log_lowPass_le (γ : ℝ) (hγ : 0 ≤ γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, 10 ≤ S → ∀ N : ℝ, 1 ≤ N → ∀ f : ℝ → ℂ,
      AEStronglyMeasurable f volume →
      weightedSup (fun x ↦ Real.log (S + jp x) ^ (-γ)) (lowPass N f) ≤
        ENNReal.ofReal C * weightedSup (fun x ↦ Real.log (S + jp x) ^ (-γ)) f := by
  obtain ⟨C, hC, hmoment⟩ := lpKernel_log_moment γ hγ
  refine ⟨C, hC, ?_⟩
  intro S hS N hN f hf
  let w : ℝ → ℝ := fun x => Real.log (S + jp x) ^ (-γ)
  let M := weightedSup w f
  by_cases hMtop : M = ⊤
  · have hright : ENNReal.ofReal C * M = ⊤ := by
      have hCpos : 0 < ENNReal.ofReal C := ENNReal.ofReal_pos.mpr hC
      simp [hMtop, hCpos.ne']
    rw [hright]
    exact le_top
  · have hM : M < ⊤ := lt_top_iff_ne_top.mpr hMtop
    obtain ⟨hkernel, hkernelBound⟩ := hmoment N hN
    let G : ℝ → ℝ := fun z =>
      ‖lpKernel N z‖ * (1 + Real.log (1 + |z|) / Real.log 10) ^ γ
    have hG : Integrable G volume := by simpa [G] using hkernel
    have hGshift (x : ℝ) : Integrable (fun y : ℝ => G (x - y)) volume := by
      exact (volume.measurePreserving_sub_left x).integrable_comp_of_integrable hG
    have hlogx (x : ℝ) : 0 < Real.log (S + jp x) :=
      Real.log_pos (by nlinarith [hS, jp_one_le x])
    have hwpos (x : ℝ) : 0 < w x :=
      Real.rpow_pos_of_pos (hlogx x) _
    have hfpoint (y : ℝ) :
        ‖f y‖ ≤ M.toReal * Real.log (S + jp y) ^ γ := by
      have hdiv := norm_le_weightedSup_div w f y (hwpos y) hM
      have hpow :
          (Real.log (S + jp y)) ^ (-γ) =
            ((Real.log (S + jp y)) ^ γ)⁻¹ :=
        Real.rpow_neg (hlogx y).le γ
      have heq : M.toReal / w y =
          M.toReal * Real.log (S + jp y) ^ γ := by
        change M.toReal / (Real.log (S + jp y) ^ (-γ)) = _
        rw [hpow]
        field_simp [(Real.rpow_pos_of_pos (hlogx y) γ).ne']
      exact hdiv.trans_eq heq
    have houtput (x : ℝ) :
        ‖lowPass N f x‖ ≤ M.toReal * Real.log (S + jp x) ^ γ * C := by
      let B := M.toReal * Real.log (S + jp x) ^ γ
      have hB : 0 ≤ B := by
        dsimp [B]
        exact mul_nonneg ENNReal.toReal_nonneg
          (Real.rpow_nonneg (hlogx x).le _)
      have hG' : Integrable (fun y : ℝ => G (x - y)) volume := hGshift x
      have hkernelCont : Continuous (fun y : ℝ => lpKernel N (x - y)) := by
        have hKcont : Continuous (lpKernel N) := by
          change Continuous fun z : ℝ => (N : ℂ) * lpKernelOne (N * z)
          fun_prop
        exact hKcont.comp (continuous_const.sub continuous_id)
      let H : ℝ → ℂ := fun y => lpKernel N (x - y) * f y
      have hHmeas : AEStronglyMeasurable H volume :=
        hkernelCont.aestronglyMeasurable.mul hf
      have hinput (y : ℝ) :
          ‖f y‖ ≤ B * (1 + Real.log (1 + |x - y|) / Real.log 10) ^ γ := by
        have hratio := log_lowPass_ratio γ S x (x - y) hγ hS
        have hratio' :
            Real.log (S + jp y) ^ γ ≤
              Real.log (S + jp x) ^ γ *
                (1 + Real.log (1 + |x - y|) / Real.log 10) ^ γ := by
          simpa [show x - (x - y) = y by ring] using hratio
        calc
          ‖f y‖ ≤ M.toReal * Real.log (S + jp y) ^ γ := hfpoint y
          _ ≤ M.toReal * (Real.log (S + jp x) ^ γ *
              (1 + Real.log (1 + |x - y|) / Real.log 10) ^ γ) :=
            mul_le_mul_of_nonneg_left hratio' (ENNReal.toReal_nonneg)
          _ = B * (1 + Real.log (1 + |x - y|) / Real.log 10) ^ γ := by
            dsimp [B]
            ring_nf
      have hpoint (y : ℝ) : ‖H y‖ ≤ B * G (x - y) := by
        dsimp [H, G]
        rw [norm_mul]
        calc
          ‖lpKernel N (x - y)‖ * ‖f y‖ ≤
              ‖lpKernel N (x - y)‖ *
                (B * (1 + Real.log (1 + |x - y|) / Real.log 10) ^ γ) :=
            mul_le_mul_of_nonneg_left (hinput y) (norm_nonneg _)
          _ = B * (‖lpKernel N (x - y)‖ *
              (1 + Real.log (1 + |x - y|) / Real.log 10) ^ γ) := by ring_nf
      have hHint : Integrable H volume := by
        apply (hG'.const_mul B).mono' hHmeas
        filter_upwards with y
        exact hpoint y
      have hrepresentation : lowPass N f x = ∫ y : ℝ, H y := by
        rfl
      calc
        ‖lowPass N f x‖ = ‖∫ y : ℝ, H y‖ := by rw [hrepresentation]
        _ ≤ ∫ y : ℝ, ‖H y‖ := norm_integral_le_integral_norm H
        _ ≤ ∫ y : ℝ, B * G (x - y) :=
          integral_mono_ae hHint.norm (hG'.const_mul B)
            (Filter.Eventually.of_forall hpoint)
        _ = B * ∫ y : ℝ, G (x - y) := by rw [integral_const_mul]
        _ = B * ∫ z : ℝ, G z := by
          congr 1
          let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.ofInvolutive
            (fun y : ℝ => x - y) (by intro y; dsimp; ring) (by fun_prop)
          simpa only [MeasurableEquiv.ofInvolutive_apply] using
            (volume.measurePreserving_sub_left x).integral_comp e.measurableEmbedding G
        _ ≤ B * C := mul_le_mul_of_nonneg_left hkernelBound hB
    have hpointENN (x : ℝ) :
        ENNReal.ofReal (w x) * ‖lowPass N f x‖ₑ ≤
          ENNReal.ofReal (C * M.toReal) := by
      have hweight : 0 ≤ w x := (hwpos x).le
      have hcancel :
          Real.log (S + jp x) ^ (-γ) * Real.log (S + jp x) ^ γ = 1 := by
        rw [← Real.rpow_add (hlogx x), show -γ + γ = 0 by ring_nf,
          Real.rpow_zero]
      have hreal : w x * ‖lowPass N f x‖ ≤ C * M.toReal := by
        calc
          w x * ‖lowPass N f x‖ ≤
              w x * (M.toReal * Real.log (S + jp x) ^ γ * C) :=
            mul_le_mul_of_nonneg_left (houtput x) hweight
          _ = C * M.toReal := by
            dsimp [w]
            calc
              _ = (Real.log (S + jp x) ^ (-γ) *
                  Real.log (S + jp x) ^ γ) * (M.toReal * C) := by ring_nf
              _ = C * M.toReal := by rw [hcancel]; ring_nf
      rw [← ofReal_norm, ← ENNReal.ofReal_mul hweight]
      exact ENNReal.ofReal_le_ofReal hreal
    have hRHS : ENNReal.ofReal C * M = ENNReal.ofReal (C * M.toReal) := by
      calc
        ENNReal.ofReal C * M = ENNReal.ofReal C * ENNReal.ofReal M.toReal := by
          rw [ENNReal.ofReal_toReal (ne_of_lt hM)]
        _ = ENNReal.ofReal (C * M.toReal) := (ENNReal.ofReal_mul hC.le).symm
    change (⨆ x : ℝ, ENNReal.ofReal (w x) * ‖lowPass N f x‖ₑ) ≤ _
    refine iSup_le fun x => ?_
    exact (hpointENN x).trans_eq hRHS.symm

end InfiniteVolume

end
end
