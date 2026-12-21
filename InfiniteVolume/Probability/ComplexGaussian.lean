module

public import InfiniteVolume.Frozen.Defs.StdComplexGaussian
public import Mathlib.Probability.ProductMeasure
import InfiniteVolume.GFF.Basic
import InfiniteVolume.Probability.GaussianMoments
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Basic

/-!
# Gaussian estimates for complex Gaussian coefficients

Tail bounds, finite-dimensional Gaussian laws, exponential moments, and the density of the
standard complex Gaussian.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

noncomputable section

namespace InfiniteVolume

private lemma stdComplexGaussian_eq_linearMap :
    stdComplexGaussian =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.equivRealProdCLM.symm := by
  rw [stdComplexGaussian]
  congr 1

private lemma isGaussian_stdComplexGaussian : IsGaussian stdComplexGaussian := by
  rw [stdComplexGaussian_eq_linearMap]
  infer_instance

private def gaussianProjection (a b : ℝ) : ℂ →L[ℝ] ℝ :=
  a • Complex.reCLM + b • Complex.imCLM

private lemma gaussianProjection_mean (a b : ℝ) :
    ∫ z, gaussianProjection a b z ∂stdComplexGaussian = 0 := by
  rw [stdComplexGaussian_eq_linearMap, integral_map (by fun_prop) (by fun_prop)]
  have hcomp : gaussianProjection a b ∘ Complex.equivRealProdCLM.symm =
      fun p : ℝ × ℝ ↦ a * p.1 + b * p.2 := by
    funext p
    simp [gaussianProjection, Complex.equivRealProdCLM_symm_apply]
  change ∫ p, (gaussianProjection a b ∘ Complex.equivRealProdCLM.symm) p
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0
  rw [hcomp]
  have hid : Integrable id (gaussianReal 0 1) := IsGaussian.integrable_id
  have hfirst : Integrable (fun x : ℝ ↦ a * x) (gaussianReal 0 1) := by
    simpa [mul_comm] using hid.const_mul a
  have hsecond : Integrable (fun x : ℝ ↦ b * x) (gaussianReal 0 1) := by
    simpa [mul_comm] using hid.const_mul b
  rw [integral_add (hfirst.comp_fst _) (hsecond.comp_snd _), integral_fun_fst,
    integral_fun_snd, integral_const_mul, integral_const_mul]
  simp

private lemma gaussianProjection_variance (a b : ℝ) :
    Var[gaussianProjection a b; stdComplexGaussian] = a ^ 2 + b ^ 2 := by
  rw [stdComplexGaussian_eq_linearMap, variance_map (by fun_prop) (by fun_prop)]
  have hcomp : gaussianProjection a b ∘ Complex.equivRealProdCLM.symm =
      fun p : ℝ × ℝ ↦ a * p.1 + b * p.2 := by
    funext p
    simp [gaussianProjection, Complex.equivRealProdCLM_symm_apply]
  have hbase : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have hfirst : MemLp (fun x : ℝ ↦ a * x) 2 (gaussianReal 0 1) := by
    simpa [mul_comm] using hbase.const_mul a
  have hsecond : MemLp (fun x : ℝ ↦ b * x) 2 (gaussianReal 0 1) := by
    simpa [mul_comm] using hbase.const_mul b
  change variance (gaussianProjection a b ∘ Complex.equivRealProdCLM.symm)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) = _
  rw [hcomp, variance_add_prod hfirst hsecond]
  rw [variance_const_mul, variance_const_mul]
  simp only [variance_fun_id_gaussianReal]
  norm_num

private lemma hasLaw_gaussianProjection (a b : ℝ) :
    HasLaw (gaussianProjection a b)
      (gaussianReal 0 ((a ^ 2 + b ^ 2).toNNReal)) stdComplexGaussian := by
  have hL : HasGaussianLaw (gaussianProjection a b) stdComplexGaussian :=
    (isGaussian_stdComplexGaussian.hasGaussianLaw_id).map_of_measurable _ (by fun_prop)
  have hmap := hL.map_eq_gaussianReal
  rw [gaussianProjection_mean, gaussianProjection_variance] at hmap
  exact ⟨hL.aemeasurable, hmap⟩

private abbrev coefficientMeasure : Measure (ℤ → ℂ) :=
  Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian

private lemma coefficient_hasLaw (k : ℤ) :
    HasLaw (fun g : ℤ → ℂ ↦ g k) stdComplexGaussian coefficientMeasure :=
  (measurePreserving_eval_infinitePi (fun _ : ℤ ↦ stdComplexGaussian) k).hasLaw

private lemma coefficientProjection_hasLaw (a b : ℤ → ℝ) (k : ℤ) :
    HasLaw (fun g : ℤ → ℂ ↦ gaussianProjection (a k) (b k) (g k))
      (gaussianReal 0 ((a k ^ 2 + b k ^ 2).toNNReal)) coefficientMeasure :=
  (hasLaw_gaussianProjection (a k) (b k)).fun_comp (coefficient_hasLaw k)

private lemma coefficientProjection_variance (a b : ℤ → ℝ) (k : ℤ) :
    Var[fun g : ℤ → ℂ ↦ gaussianProjection (a k) (b k) (g k); coefficientMeasure] =
      a k ^ 2 + b k ^ 2 := by
  let h := coefficientProjection_hasLaw a b k
  rw [← variance_id_map h.aemeasurable, h.map_eq]
  simp only [variance_id_gaussianReal]
  exact Real.coe_toNNReal _ (by positivity)

private lemma gaussianProjection_sum_map (S : Finset ℤ) (a b : ℤ → ℝ) :
    coefficientMeasure.map (fun g ↦ ∑ k ∈ S, gaussianProjection (a k) (b k) (g k)) =
      gaussianReal 0 (∑ k ∈ S, (a k ^ 2 + b k ^ 2)).toNNReal := by
  classical
  let X : ℤ → (ℤ → ℂ) → ℝ := fun k g ↦ gaussianProjection (a k) (b k) (g k)
  have hIndep : iIndepFun X coefficientMeasure := by
    simpa [X, coefficientMeasure] using
      (iIndepFun_infinitePi (P := fun _ : ℤ ↦ stdComplexGaussian)
        (X := fun k z ↦ gaussianProjection (a k) (b k) z) (by fun_prop))
  have hsum_gauss : HasGaussianLaw (fun g ↦ ∑ k ∈ S, X k g) coefficientMeasure := by
    let I := {k // k ∈ S}
    have hI : iIndepFun (fun i : I ↦ X i.1) coefficientMeasure :=
      hIndep.precomp Subtype.val_injective
    have hX : ∀ i : I, HasGaussianLaw (X i.1) coefficientMeasure := by
      intro i
      exact (coefficientProjection_hasLaw a b i.1).hasGaussianLaw
    have hsum := hI.hasGaussianLaw_fun_sum hX
    apply hsum.congr
    filter_upwards [] with g
    simpa [X, I] using Finset.sum_attach S (fun k ↦ X k g)
  have hmem : ∀ k ∈ S, MemLp (X k) 2 coefficientMeasure := by
    intro k hk
    exact (coefficientProjection_hasLaw a b k).memLp
      (memLp_id_gaussianReal' 2 (by norm_num))
  have hpair : Set.Pairwise (↑S) fun k l ↦ X k ⟂ᵢ[coefficientMeasure] X l := by
    intro k hk l hl hkl
    exact hIndep.indepFun hkl
  have hsumFun : (fun g ↦ ∑ k ∈ S, X k g) = ∑ k ∈ S, X k := by
    funext g
    simp only [Finset.sum_apply]
  have hvar : Var[fun g ↦ ∑ k ∈ S, X k g; coefficientMeasure] =
      ∑ k ∈ S, (a k ^ 2 + b k ^ 2) := by
    rw [hsumFun, IndepFun.variance_sum hmem hpair]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simpa [X] using coefficientProjection_variance a b k
  have hmeanK (k : ℤ) : ∫ g, X k g ∂coefficientMeasure = 0 := by
    have h := (coefficientProjection_hasLaw a b k).integral_comp
      (f := id) (by fun_prop)
    simpa [X, integral_id_gaussianReal] using h
  have hmean : ∫ g, (∑ k ∈ S, X k g) ∂coefficientMeasure = 0 := by
    rw [integral_finsetSum S (fun k hk ↦
      (coefficientProjection_hasLaw a b k).integrable IsGaussian.integrable_id)]
    exact Finset.sum_eq_zero fun k hk ↦ hmeanK k
  have hmap := hsum_gauss.map_eq_gaussianReal
  rw [hmean, hvar] at hmap
  exact hmap

private lemma sum_re_variance_eq (S : Finset ℤ) (c : ℤ → ℂ) :
    (∑ k ∈ S, ((c k).re ^ 2 + (-((c k).im)) ^ 2)).toNNReal =
      ∑ k ∈ S, ‖c k‖₊ ^ 2 := by
  have hnonneg : ∀ k ∈ S, 0 ≤ (c k).re ^ 2 + (-((c k).im)) ^ 2 := by
    intro k hk
    positivity
  have hsum : 0 ≤ ∑ k ∈ S, ((c k).re ^ 2 + (-((c k).im)) ^ 2) := by
    exact Finset.sum_nonneg fun k hk ↦ hnonneg k hk
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ hsum, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [NNReal.coe_pow, coe_nnnorm]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma sum_im_variance_eq (S : Finset ℤ) (c : ℤ → ℂ) :
    (∑ k ∈ S, ((c k).im ^ 2 + (c k).re ^ 2)).toNNReal =
      ∑ k ∈ S, ‖c k‖₊ ^ 2 := by
  have hnonneg : ∀ k ∈ S, 0 ≤ (c k).im ^ 2 + (c k).re ^ 2 := by
    intro k hk
    positivity
  have hsum : 0 ≤ ∑ k ∈ S, ((c k).im ^ 2 + (c k).re ^ 2) := by
    exact Finset.sum_nonneg fun k hk ↦ hnonneg k hk
  apply NNReal.coe_injective
  rw [Real.coe_toNNReal _ hsum, NNReal.coe_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp only [NNReal.coe_pow, coe_nnnorm]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- SF6(a): Gaussian tail. -/
theorem gaussianReal_abs_gt_le (v : NNReal) (hv : v ≠ 0) (lam : ℝ) (hlam : 0 ≤ lam) :
    gaussianReal 0 v {x | lam < |x|} ≤ ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (2 * v)))) := by
  let t : ℝ := lam / v
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hInt : Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal t
  have hIntNeg : Integrable (fun x : ℝ => Real.exp (-t * x)) (gaussianReal 0 v) :=
    integrable_exp_mul_gaussianReal (-t)
  have hpos := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) lam ht hInt
  have hneg := measure_le_le_exp_mul_mgf (μ := gaussianReal 0 v) (X := id) (-lam)
    (neg_nonpos.mpr ht) hIntNeg
  rw [mgf_id_gaussianReal] at hpos hneg
  have hbound : Real.exp (-t * lam) * Real.exp (v * t ^ 2 / 2) =
      Real.exp (-(lam ^ 2 / (2 * v))) := by
    rw [← Real.exp_add]
    congr 1
    dsimp [t]
    field_simp
    ring
  have hposEq : Real.exp (-t * lam) *
      (fun q : ℝ => Real.exp (0 * q + v * q ^ 2 / 2)) t =
        Real.exp (-(lam ^ 2 / (2 * v))) := by
    simpa only [zero_mul, zero_add] using hbound
  have hposENN : (gaussianReal 0 v) {x | lam ≤ x} ≤
      ENNReal.ofReal (Real.exp (-(lam ^ 2 / (2 * v)))) := by
    have h := hpos.trans_eq hposEq
    rw [← ofReal_measureReal (μ := gaussianReal 0 v)]
    exact ENNReal.ofReal_le_ofReal h
  have hnegENN : (gaussianReal 0 v) {x | x ≤ -lam} ≤
      ENNReal.ofReal (Real.exp (-(lam ^ 2 / (2 * v)))) := by
    have hboundNeg : Real.exp (-(-t) * (-lam)) * Real.exp (v * (-t) ^ 2 / 2) =
        Real.exp (-(lam ^ 2 / (2 * v))) := by
      convert hbound using 1; ring_nf
    have hnegEq : Real.exp (-(-t) * (-lam)) *
        (fun q : ℝ => Real.exp (0 * q + v * q ^ 2 / 2)) (-t) =
          Real.exp (-(lam ^ 2 / (2 * v))) := by
      simpa only [zero_mul, zero_add] using hboundNeg
    have h := hneg.trans_eq hnegEq
    rw [← ofReal_measureReal (μ := gaussianReal 0 v)]
    exact ENNReal.ofReal_le_ofReal h
  have hsub : {x : ℝ | lam < |x|} ⊆ {x | lam ≤ x} ∪ {x | x ≤ -lam} := by
    intro x hx
    change lam < |x| at hx
    change lam ≤ x ∨ x ≤ -lam
    by_cases hx0 : 0 ≤ x
    · exact Or.inl (by simpa [abs_of_nonneg hx0] using le_of_lt hx)
    · have hxneg : x < 0 := lt_of_not_ge hx0
      rw [abs_of_neg hxneg] at hx
      exact Or.inr (by linarith)
  calc
    (gaussianReal 0 v) {x | lam < |x|} ≤
        (gaussianReal 0 v) ({x | lam ≤ x} ∪ {x | x ≤ -lam}) := measure_mono hsub
    _ ≤ (gaussianReal 0 v) {x | lam ≤ x} + (gaussianReal 0 v) {x | x ≤ -lam} :=
      measure_union_le ({x | lam ≤ x}) ({x | x ≤ -lam})
    _ ≤ ENNReal.ofReal (Real.exp (-(lam ^ 2 / (2 * v)))) +
        ENNReal.ofReal (Real.exp (-(lam ^ 2 / (2 * v)))) := add_le_add hposENN hnegENN
    _ = ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (2 * v)))) := by
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
      congr 1
      ring

/-- SF6(b): real and imaginary parts of a finite combination of independent standard complex
Gaussians are centred Gaussians with variance `∑ |c_k|²`. -/
theorem map_re_sum_infinitePi (S : Finset ℤ) (c : ℤ → ℂ) :
    (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian).map
        (fun g ↦ (∑ k ∈ S, c k * g k).re) = gaussianReal 0 (∑ k ∈ S, ‖c k‖₊ ^ 2) ∧
    (Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian).map
        (fun g ↦ (∑ k ∈ S, c k * g k).im) =
      gaussianReal 0 (∑ k ∈ S, ‖c k‖₊ ^ 2) := by
  constructor
  · let a : ℤ → ℝ := fun k ↦ (c k).re
    let b : ℤ → ℝ := fun k ↦ -((c k).im)
    have h := gaussianProjection_sum_map S a b
    have hf : (fun g : ℤ → ℂ ↦ (∑ k ∈ S, c k * g k).re) =
        fun g ↦ ∑ k ∈ S, gaussianProjection (a k) (b k) (g k) := by
      funext g
      simp only [Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
      simp only [gaussianProjection, add_apply, smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, a, b]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hv : (∑ k ∈ S, (a k ^ 2 + b k ^ 2)).toNNReal =
        ∑ k ∈ S, ‖c k‖₊ ^ 2 := by
      dsimp [a, b]
      exact sum_re_variance_eq S c
    calc
      coefficientMeasure.map (fun g : ℤ → ℂ ↦ (∑ k ∈ S, c k * g k).re) =
          coefficientMeasure.map (fun g ↦ ∑ k ∈ S, gaussianProjection (a k) (b k) (g k)) := by
        rw [hf]
      _ = gaussianReal 0 (∑ k ∈ S, (a k ^ 2 + b k ^ 2)).toNNReal := h
      _ = gaussianReal 0 (∑ k ∈ S, ‖c k‖₊ ^ 2) := by rw [hv]
  · let a : ℤ → ℝ := fun k ↦ (c k).im
    let b : ℤ → ℝ := fun k ↦ (c k).re
    have h := gaussianProjection_sum_map S a b
    have hf : (fun g : ℤ → ℂ ↦ (∑ k ∈ S, c k * g k).im) =
        fun g ↦ ∑ k ∈ S, gaussianProjection (a k) (b k) (g k) := by
      funext g
      simp only [Complex.im_sum, Complex.mul_im]
      simp only [gaussianProjection, add_apply, smul_apply, Complex.reCLM_apply,
        Complex.imCLM_apply, a, b]
      apply Finset.sum_congr rfl
      intro k hk
      ring
    have hv : (∑ k ∈ S, (a k ^ 2 + b k ^ 2)).toNNReal =
        ∑ k ∈ S, ‖c k‖₊ ^ 2 := by
      dsimp [a, b]
      exact sum_im_variance_eq S c
    calc
      coefficientMeasure.map (fun g : ℤ → ℂ ↦ (∑ k ∈ S, c k * g k).im) =
          coefficientMeasure.map (fun g ↦ ∑ k ∈ S, gaussianProjection (a k) (b k) (g k)) := by
        rw [hf]
      _ = gaussianReal 0 (∑ k ∈ S, (a k ^ 2 + b k ^ 2)).toNNReal := h
      _ = gaussianReal 0 (∑ k ∈ S, ‖c k‖₊ ^ 2) := by rw [hv]

/-- SF6(c): `E e^{s|γ|²} = (1 - 2s)⁻¹` for `s < 1/2`. -/
theorem lintegral_exp_mul_norm_sq_stdComplexGaussian (s : ℝ) (hs : s < 1 / 2) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (s * ‖z‖ ^ 2)) ∂stdComplexGaussian =
      ENNReal.ofReal (1 - 2 * s)⁻¹ := by
  have hfactor : (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (Real.exp (s * ‖Complex.measurableEquivRealProd.symm p‖ ^ 2))) =
      fun p ↦ ENNReal.ofReal (Real.exp (s * p.1 ^ 2)) *
        ENNReal.ofReal (Real.exp (s * p.2 ^ 2)) := by
    funext p
    rw [Complex.measurableEquivRealProd_symm_apply, Complex.sq_norm,
      Complex.normSq_apply]
    rw [show s * (p.1 * p.1 + p.2 * p.2) = s * p.1 ^ 2 + s * p.2 ^ 2 by ring]
    rw [Real.exp_add, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  have hbase : 0 < 1 - 2 * s := by linarith
  have hpow : ((1 - 2 * s) ^ (-(1 / 2 : ℝ))) ^ 2 = (1 - 2 * s)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
    norm_num [Real.rpow_neg_one]
  rw [stdComplexGaussian, MeasureTheory.lintegral_map_equiv]
  rw [hfactor]
  rw [lintegral_prod_mul (f := fun x : ℝ ↦ ENNReal.ofReal (Real.exp (s * x ^ 2)))
    (g := fun y : ℝ ↦ ENNReal.ofReal (Real.exp (s * y ^ 2))) (by fun_prop) (by fun_prop)]
  rw [lintegral_exp_mul_sq_gaussianReal hs]
  calc
    ENNReal.ofReal ((1 - 2 * s) ^ (-(1 / 2 : ℝ))) *
        ENNReal.ofReal ((1 - 2 * s) ^ (-(1 / 2 : ℝ))) =
      ENNReal.ofReal ((1 - 2 * s) ^ (-(1 / 2 : ℝ)) *
        (1 - 2 * s) ^ (-(1 / 2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
    _ = ENNReal.ofReal (1 - 2 * s)⁻¹ := by
      congr 1
      rw [← pow_two, hpow]

private lemma map_withDensity_measurePreserving_equiv {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}
    (e : α ≃ᵐ β) (hMP : MeasurePreserving e μ ν) (f : α → ℝ≥0∞)
    (hf : Measurable f) :
    (μ.withDensity f).map e = ν.withDensity (fun y ↦ f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply f (hs.preimage e.measurable),
    withDensity_apply _ hs]
  calc
    ∫⁻ x in e ⁻¹' s, f x ∂μ =
        ∫⁻ x in e ⁻¹' s, (fun y ↦ f (e.symm y)) (e x) ∂μ := by
      apply setLIntegral_congr_fun_ae (hs.preimage e.measurable)
      filter_upwards [] with x hx
      simp
    _ = ∫⁻ y in s, f (e.symm y) ∂ν :=
      hMP.setLIntegral_comp_preimage hs (hf.comp e.symm.measurable)

/-- SF6(d): the density `(2π)⁻¹ e^{-|z|²/2}` of the standard complex Gaussian. -/
theorem stdComplexGaussian_eq_withDensity :
    stdComplexGaussian = volume.withDensity fun z : ℂ ↦
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2 / 2))) := by
  have hgauss : gaussianReal 0 (1 : NNReal) =
      volume.withDensity (gaussianPDF 0 1) := by
    rw [gaussianReal_of_var_ne_zero 0 (v := (1 : NNReal)) (by norm_num)]
  have hpdf (x : ℝ) : gaussianPDFReal 0 1 x =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x ^ 2) / 2) := by
    simp [gaussianPDFReal, div_eq_mul_inv]
  have hconst : (Real.sqrt (2 * Real.pi))⁻¹ *
      (Real.sqrt (2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    calc
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ =
          ((Real.sqrt (2 * Real.pi)) ^ 2)⁻¹ := by rw [← pow_two, inv_pow]
      _ = (2 * Real.pi)⁻¹ := by rw [Real.sq_sqrt (by positivity)]
  have hvol : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm
  rw [stdComplexGaussian, hgauss]
  rw [prod_withDensity (measurable_gaussianPDF 0 1) (measurable_gaussianPDF 0 1)]
  rw [← Measure.volume_eq_prod ℝ ℝ]
  rw [map_withDensity_measurePreserving_equiv _ hvol
    (fun p : ℝ × ℝ ↦ gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2) (by fun_prop)]
  have hden : (fun z : ℂ ↦ gaussianPDF 0 1 (Complex.measurableEquivRealProd z).1 *
      gaussianPDF 0 1 (Complex.measurableEquivRealProd z).2) =
      fun z ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2 / 2))) := by
    funext z
    simp only [Complex.measurableEquivRealProd_apply]
    have hreal : gaussianPDFReal 0 1 z.re * gaussianPDFReal 0 1 z.im =
        (2 * Real.pi)⁻¹ * Real.exp (-(‖z‖ ^ 2 / 2)) := by
      rw [hpdf z.re, hpdf z.im]
      calc
        _ = ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹) *
            (Real.exp (-(z.re ^ 2) / 2) * Real.exp (-(z.im ^ 2) / 2)) := by ring
        _ = _ := by
          rw [← Real.exp_add, hconst]
          congr 1
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring_nf
    rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 z.re),
      hreal]
  change volume.withDensity (fun z : ℂ ↦ gaussianPDF 0 1
      (Complex.measurableEquivRealProd z).1 * gaussianPDF 0 1
      (Complex.measurableEquivRealProd z).2) = _
  rw [hden]

end InfiniteVolume

end
