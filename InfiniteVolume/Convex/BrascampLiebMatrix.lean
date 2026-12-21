module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import InfiniteVolume.Convex.BrascampLieb
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import InfiniteVolume.Convex.PrekopaLeindler
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Brascamp–Lieb comparison for a positive definite quadratic form

The matrix form is obtained from the standard Gaussian comparison by whitening the
quadratic form and transporting Lebesgue measure through the corresponding linear map.

This module is formalized and checked but not imported by the main results, which use the scalar
comparison of `InfiniteVolume/Convex/BrascampLieb.lean` (Deviation 15 in
`docs/ERRATA-AND-DEVIATIONS.md`).
-/

public section

open MeasureTheory ProbabilityTheory
open Matrix
open scoped ENNReal MatrixOrder Pointwise

namespace InfiniteVolume

private theorem volume_pi_eq (n : ℕ) :
    (volume : Measure (Fin n → ℝ)) = Measure.pi (fun _ : Fin n ↦ (volume : Measure ℝ)) := by
  symm
  apply Measure.pi_eq
  intro s hs
  rw [volume_pi_pi]

private theorem gaussian_pi_eq_density (n : ℕ) :
    Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun x ↦ Finset.univ.prod fun i ↦ gaussianPDF 0 1 (x i)) := by
  classical
  apply Measure.pi_eq
  intro s hs
  have hsbox : MeasurableSet (Set.univ.pi s) :=
    MeasurableSet.pi (Set.to_countable _) fun i _ ↦ hs i
  rw [withDensity_apply _ hsbox]
  have hbox :
      (∫⁻ x in Set.univ.pi s,
        Finset.univ.prod fun i ↦ gaussianPDF 0 1 (x i) ∂(volume : Measure (Fin n → ℝ))) =
        Finset.univ.prod fun i ↦ gaussianReal 0 1 (s i) := by
    rw [volume_pi_eq n]
    have hboxmeas : MeasurableSet (Set.univ.pi s) := hsbox
    have hprod (x : Fin n → ℝ) :
        (Finset.univ.prod fun i ↦ gaussianPDF 0 1 (x i)) =
          ENNReal.ofReal (Finset.univ.prod fun i ↦ gaussianPDFReal 0 1 (x i)) := by
      rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ gaussianPDFReal_nonneg 0 1 (x i))]
      simp only [gaussianPDF]
    have hprodInt : Integrable
        (fun x : Fin n → ℝ ↦ Finset.univ.prod fun i ↦ gaussianPDFReal 0 1 (x i))
        (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
      apply Integrable.fintype_prod_dep
      intro i
      exact integrable_gaussianPDFReal 0 1
    have hfactor_int :
        (∫ x in Set.univ.pi s,
          Finset.univ.prod fun i ↦ gaussianPDFReal 0 1 (x i)
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) =
          Finset.univ.prod fun i ↦
            ∫ x in s i, gaussianPDFReal 0 1 x ∂(volume : Measure ℝ) := by
      rw [← integral_indicator hboxmeas]
      have hfactor_fun :
        (fun x : Fin n → ℝ ↦
          (Set.univ.pi s).indicator
            (fun y ↦ Finset.univ.prod fun i ↦ gaussianPDFReal 0 1 (y i)) x) =
          fun x ↦ Finset.univ.prod fun i ↦ (s i).indicator (gaussianPDFReal 0 1) (x i) := by
        funext x
        by_cases hx : ∀ i, x i ∈ s i
        · have hx' : x ∈ Set.univ.pi s := by simpa using hx
          simp [hx, hx']
        · obtain ⟨i, hi⟩ := not_forall.mp hx
          have hx' : x ∉ Set.univ.pi s := by
            simp only [Set.mem_univ_pi]
            intro hall
            exact hi (hall i)
          change (if x ∈ Set.univ.pi s then
              Finset.univ.prod fun i ↦ gaussianPDFReal 0 1 (x i) else 0) = _
          rw [ite_eq_right hx']
          rw [Finset.prod_eq_zero (Finset.mem_univ i)]
          simp [hi]
      rw [hfactor_fun, integral_fintype_prod_eq_prod]
      apply Finset.prod_congr rfl
      intro i hi
      rw [integral_indicator (hs i)]
    have hfactor_nonneg (i : Fin n) :
        0 ≤ ∫ x in s i, gaussianPDFReal 0 1 x ∂(volume : Measure ℝ) := by
      exact setIntegral_nonneg (hs i) (fun x _ ↦ gaussianPDFReal_nonneg 0 1 x)
    calc
      _ = ∫⁻ x in Set.univ.pi s,
          ENNReal.ofReal (Finset.univ.prod fun i ↦ gaussianPDFReal 0 1 (x i))
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) := by
            apply setLIntegral_congr_fun hboxmeas
            intro x hx
            exact hprod x
      _ = ENNReal.ofReal (∫ x in Set.univ.pi s,
          Finset.univ.prod fun i ↦ gaussianPDFReal 0 1 (x i)
          ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))) :=
            (ofReal_integral_eq_lintegral_ofReal hprodInt.restrict
              (ae_of_all _ fun x ↦ Finset.prod_nonneg fun i hi ↦
                gaussianPDFReal_nonneg 0 1 (x i))).symm
      _ = ENNReal.ofReal (Finset.univ.prod fun i ↦
          ∫ x in s i, gaussianPDFReal 0 1 x ∂(volume : Measure ℝ)) := by
            rw [hfactor_int]
      _ = Finset.univ.prod fun i ↦ gaussianReal 0 1 (s i) := by
            simp_rw [gaussianReal_apply_eq_integral 0 one_ne_zero]
            rw [← ENNReal.ofReal_prod_of_nonneg (fun i hi ↦ hfactor_nonneg i)]
  rw [hbox]

private noncomputable def whiteningMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := CFC.sqrt ((2 : ℝ) • A)

private theorem whiteningMatrix_posDef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) : (whiteningMatrix A).PosDef := by
  apply (Matrix.isStrictlyPositive_iff_posDef).mp
  apply IsStrictlyPositive.sqrt
  exact (Matrix.isStrictlyPositive_iff_posDef).mpr (Matrix.PosDef.smul hA (by norm_num))

private theorem whiteningMatrix_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) :
    whiteningMatrix A * whiteningMatrix A = (2 : ℝ) • A := by
  rw [whiteningMatrix]
  apply CFC.sqrt_mul_sqrt_self
  exact (Matrix.PosDef.smul hA (by norm_num)).posSemidef.nonneg

private noncomputable def whiteningEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := by
  let B := whiteningMatrix A
  have hB : B.PosDef := whiteningMatrix_posDef hA
  apply LinearEquiv.ofBijective (Matrix.mulVecLin B)
  exact ⟨hB.mulVec_injective, LinearMap.injective_iff_surjective.mp hB.mulVec_injective⟩

private theorem lintegral_comp_linearEquiv {n : ℕ}
    (T : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ≥0∞)
    (hg : Measurable g) :
    (∫⁻ x, g (T x) ∂(volume : Measure (Fin n → ℝ))) =
      ENNReal.ofReal |(LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹| *
        ∫⁻ x, g x ∂(volume : Measure (Fin n → ℝ)) := by
  have hdet : LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det T).ne_zero
  calc
    _ = ∫⁻ y, g y ∂(Measure.map (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) volume) := by
      symm
      exact lintegral_map hg (by fun_prop)
    _ = ∫⁻ y, g y ∂(ENNReal.ofReal
        |(LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹| • volume) := by
      rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet]
    _ = _ := by simp [lintegral_smul_measure]

private theorem whitening_quadratic {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (x : Fin n → ℝ) :
    x ⬝ᵥ A *ᵥ x = (Finset.univ.sum fun i ↦ ((whiteningMatrix A *ᵥ x) i) ^ 2) / 2 := by
  let B := whiteningMatrix A
  have hBpos : B.PosDef := whiteningMatrix_posDef hA
  have hBsymm : Bᵀ = B := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M i j)
      hBpos.posSemidef.isHermitian.eq
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using h
  have hBsq : Bᵀ * B = (2 : ℝ) • A := by
    rw [hBsymm, whiteningMatrix_sq A hA]
  have hquad : x ⬝ᵥ ((2 : ℝ) • A) *ᵥ x =
      Finset.univ.sum fun i ↦ ((B *ᵥ x) i) ^ 2 := by
    rw [← hBsq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose Bᵀ x]
    simp only [dotProduct]
    apply Finset.sum_congr rfl
    intro i hi
    rw [pow_two]
    simp
  have hscale : x ⬝ᵥ ((2 : ℝ) • A) *ᵥ x = 2 * (x ⬝ᵥ A *ᵥ x) := by
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  dsimp [B] at hquad hBsq hBsymm
  rw [hscale] at hquad
  nlinarith [hquad]

private noncomputable def gaussianKernel {n : ℕ} (x : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-((Finset.univ.sum fun i ↦ x i ^ 2) / 2)))

private noncomputable def gaussianKernelFactor (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) ^ n

private theorem gaussianKernelFactor_lt_top (n : ℕ) : gaussianKernelFactor n < ∞ := by
  induction n with
  | zero => simp [gaussianKernelFactor]
  | succ n ih =>
      simp only [gaussianKernelFactor, pow_succ]
      exact ENNReal.mul_lt_top ih
        (ENNReal.ofReal_lt_top : ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹) < ∞)

private theorem gaussianPDF_prod_eq_kernel {n : ℕ} (x : Fin n → ℝ) :
    Finset.univ.prod (fun i ↦ gaussianPDF 0 1 (x i)) =
      gaussianKernelFactor n * gaussianKernel x := by
  let c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
  have hc : 0 ≤ c := by positivity
  have hpdf (t : ℝ) : gaussianPDFReal 0 1 t = c * Real.exp (-(t ^ 2) / 2) := by
    simp [gaussianPDFReal_def, c, NNReal.coe_one]
  have hreal : Finset.univ.prod (fun i ↦ gaussianPDFReal 0 1 (x i)) =
      c ^ n *
        Real.exp (-((Finset.univ.sum fun i ↦ x i ^ 2) / 2)) := by
    rw [Finset.prod_congr rfl (fun i _ ↦ hpdf (x i))]
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
    simp only [Finset.card_fin]
    congr 1
    rw [Finset.sum_div, ← Finset.sum_neg_distrib]
    ring_nf
  have hprod : Finset.univ.prod (fun i ↦ gaussianPDF 0 1 (x i)) =
      ENNReal.ofReal (Finset.univ.prod fun i ↦ gaussianPDFReal 0 1 (x i)) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i hi ↦ gaussianPDFReal_nonneg 0 1 (x i))]
    rfl
  rw [hprod, hreal]
  change ENNReal.ofReal (c ^ n * Real.exp (-((Finset.univ.sum fun i ↦ x i ^ 2) / 2))) =
    ENNReal.ofReal c ^ n *
      ENNReal.ofReal (Real.exp (-((Finset.univ.sum fun i ↦ x i ^ 2) / 2)))
  rw [ENNReal.ofReal_mul (pow_nonneg hc _), ENNReal.ofReal_pow hc]

private theorem gaussian_pi_lintegral_eq_factor_mul {n : ℕ}
    (g : (Fin n → ℝ) → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, g x ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      gaussianKernelFactor n * ∫⁻ x, gaussianKernel x * g x
        ∂(volume : Measure (Fin n → ℝ)) := by
  have hk : Measurable (gaussianKernel (n := n)) := by
    change Measurable (fun x : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (-((Finset.univ.sum fun i ↦ x i ^ 2) / 2))))
    fun_prop
  have hkg : Measurable (fun x : Fin n → ℝ ↦ gaussianKernel x * g x) := hk.mul hg
  rw [gaussian_pi_eq_density n,
    lintegral_withDensity_eq_lintegral_mul (volume : Measure (Fin n → ℝ))
      (by fun_prop) hg]
  calc
    _ = ∫⁻ x, gaussianKernelFactor n * (gaussianKernel x * g x)
        ∂(volume : Measure (Fin n → ℝ)) := by
          apply lintegral_congr
          intro x
          change (Finset.univ.prod fun i ↦ gaussianPDF 0 1 (x i)) * g x = _
          rw [gaussianPDF_prod_eq_kernel]
          simp only [mul_assoc]
    _ = _ := lintegral_const_mul _ hkg

private theorem gaussian_pi_isometry {ι : Type*} [Fintype ι]
    (R : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    MeasurePreserving (fun x : ι → ℝ ↦ WithLp.ofLp (R (WithLp.toLp 2 x)))
      (Measure.pi fun _ ↦ gaussianReal 0 1) (Measure.pi fun _ ↦ gaussianReal 0 1) := by
  let μ : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hm : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) := by fun_prop
  have ho : Measurable (WithLp.ofLp : EuclideanSpace ℝ ι → (ι → ℝ)) := by fun_prop
  refine ⟨by fun_prop, ?_⟩
  change μ.map ((WithLp.ofLp ∘ R) ∘ WithLp.toLp 2) = μ
  rw [← Measure.map_map (ho.comp R.continuous.measurable) hm,
    map_pi_eq_stdGaussian, ← Measure.map_map ho R.continuous.measurable,
    stdGaussian_map, ← map_pi_eq_stdGaussian (ι := ι), Measure.map_map ho hm]
  exact Measure.map_id

private theorem gaussian_linear_form_lintegral_succ (n : ℕ)
    (a : Fin (n + 1) → ℝ) (Ψ : ℝ → ℝ≥0∞) (hΨm : Measurable Ψ) :
    (∫⁻ x, Ψ |∑ i, a i * x i|
      ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1)) =
      ∫⁻ s, Ψ (Real.sqrt (∑ i, a i ^ 2) * |s|) ∂gaussianReal 0 1 := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) ↦ ℝ)
  let A := e.symm a
  let w := ‖A‖ • EuclideanSpace.basisFun (Fin (n + 1)) ℝ 0
  have hn : ‖A‖ = ‖w‖ := by
    simp only [w, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).norm_eq_one, mul_one]
  let K := (ℝ ∙ (A - w))ᗮ
  let R := K.reflection
  have hRA : R A = w := Submodule.reflection_sub hn
  let T := (e.symm.trans R.toContinuousLinearEquiv).trans e
  have hT : MeasurePreserving T
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) := gaussian_pi_isometry R
  have hobs (x : Fin (n + 1) → ℝ) : ∑ i, a i * T x i = ‖A‖ * x 0 := by
    calc
      _ = inner ℝ A (R (e.symm x)) := by
        simp only [PiLp.inner_apply, Real.inner_apply]
        rfl
      _ = inner ℝ (R A) (R (R (e.symm x))) := (R.inner_map_map _ _).symm
      _ = ‖A‖ * x 0 := by
        rw [show R (R (e.symm x)) = e.symm x from K.reflection_reflection _, hRA]
        simp only [w, real_inner_smul_left, EuclideanSpace.basisFun_inner]
        rfl
  have hnorm : ‖A‖ = Real.sqrt (∑ i, a i ^ 2) := by
    change ‖A‖ = Real.sqrt (∑ i, A.ofLp i ^ 2)
    rw [← EuclideanSpace.real_norm_sq_eq A, Real.sqrt_sq (norm_nonneg _)]
  have hΨscalar : Measurable (fun s : ℝ ↦ Ψ (‖A‖ * |s|)) :=
    hΨm.comp (by fun_prop)
  have hform : Measurable (fun x : Fin (n + 1) → ℝ ↦ ∑ i, a i * x i) := by
    fun_prop
  have habs : Measurable (fun x : Fin (n + 1) → ℝ ↦ |∑ i, a i * x i|) :=
    continuous_abs.measurable.comp hform
  have hΨform : Measurable (fun x : Fin (n + 1) → ℝ ↦ Ψ |∑ i, a i * x i|) :=
    hΨm.comp habs
  have heval : MeasurePreserving (fun x : Fin (n + 1) → ℝ ↦ x 0)
      (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) (gaussianReal 0 1) := by
    refine ⟨measurable_pi_apply 0, ?_⟩
    rw [Measure.pi_map_eval]
    simp
  calc
    _ = ∫⁻ x, Ψ |∑ i, a i * T x i|
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) := by
      symm
      exact hT.lintegral_comp hΨform
    _ = ∫⁻ x, Ψ (‖A‖ * |x 0|)
          ∂(Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) := by
      apply lintegral_congr
      intro x
      rw [hobs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ = ∫⁻ s, Ψ (‖A‖ * |s|) ∂gaussianReal 0 1 := by
      exact heval.lintegral_comp hΨscalar
    _ = _ := by rw [hnorm]

private theorem gaussian_linear_form_lintegral {n : ℕ}
    (a : Fin n → ℝ) (Ψ : ℝ → ℝ≥0∞) (hΨm : Measurable Ψ) :
    (∫⁻ x, Ψ |∑ i, a i * x i| ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      ∫⁻ s, Ψ (Real.sqrt (∑ i, a i ^ 2) * |s|) ∂gaussianReal 0 1 := by
  cases n with
  | zero => simp [Real.sqrt_zero]
  | succ n => exact gaussian_linear_form_lintegral_succ n a Ψ hΨm

private theorem linearMap_pi_sum {n : ℕ} (L : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (x : Fin n → ℝ) :
    L x = Finset.univ.sum fun i ↦ L (Pi.single i 1) * x i := by
  have hx : x = Finset.univ.sum fun i ↦ x i • Pi.single i 1 := by
    ext j
    simp [Pi.single_apply]
  calc
    L x = L (Finset.univ.sum fun i ↦ x i • Pi.single i 1) := by rw [← hx]
    _ = Finset.univ.sum fun i ↦ x i * L (Pi.single i 1) := by simp
    _ = Finset.univ.sum fun i ↦ L (Pi.single i 1) * x i := by
      apply Finset.sum_congr rfl
      intro i hi
      ring

private theorem lintegral_whitening {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.PosDef) (V : (Fin n → ℝ) → ℝ) (hVm : Measurable V)
    (H : (Fin n → ℝ) → ℝ≥0∞) (hHm : Measurable H) :
    (∫⁻ x, H x * ENNReal.ofReal
      (Real.exp (-(x ⬝ᵥ A *ᵥ x) - V x)) ∂(volume : Measure (Fin n → ℝ))) =
      ENNReal.ofReal
          |(LinearMap.det (whiteningEquiv A hA : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹| *
        ∫⁻ y, H ((whiteningEquiv A hA).symm y) * gaussianKernel y *
          ENNReal.ofReal (Real.exp (-V ((whiteningEquiv A hA).symm y)))
          ∂(volume : Measure (Fin n → ℝ)) := by
  let T := whiteningEquiv A hA
  have hTs : Measurable T.symm :=
    T.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hk : Measurable (gaussianKernel (n := n)) := by
    change Measurable (fun y : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (-((Finset.univ.sum fun i ↦ y i ^ 2) / 2))))
    fun_prop
  have htilt : Measurable (fun y : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (-V (T.symm y)))) := by
    fun_prop
  let g : (Fin n → ℝ) → ℝ≥0∞ := fun y ↦ H (T.symm y) * gaussianKernel y *
    ENNReal.ofReal (Real.exp (-V (T.symm y)))
  have hg : Measurable g := (hHm.comp hTs).mul hk |>.mul htilt
  have hcomp := lintegral_comp_linearEquiv T g hg
  have hquad (x : Fin n → ℝ) :
      x ⬝ᵥ A *ᵥ x =
        (Finset.univ.sum fun i ↦ ((whiteningMatrix A *ᵥ x) i) ^ 2) / 2 :=
    whitening_quadratic A hA x
  have hkernel (x : Fin n → ℝ) : gaussianKernel (T x) =
      ENNReal.ofReal (Real.exp (-(x ⬝ᵥ A *ᵥ x))) := by
    unfold gaussianKernel
    change ENNReal.ofReal (Real.exp (-((Finset.univ.sum fun i ↦ (T x i) ^ 2) / 2))) = _
    have hTx : T x = whiteningMatrix A *ᵥ x := by rfl
    rw [hTx, ← hquad x]
  calc
    _ = ∫⁻ x, g (T x) ∂(volume : Measure (Fin n → ℝ)) := by
      apply lintegral_congr
      intro x
      change H x * ENNReal.ofReal
          (Real.exp (-(x ⬝ᵥ A *ᵥ x) - V x)) =
        H (T.symm (T x)) * gaussianKernel (T x) *
          ENNReal.ofReal (Real.exp (-V (T.symm (T x))))
      simp only [T.symm_apply_apply]
      have hexp : -(x ⬝ᵥ A *ᵥ x) - V x =
          -(x ⬝ᵥ A *ᵥ x) + (-V x) := by ring
      rw [hexp, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), hkernel]
      ac_rfl
    _ = ENNReal.ofReal
          |(LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹| *
        ∫⁻ y, g y ∂(volume : Measure (Fin n → ℝ)) := hcomp

/-- Brascamp--Lieb comparison for an even convex tilt of a positive definite quadratic form. -/
theorem brascamp_lieb_lintegral {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (V : (Fin n → ℝ) → ℝ) (hV : ConvexOn ℝ Set.univ V) (hVe : ∀ x, V (-x) = V x)
    (f : (Fin n → ℝ) →ₗ[ℝ] ℝ) (Ψ : ℝ → ℝ≥0∞) (hΨm : Measurable Ψ)
    (hΨ : MonotoneOn Ψ (Set.Ici 0)) :
    (∫⁻ x, Ψ |f x| * ENNReal.ofReal (Real.exp (-(x ⬝ᵥ A *ᵥ x) - V x))) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(x ⬝ᵥ A *ᵥ x))) ≤
      (∫⁻ x, Ψ |f x| * ENNReal.ofReal (Real.exp (-(x ⬝ᵥ A *ᵥ x)))) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-(x ⬝ᵥ A *ᵥ x) - V x)) := by
  classical
  let T := whiteningEquiv A hA
  let U : (Fin n → ℝ) → ℝ := fun y ↦ V (T.symm y)
  let fT : (Fin n → ℝ) →ₗ[ℝ] ℝ := f.comp T.symm.toLinearMap
  let a : Fin n → ℝ := fun i ↦ fT (Pi.single i 1)
  let obs : (Fin n → ℝ) → ℝ≥0∞ := fun y ↦ Ψ |f (T.symm y)|
  let tilt : (Fin n → ℝ) → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (Real.exp (-U y))
  let jac : ℝ≥0∞ := ENNReal.ofReal
    |(LinearMap.det (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)))⁻¹|
  let rawTiltObs : ℝ≥0∞ := ∫⁻ y, obs y * gaussianKernel y * tilt y
    ∂(volume : Measure (Fin n → ℝ))
  let rawTilt : ℝ≥0∞ := ∫⁻ y, gaussianKernel y * tilt y
    ∂(volume : Measure (Fin n → ℝ))
  let rawBase : ℝ≥0∞ := ∫⁻ y, gaussianKernel y
    ∂(volume : Measure (Fin n → ℝ))
  let rawBaseObs : ℝ≥0∞ := ∫⁻ y, obs y * gaussianKernel y
    ∂(volume : Measure (Fin n → ℝ))
  let gaussTiltObs : ℝ≥0∞ := ∫⁻ y, obs y * tilt y
    ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  let gaussTilt : ℝ≥0∞ := ∫⁻ y, tilt y
    ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  let gaussBaseObs : ℝ≥0∞ := ∫⁻ y, obs y
    ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  let gaussBase : ℝ≥0∞ := ∫⁻ y, (1 : ℝ≥0∞)
    ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
  have hVc : Continuous V := continuousOn_univ.mp (hV.continuousOn isOpen_univ)
  have hVm : Measurable V := hVc.measurable
  have hU : ConvexOn ℝ Set.univ U := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ r s hr hs hrs
    change V (T.symm (r • x + s • y)) ≤ r • V (T.symm x) + s • V (T.symm y)
    rw [map_add, map_smul, map_smul]
    exact hV.2 (Set.mem_univ _) (Set.mem_univ _) hr hs hrs
  have hUe (y : Fin n → ℝ) : U (-y) = U y := by
    change V (T.symm (-y)) = V (T.symm y)
    rw [map_neg, hVe]
  have hlin (y : Fin n → ℝ) : f (T.symm y) = Finset.univ.sum fun i ↦ a i * y i := by
    change fT y = _
    exact linearMap_pi_sum fT y
  have hTs : Measurable T.symm :=
    T.symm.toLinearMap.continuous_of_finiteDimensional.measurable
  have hfcoord : Measurable (fun x : Fin n → ℝ ↦
      Finset.univ.sum fun i ↦ f (Pi.single i 1) * x i) := by
    fun_prop
  have hfmeas : Measurable f := by
    convert hfcoord using 1
    ext x
    exact linearMap_pi_sum f x
  have hObs : Measurable obs := by
    change Measurable (fun y ↦ Ψ |f (T.symm y)|)
    exact hΨm.comp (continuous_abs.measurable.comp (hfmeas.comp hTs))
  have hTilt : Measurable tilt := by
    change Measurable (fun y ↦ ENNReal.ofReal (Real.exp (-V (T.symm y))))
    fun_prop
  have hcmp := lintegral_comparison_even_convex U hU hUe a Ψ hΨm hΨ
  have hgauss : gaussTiltObs ≤ gaussTilt * gaussBaseObs := by
    calc
      gaussTiltObs = ∫⁻ y, Ψ |Finset.univ.sum fun i ↦ a i * y i| *
          ENNReal.ofReal (Real.exp (-U y))
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
            apply lintegral_congr
            intro y
            change Ψ |f (T.symm y)| * ENNReal.ofReal (Real.exp (-U y)) = _
            rw [hlin y]
      _ ≤ gaussTilt *
          ∫⁻ s, Ψ (Real.sqrt (Finset.univ.sum fun i ↦ a i ^ 2) * |s|)
            ∂gaussianReal 0 1 := by
              exact hcmp
      _ = gaussTilt * gaussBaseObs := by
            have hobsNorm : gaussBaseObs =
                ∫⁻ s, Ψ (Real.sqrt (Finset.univ.sum fun i ↦ a i ^ 2) * |s|)
                  ∂gaussianReal 0 1 := by
              calc
                gaussBaseObs = ∫⁻ y, Ψ |Finset.univ.sum fun i ↦ a i * y i|
                    ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
                      apply lintegral_congr
                      intro y
                      change Ψ |f (T.symm y)| = _
                      rw [hlin y]
                _ = _ := gaussian_linear_form_lintegral a Ψ hΨm
            rw [hobsNorm]
  have hfactorTiltObs : gaussTiltObs =
      gaussianKernelFactor n * rawTiltObs := by
    calc
      gaussTiltObs = gaussianKernelFactor n *
          ∫⁻ y, gaussianKernel y * (obs y * tilt y)
            ∂(volume : Measure (Fin n → ℝ)) := by
              simpa [gaussTiltObs] using
                (gaussian_pi_lintegral_eq_factor_mul
                  (g := fun y ↦ obs y * tilt y) (hObs.mul hTilt))
      _ = gaussianKernelFactor n * rawTiltObs := by
            congr 1
            apply lintegral_congr
            intro y
            ac_rfl
  have hfactorTilt : gaussTilt = gaussianKernelFactor n * rawTilt := by
    simpa [gaussTilt, rawTilt] using
      (gaussian_pi_lintegral_eq_factor_mul (g := tilt) hTilt)
  have hfactorBaseObs : gaussBaseObs =
      gaussianKernelFactor n * rawBaseObs := by
    calc
      gaussBaseObs = gaussianKernelFactor n *
          ∫⁻ y, gaussianKernel y * obs y ∂(volume : Measure (Fin n → ℝ)) := by
            simpa [gaussBaseObs] using
              (gaussian_pi_lintegral_eq_factor_mul (g := obs) hObs)
      _ = gaussianKernelFactor n * rawBaseObs := by
            congr 1
            apply lintegral_congr
            intro y
            ac_rfl
  have hfactorBase : gaussBase = gaussianKernelFactor n * rawBase := by
    simpa [gaussBase, rawBase, mul_one] using
      (gaussian_pi_lintegral_eq_factor_mul (g := fun _ ↦ (1 : ℝ≥0∞)) measurable_const)
  have hgaussBase : gaussBase = 1 := by simp [gaussBase]
  have hfactorBase' : (1 : ℝ≥0∞) = gaussianKernelFactor n * rawBase := by
    rw [← hgaussBase, hfactorBase]
  have hcpos : 0 < gaussianKernelFactor n := by
    unfold gaussianKernelFactor
    positivity
  have hfactorFinite : gaussianKernelFactor n < ∞ := gaussianKernelFactor_lt_top n
  have hcfintop : gaussianKernelFactor n ^ 2 ≠ ∞ := by
    exact (ne_of_lt (by simpa [pow_two] using
      ENNReal.mul_lt_top hfactorFinite hfactorFinite))
  have hraw : rawTiltObs * rawBase ≤ rawTilt * rawBaseObs := by
    have hscaled : gaussianKernelFactor n ^ 2 * (rawTiltObs * rawBase) ≤
        gaussianKernelFactor n ^ 2 * (rawTilt * rawBaseObs) := by
      calc
        _ = gaussTiltObs * gaussBase := by
          rw [pow_two]
          calc
            _ = (gaussianKernelFactor n * rawTiltObs) *
                (gaussianKernelFactor n * rawBase) := by ac_rfl
            _ = gaussTiltObs * gaussBase := by
              rw [← hfactorTiltObs, ← hfactorBase]
        _ ≤ gaussTilt * gaussBaseObs := by simpa [hgaussBase] using hgauss
        _ = _ := by rw [hfactorTilt, hfactorBaseObs, pow_two]; ac_rfl
    have hscaled' : (rawTiltObs * rawBase) * gaussianKernelFactor n ^ 2 ≤
        (rawTilt * rawBaseObs) * gaussianKernelFactor n ^ 2 := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using hscaled
    exact (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 hcpos.ne') hcfintop).mp hscaled'
  have hH : Measurable (fun x : Fin n → ℝ ↦ Ψ |f x|) := by
    exact hΨm.comp (continuous_abs.measurable.comp hfmeas)
  have hzero : Measurable (fun _ : Fin n → ℝ ↦ (0 : ℝ)) := measurable_const
  have htransTiltObs := lintegral_whitening A hA V hVm (fun x ↦ Ψ |f x|) hH
  have htransTilt := lintegral_whitening A hA V hVm (fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  have htransBaseObs := lintegral_whitening A hA (fun _ ↦ (0 : ℝ)) hzero
    (fun x ↦ Ψ |f x|) hH
  have htransBase := lintegral_whitening A hA (fun _ ↦ (0 : ℝ)) hzero
    (fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  have hJtiltObs :
      (∫⁻ x, Ψ |f x| * ENNReal.ofReal
        (Real.exp (-(x ⬝ᵥ A *ᵥ x) - V x)) ∂(volume : Measure (Fin n → ℝ))) =
      jac * rawTiltObs := by
    simpa only [jac, rawTiltObs, obs, tilt, U, T] using
      htransTiltObs
  have hJtilt :
      (∫⁻ x, ENNReal.ofReal
        (Real.exp (-(x ⬝ᵥ A *ᵥ x) - V x)) ∂(volume : Measure (Fin n → ℝ))) =
      jac * rawTilt := by
    simpa only [jac, rawTilt, tilt, U, T, one_mul] using
      htransTilt
  have hJbaseObs :
      (∫⁻ x, Ψ |f x| * ENNReal.ofReal
        (Real.exp (-(x ⬝ᵥ A *ᵥ x)) ) ∂(volume : Measure (Fin n → ℝ))) =
      jac * rawBaseObs := by
    simpa only [jac, rawBaseObs, obs, T, sub_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one] using
      htransBaseObs
  have hJbase :
      (∫⁻ x, ENNReal.ofReal
        (Real.exp (-(x ⬝ᵥ A *ᵥ x))) ∂(volume : Measure (Fin n → ℝ))) =
      jac * rawBase := by
    simpa only [jac, rawBase, T, one_mul, sub_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one] using htransBase
  calc
    _ = jac ^ 2 * (rawTiltObs * rawBase) := by
      rw [hJtiltObs, hJbase]
      rw [pow_two]
      ac_rfl
    _ ≤ jac ^ 2 * (rawTilt * rawBaseObs) := by
      calc
        _ = (rawTiltObs * rawBase) * jac ^ 2 := by rw [pow_two]; ac_rfl
        _ ≤ (rawTilt * rawBaseObs) * jac ^ 2 := mul_le_mul_left hraw _
        _ = _ := by rw [pow_two]; ac_rfl
    _ = _ := by
      rw [hJbaseObs, hJtilt]
      rw [pow_two]
      ac_rfl

end InfiniteVolume
