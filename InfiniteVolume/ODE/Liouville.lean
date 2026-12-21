module

public import InfiniteVolume.ODE.FlowDerivative
public import Mathlib.Topology.Algebra.Module.Determinant
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Normed.Module.Alternating.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Liouville's formula for the derivative of a finite-dimensional flow

The determinant derivative follows by differentiating the determinant as an alternating multilinear
map of the rows in a basis.
-/

@[expose] public section

open Filter Topology
open scoped ContDiff

namespace InfiniteVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private noncomputable def matDetCLM {ι} [Fintype ι] [DecidableEq ι] :
    ((ι → ℝ) [⋀^ι]→L[ℝ] ℝ) := by
  let f : (ι → ℝ) [⋀^ι]→ₗ[ℝ] ℝ := Matrix.detRowAlternating
  have hf : Continuous (fun v : ι → (ι → ℝ) ↦ f v) := by
    change Continuous (fun v : ι → (ι → ℝ) ↦ Matrix.det v)
    fun_prop [Matrix.det_apply]
  have hex := f.exists_bound_of_continuous hf
  let C := Classical.choose hex
  have hC := Classical.choose_spec hex
  exact f.mkContinuous C hC.2

private theorem matrix_det_linearDeriv_eq (n : Type*) [Fintype n] [DecidableEq n]
    (A D : Matrix n n ℝ) :
    (((matDetCLM (ι := n)).toContinuousMultilinearMap.linearDeriv
      (fun i => D i)) (fun i => (A * D) i)) = A.trace * D.det := by
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  change (∑ i, Matrix.det (D.updateRow i ((A * D) i))) = _
  have hrow (i : n) : (A * D) i = ∑ k, A i k • D k := by
    funext j
    simp [Matrix.mul_apply, smul_eq_mul]
  calc
    _ = ∑ i, Matrix.det (D.updateRow i (∑ k, A i k • D k)) := by
      congr 1
      ext i
      rw [hrow]
    _ = ∑ i, (A i i) * D.det := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Matrix.det_updateRow_sum]
      simp [smul_eq_mul]
    _ = A.trace * D.det := by
      simp only [Matrix.trace, Matrix.diag_apply]
      rw [Finset.sum_mul]

private theorem hasDerivAt_matrixDet {n : Type*} [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix n n ℝ} {F' : Matrix n n ℝ} {s : ℝ}
    (hF : HasDerivAt F F' s) :
    HasDerivAt (fun r ↦ (F r).det)
      (((matDetCLM (ι := n)).toContinuousMultilinearMap.linearDeriv
        (fun i => F s i)) (fun i => F' i)) s := by
  have hFrows : HasDerivAt (fun r => fun i => F r i) (fun i => F' i) s := hF
  have hAlt := (matDetCLM (ι := n)).hasFDerivAt (fun i => F s i)
  have h := hAlt.comp s hFrows.hasFDerivAt
  have h' : HasDerivAt ((matDetCLM (ι := n)) ∘ (fun r => fun i => F r i))
      (((matDetCLM (ι := n)).linearDeriv (fun i => F s i)) (fun i => F' i)) s := by
    simpa only [ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using h.hasDerivAt
  have heq : (fun r => (F r).det) = fun r =>
      (matDetCLM (ι := n)) (fun i => F r i) := by
    funext r
    simp only [Matrix.det, matDetCLM, AlternatingMap.coe_mkContinuous]
  rw [heq]
  convert h' using 1
  ext r
  rfl

private noncomputable def matrixEntryCLM {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (i j : n) : (E →L[ℝ] E) →L[ℝ] ℝ :=
  ((b.coord i).toContinuousLinearMap).comp
    (ContinuousLinearMap.apply ℝ E (b j))

private theorem hasDerivAt_toMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℝ E) (D : ℝ → E →L[ℝ] E) (D' : E →L[ℝ] E) (s : ℝ)
    (hD : HasDerivAt D D' s) :
    HasDerivAt (fun r => LinearMap.toMatrix b b (D r))
      (LinearMap.toMatrix b b D') s := by
  apply (hasDerivAt_pi).2
  intro i
  apply (hasDerivAt_pi).2
  intro j
  have hentry := ((matrixEntryCLM b i j).hasFDerivAt (x := D s)).comp s hD.hasFDerivAt
  have hentry' := hentry.hasDerivAt
  convert hentry' using 1
  · funext r
    simp [matrixEntryCLM, LinearMap.toMatrix_apply]
  · simp [matrixEntryCLM, LinearMap.toMatrix_apply]

private theorem hasDerivAt_det_of_linear_ode_aux (A D : ℝ → E →L[ℝ] E)
    (hD : ∀ s, HasDerivAt D ((A s).comp (D s)) s) (s : ℝ) :
    HasDerivAt (fun r ↦ (D r).det)
      (LinearMap.trace ℝ E (A s).toLinearMap * (D s).det) s := by
  have hcomplete : CompleteSpace E := FiniteDimensional.complete ℝ E
  let b := Module.finBasis ℝ E
  let AM := LinearMap.toMatrix b b (A s).toLinearMap
  let DM := LinearMap.toMatrix b b (D s).toLinearMap
  have hmat := hasDerivAt_toMatrix b D ((A s).comp (D s)) s (hD s)
  have hmul : LinearMap.toMatrix b b ((A s).comp (D s)).toLinearMap = AM * DM := by
    change LinearMap.toMatrix b b
      ((A s).toLinearMap.comp (D s).toLinearMap) = AM * DM
    rw [LinearMap.toMatrix_comp b b b]
  have hdet := hasDerivAt_matrixDet hmat
  have hcalc : ((matDetCLM).linearDeriv (LinearMap.toMatrix b b (D s).toLinearMap))
      (LinearMap.toMatrix b b ((A s).comp (D s)).toLinearMap) =
      LinearMap.trace ℝ E (A s).toLinearMap * (D s).det := by
    rw [hmul, matrix_det_linearDeriv_eq]
    rw [← LinearMap.trace_eq_matrix_trace ℝ b (A s).toLinearMap]
    rw [LinearMap.det_toMatrix b (D s).toLinearMap]
  have hdet' : HasDerivAt (fun r => (LinearMap.toMatrix b b (D r).toLinearMap).det)
      (LinearMap.trace ℝ E (A s).toLinearMap * (D s).det) s := by
    rw [hcalc] at hdet
    exact hdet
  convert hdet' using 1
  ext r
  simp [ContinuousLinearMap.det, LinearMap.det_toMatrix]

/-- SF4(v), Liouville's formula: `(det D)' = tr A · det D` for `Ḋ = A D`. -/
theorem hasDerivAt_det_of_linear_ode (A D : ℝ → E →L[ℝ] E)
    (hD : ∀ s, HasDerivAt D ((A s).comp (D s)) s) (s : ℝ) :
    HasDerivAt (fun r ↦ (D r).det) (LinearMap.trace ℝ E (A s) * (D s).det) s := by
  exact hasDerivAt_det_of_linear_ode_aux A D hD s

/-- `det DΨ_t ≡ 1` for a divergence-free field. -/
theorem det_fderiv_odeFlow (X : E → E) (hX : ContDiff ℝ 1 X) (M : E → ℝ)
    (hM : Differentiable ℝ M) (hMX : ∀ x, fderiv ℝ M x (X x) = 0)
    (hMc : ∀ R : ℝ, IsCompact {x | M x ≤ R})
    (hdiv : ∀ x, LinearMap.trace ℝ E (fderiv ℝ X x) = 0) (t : ℝ) (a : E) :
    (fderiv ℝ (odeFlow X t) a).det = 1 := by
  obtain ⟨D, hD0, hD, hF⟩ := odeFlow_hasFDerivAt X hX M hM hMX hMc a
  let A : ℝ → E →L[ℝ] E := fun s ↦ fderiv ℝ X (odeFlow X s a)
  have hdet s := hasDerivAt_det_of_linear_ode_aux A D hD s
  have hdiff : Differentiable ℝ (fun r ↦ (D r).det) := fun s ↦ (hdet s).differentiableAt
  have hzero : ∀ s, deriv (fun r ↦ (D r).det) s = 0 := by
    intro s
    rw [(hdet s).deriv]
    simp [A, hdiv (odeFlow X s a)]
  have hconst := is_const_of_deriv_eq_zero hdiff hzero t 0
  calc
    (fderiv ℝ (odeFlow X t) a).det = (D t).det := by rw [(hF t).fderiv]
    _ = (D 0).det := hconst
    _ = 1 := by simp [hD0, ContinuousLinearMap.det, LinearMap.det_id]

end InfiniteVolume

end
