module

public import InfiniteVolume.ODE.GlobalFlow
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Module.Determinant
public import InfiniteVolume.Periodic.Fourier
public import InfiniteVolume.Periodic.Sobolev
public import InfiniteVolume.NLS.Nonlinearity
public import InfiniteVolume.Frozen.Defs.GibbsPotential
import InfiniteVolume.ODE.FlowDerivative
import InfiniteVolume.ODE.Liouville
import InfiniteVolume.Periodic.NonlinearEstimates
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Galerkin dynamics for periodic NLS

The finite Fourier system has a continuously differentiable, divergence-free Hamiltonian field.
Mass has compact sublevels and is conserved, giving a global flow with conserved energy
(Lemma 6.1 of `docs/notes/periodic-flow-strichartz.md`; Deviation 22 in
`docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `E_N` in coordinates: `v = ∑_{k ∈ S_N} a_k e_{k/L}` ↔ `a : S_N → ℂ` (§6); `volume` on it is
Lebesgue measure `∏ dα_k dβ_k`. -/
abbrev GalSpace (L N : ℝ) : Type := ↥(modes L N) → ℂ

/-- Extension of `E_N`-coordinates by zero to all of `ℤ`. -/
noncomputable def galExt (L N : ℝ) (a : GalSpace L N) (k : ℤ) : ℂ :=
  if h : k ∈ modes L N then a ⟨k, h⟩ else 0

/-- `P_N` in coordinates: the restriction of a coefficient sequence to `S_N`. -/
def toGal (L N : ℝ) (c : ℤ → ℂ) : GalSpace L N := fun k ↦ c k

/-- The trigonometric polynomial `v_a = ∑_{k ∈ S_N} a_k e_{k/L}`. -/
noncomputable def ofGalB (L N : ℝ) (a : GalSpace L N) : ℝ →ᵇ ℂ :=
  synthB L (modes L N) (galExt L N a)

/-- `v_a` as an element of `H^σ`. -/
noncomputable def ofGal (L N : ℝ) (a : GalSpace L N) : Hsig := ofCoeff L (galExt L N a)

/-- Lemma 6.1(a): the truncated equation `i∂ₜv + ∂ₓ²v = P_N F(v)` in coordinates,
`ȧ_k = -i((k/L)² a_k + c_k(a))`, `c_k(a) = 𝓕_{k/L}(F(v_a))`. -/
noncomputable def galField (p L N : ℝ) (a : GalSpace L N) : GalSpace L N := fun k ↦
  -(Complex.I * (((((k.1 : ℝ) / L) ^ 2 : ℝ) : ℂ) * a k +
    coeff L k.1 fun x ↦ nlsNonlin p (ofGalB L N a x)))

/-- The mass `M(v) = ‖v‖₂² = ∑ |a_k|²`. -/
noncomputable def galMass (L N : ℝ) (a : GalSpace L N) : ℝ := ∑ k, ‖a k‖ ^ 2

/-- The truncated energy `H_N(v) = ½‖∂ₓv‖₂² + V(v)` (§6). -/
noncomputable def galHam (p L N : ℝ) (a : GalSpace L N) : ℝ :=
  1 / 2 * ∑ k, ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 + gibbsPotential p L (ofGalB L N a).toContinuousMap

/-- The truncated flow `Ψ^N_t` (Lemma 6.1(d)). -/
noncomputable def galFlow (p L N t : ℝ) : GalSpace L N → GalSpace L N :=
  odeFlow (galField p L N) t

private lemma galExt_add (L N : ℝ) (a b : GalSpace L N) :
    galExt L N (a + b) = galExt L N a + galExt L N b := by
  funext k
  by_cases hk : k ∈ modes L N
  · simp only [galExt, hk, ↓reduceDIte, Pi.add_apply]
  · simp only [galExt, hk, ↓reduceDIte, Pi.add_apply, add_zero]

private lemma galExt_real_smul (L N : ℝ) (r : ℝ) (a : GalSpace L N) :
    galExt L N (r • a) = r • galExt L N a := by
  funext k
  by_cases hk : k ∈ modes L N
  · simp only [galExt, hk, ↓reduceDIte, Pi.smul_apply, Complex.real_smul]
  · simp only [galExt, hk, ↓reduceDIte, Pi.smul_apply, smul_zero]

private noncomputable def galSynthesisLinearMap (L N : ℝ) :
    GalSpace L N →ₗ[ℝ] ℝ →ᵇ ℂ where
  toFun := ofGalB L N
  map_add' a b := by
    ext x
    simp only [ofGalB, synthB, galExt_add, add_apply, sum_apply, Pi.add_apply, add_smul,
      Finset.sum_add_distrib]
  map_smul' r a := by
    ext x
    simp only [ofGalB, synthB, galExt_real_smul, smul_apply, sum_apply, Pi.smul_apply,
      Finset.smul_sum, smul_assoc, RingHom.id_apply]

private noncomputable def galSynthesisCLM (L N : ℝ) :
    GalSpace L N →L[ℝ] ℝ →ᵇ ℂ :=
  ⟨galSynthesisLinearMap L N, (galSynthesisLinearMap L N).continuous_of_finiteDimensional⟩

private noncomputable def galEvalCLM (L N : ℝ) (x : ℝ) : GalSpace L N →L[ℝ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℝ x).comp (galSynthesisCLM L N)

private lemma ofGalB_apply_sum (L N : ℝ) (a : GalSpace L N) (x : ℝ) :
    ofGalB L N a x = ∑ k, a k * mode L k.1 x := by
  classical
  simp only [ofGalB, synthB, sum_apply, smul_apply, modeB,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_eq_mul]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro k _
  rw [galExt, dite_eq_left k.property]

private lemma galEvalCLM_eq_sum (L N x : ℝ) :
    galEvalCLM L N x = ∑ k : ↥(modes L N),
      mode L k.1 x • (ContinuousLinearMap.proj k : GalSpace L N →L[ℝ] ℂ) := by
  ext a
  change ofGalB L N a x = _
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [ofGalB_apply_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

private lemma continuous_galEvalCLM (L N : ℝ) : Continuous (galEvalCLM L N) := by
  change Continuous (fun x ↦ galEvalCLM L N x)
  simp_rw [galEvalCLM_eq_sum]
  exact continuous_finsetSum _ fun k _ ↦ (mode L k.1).continuous.smul continuous_const

private lemma continuous_galEval (L N : ℝ) :
    Continuous (fun q : GalSpace L N × ℝ ↦ ofGalB L N q.1 q.2) :=
  ((continuous_galEvalCLM L N).comp continuous_snd).clm_apply continuous_fst

private theorem integral_hasFDerivAt_of_continuous
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (f : E → ℝ → F) (d : E → ℝ → E →L[ℝ] F)
    (hf : Continuous f.uncurry) (hd : Continuous d.uncurry)
    (hderiv : ∀ a x, HasFDerivAt (fun b ↦ f b x) (d a x) a) (a : E) (u v : ℝ) :
    HasFDerivAt (fun b ↦ ∫ x in u..v, f b x) (∫ x in u..v, d a x) a := by
  have hK := (isCompact_closedBall a 1).prod (isCompact_uIcc (a := u) (b := v))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (s := Metric.ball a 1) (bound := fun _ ↦ C) (Metric.ball_mem_nhds a zero_lt_one)
  · exact Filter.Eventually.of_forall fun b ↦
      (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun x hx b hb ↦
      hC (b, x) ⟨Metric.ball_subset_closedBall hb, Set.uIoc_subset_uIcc hx⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun x _ b _ ↦ hderiv b x

private noncomputable def galCoeffIntegrandD (p L N : ℝ) (k : ℤ)
    (a : GalSpace L N) (x : ℝ) : GalSpace L N →L[ℝ] ℂ :=
  starRingEnd ℂ (mode L k x) •
    ((fderiv ℝ (nlsNonlin p) (ofGalB L N a x)).comp (galEvalCLM L N x))

private lemma continuous_galCoeffIntegrandD (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) (k : ℤ) :
    Continuous (galCoeffIntegrandD p L N k).uncurry := by
  exact ((Complex.continuous_conj.comp (mode L k).continuous).comp continuous_snd).smul
    (((contDiff_nlsNonlin p hp).continuous_fderiv one_ne_zero |>.comp
      (continuous_galEval L N)).clm_comp ((continuous_galEvalCLM L N).comp continuous_snd))

private noncomputable def galCoeffD (p L N : ℝ) (k : ℤ) (a : GalSpace L N) :
    GalSpace L N →L[ℝ] ℂ :=
  ∫ x in (0 : ℝ)..2 * Real.pi * L, galCoeffIntegrandD p L N k a x

private lemma continuous_galCoeffD (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) (k : ℤ) :
    Continuous (galCoeffD p L N k) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_galCoeffIntegrandD p hp L N k) _ _

private lemma hasFDerivAt_galCoeff (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) (k : ℤ)
    (a : GalSpace L N) :
    HasFDerivAt (fun b ↦ coeff L k (fun x ↦ nlsNonlin p (ofGalB L N b x)))
      (galCoeffD p L N k a) a := by
  apply integral_hasFDerivAt_of_continuous
  · exact ((continuous_nlsNonlin p (by linarith)).comp (continuous_galEval L N)).mul
      ((Complex.continuous_conj.comp (mode L k).continuous).comp continuous_snd)
  · exact continuous_galCoeffIntegrandD p hp L N k
  · intro b x
    exact (((contDiff_nlsNonlin p hp).differentiable one_ne_zero _).hasFDerivAt.comp b
      (galEvalCLM L N x).hasFDerivAt).mul_const _

private noncomputable def galFieldD (p L N : ℝ) (a : GalSpace L N) :
    GalSpace L N →L[ℝ] GalSpace L N :=
  ContinuousLinearMap.pi fun k ↦ -(Complex.I •
    (((((k.1 : ℝ) / L) ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.proj k + galCoeffD p L N k.1 a))

private lemma hasFDerivAt_galField (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) (a : GalSpace L N) :
    HasFDerivAt (galField p L N) (galFieldD p L N a) a := by
  apply hasFDerivAt_pi.mpr
  intro k
  exact ((((ContinuousLinearMap.proj k : GalSpace L N →L[ℝ] ℂ).hasFDerivAt.const_mul _).add
    (hasFDerivAt_galCoeff p hp L N k.1 a)).const_mul Complex.I).neg

private lemma continuous_galFieldD (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) :
    Continuous (galFieldD p L N) := by
  apply continuous_clm_apply.mpr
  intro b
  apply continuous_pi
  intro k
  exact (continuous_const.mul (continuous_const.add
    ((continuous_galCoeffD p hp L N k.1).clm_apply continuous_const))).neg

/-- Lemma 6.1(a): `X ∈ C¹`. -/
theorem contDiff_galField (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N : ℝ) :
    ContDiff ℝ 1 (galField p L N) := by
  have _hL := hL.ne'
  have hd := hasFDerivAt_galField p hp L N
  exact contDiff_one_iff_fderiv.mpr ⟨fun a ↦ (hd a).differentiableAt,
    (show fderiv ℝ (galField p L N) = galFieldD p L N from funext fun a ↦ (hd a).fderiv) ▸
      continuous_galFieldD p hp L N⟩

private lemma hasFDerivAt_potentialDensity (p : ℝ) (hp : 3 ≤ p) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ 1 / (p + 1) * ‖w‖ ^ (p + 1))
      (innerSL ℝ (nlsNonlin p z)) z := by
  convert (hasFDerivAt_norm_rpow z (by linarith : 1 < p + 1)).const_mul (1 / (p + 1))
    using 1
  ext w
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul,
    show p + 1 - 2 = p - 1 by ring]
  rw [nlsNonlin, ← Complex.real_smul, real_inner_smul_left]
  field_simp

private noncomputable def galPotentialIntegrandD (p L N : ℝ) (a : GalSpace L N) (x : ℝ) :
    GalSpace L N →L[ℝ] ℝ :=
  (innerSL ℝ (nlsNonlin p (ofGalB L N a x))).comp (galEvalCLM L N x)

private lemma continuous_galPotentialIntegrandD (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) :
    Continuous (galPotentialIntegrandD p L N).uncurry :=
  ((innerSL ℝ).continuous.comp ((continuous_nlsNonlin p (by linarith)).comp
    (continuous_galEval L N))).clm_comp ((continuous_galEvalCLM L N).comp continuous_snd)

private noncomputable def galPotentialD (p L N : ℝ) (a : GalSpace L N) :
    GalSpace L N →L[ℝ] ℝ :=
  ∫ x in (0 : ℝ)..2 * Real.pi * L, galPotentialIntegrandD p L N a x

private lemma hasFDerivAt_galPotential (p : ℝ) (hp : 3 ≤ p) (L N : ℝ)
    (a : GalSpace L N) :
    HasFDerivAt (fun b ↦ gibbsPotential p L (ofGalB L N b).toContinuousMap)
      (galPotentialD p L N a) a := by
  have hd := integral_hasFDerivAt_of_continuous
    (fun b x ↦ 1 / (p + 1) * ‖ofGalB L N b x‖ ^ (p + 1))
    (galPotentialIntegrandD p L N) ?_ (continuous_galPotentialIntegrandD p hp L N)
    (fun b x ↦ (hasFDerivAt_potentialDensity p hp _).comp b (galEvalCLM L N x).hasFDerivAt)
    a 0 (2 * Real.pi * L)
  · change HasFDerivAt (fun b ↦ 1 / (p + 1) *
      ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖ofGalB L N b x‖ ^ (p + 1)) _ a
    simpa only [galPotentialD, intervalIntegral.integral_const_mul] using hd
  · exact continuous_const.mul ((continuous_galEval L N).norm.rpow_const
      (fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)))

private lemma galCoeff_pairing (L N : ℝ) (b : GalSpace L N) (f : ℝ → ℂ)
    (hf : Continuous f) :
    (∑ k, starRingEnd ℂ (b k) * coeff L k.1 f) =
      ∫ x in (0 : ℝ)..2 * Real.pi * L, f x * starRingEnd ℂ (ofGalB L N b x) := by
  classical
  calc
    _ = ∑ k : ↥(modes L N), ∫ x in (0 : ℝ)..2 * Real.pi * L,
        starRingEnd ℂ (b k) * (f x * starRingEnd ℂ (mode L k.1 x)) := by
      simp only [coeff, intervalIntegral.integral_const_mul]
    _ = ∫ x in (0 : ℝ)..2 * Real.pi * L, ∑ k : ↥(modes L N),
        starRingEnd ℂ (b k) * (f x * starRingEnd ℂ (mode L k.1 x)) := by
      symm
      apply intervalIntegral.integral_finsetSum
      intro k _
      exact (continuous_const.mul (hf.mul
        (Complex.continuous_conj.comp (mode L k.1).continuous))).intervalIntegrable _ _
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      rw [ofGalB_apply_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul]
      ring

private lemma galPotentialD_apply (p : ℝ) (hp : 3 ≤ p) (L N : ℝ)
    (a b : GalSpace L N) :
    galPotentialD p L N a b =
      (∑ k, starRingEnd ℂ (coeff L k.1 (fun x ↦ nlsNonlin p (ofGalB L N a x))) * b k).re := by
  have hf : Continuous (fun x ↦ nlsNonlin p (ofGalB L N a x)) :=
    (continuous_nlsNonlin p (by linarith)).comp (ofGalB L N a).continuous
  have hi : IntervalIntegrable
      (fun x ↦ nlsNonlin p (ofGalB L N a x) * starRingEnd ℂ (ofGalB L N b x))
      volume 0 (2 * Real.pi * L) :=
    (hf.mul (Complex.continuous_conj.comp (ofGalB L N b).continuous)).intervalIntegrable _ _
  have hD : IntervalIntegrable (galPotentialIntegrandD p L N a) volume 0
      (2 * Real.pi * L) :=
    ((continuous_galPotentialIntegrandD p hp L N).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [galPotentialD, ContinuousLinearMap.intervalIntegral_apply hD]
  calc
    _ = ∫ x in (0 : ℝ)..2 * Real.pi * L,
        (nlsNonlin p (ofGalB L N a x) * starRingEnd ℂ (ofGalB L N b x)).re := by
      apply intervalIntegral.integral_congr
      intro x _
      change inner ℝ (nlsNonlin p (ofGalB L N a x)) (ofGalB L N b x) = _
      rw [real_inner_comm, Complex.inner]
    _ = (∫ x in (0 : ℝ)..2 * Real.pi * L,
        nlsNonlin p (ofGalB L N a x) * starRingEnd ℂ (ofGalB L N b x)).re :=
      Complex.reCLM.intervalIntegral_comp_comm hi
    _ = (∑ k, starRingEnd ℂ (b k) * coeff L k.1
        (fun x ↦ nlsNonlin p (ofGalB L N a x))).re :=
      congrArg Complex.re (galCoeff_pairing L N b _ hf).symm
    _ = _ := by
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring

private noncomputable def galHamD (p L N : ℝ) (a : GalSpace L N) :
    GalSpace L N →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (∑ k, ((k.1 : ℝ) / L) ^ 2 •
    (2 • (innerSL ℝ (a k)).comp (ContinuousLinearMap.proj k))) + galPotentialD p L N a

private lemma hasFDerivAt_galHam (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) (a : GalSpace L N) :
    HasFDerivAt (galHam p L N) (galHamD p L N a) a := by
  apply HasFDerivAt.add
  · apply HasFDerivAt.const_mul
    apply HasFDerivAt.fun_sum
    intro k _
    exact ((ContinuousLinearMap.proj k : GalSpace L N →L[ℝ] ℂ).hasFDerivAt.norm_sq).const_mul _
  · exact hasFDerivAt_galPotential p hp L N a

private lemma I_mul_galField (p L N : ℝ) (a : GalSpace L N) (k : ↥(modes L N)) :
    Complex.I * galField p L N a k =
      (((((k.1 : ℝ) / L) ^ 2 : ℝ) : ℂ) * a k +
        coeff L k.1 (fun x ↦ nlsNonlin p (ofGalB L N a x))) := by
  unfold galField
  rw [mul_neg, ← mul_assoc, Complex.I_mul_I, neg_one_mul, neg_neg]

/-- Lemma 6.1(b): Hamiltonian form, `dH_N(a)[b] = Re ∑_k conj(i X_k(a)) b_k`
(equivalently `α̇_k = ∂H_N/∂β_k`, `β̇_k = -∂H_N/∂α_k`). `H_N` is only shown `C¹` (Deviation 22). -/
theorem fderiv_galHam (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N : ℝ) :
    Differentiable ℝ (galHam p L N) ∧ ∀ a b : GalSpace L N,
      fderiv ℝ (galHam p L N) a b =
        (∑ k, starRingEnd ℂ (Complex.I * galField p L N a k) * b k).re := by
  have _hL := hL.ne'
  refine ⟨fun a ↦ (hasFDerivAt_galHam p hp L N a).differentiableAt, fun a b ↦ ?_⟩
  rw [(hasFDerivAt_galHam p hp L N a).fderiv]
  simp only [galHamD, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, smul_eq_mul]
  rw [galPotentialD_apply p hp]
  simp_rw [I_mul_galField, Complex.inner]
  rw [Finset.mul_sum, Complex.re_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma galCoeffD_apply (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) (k : ℤ)
    (a b : GalSpace L N) :
    galCoeffD p L N k a b = ∫ x in (0 : ℝ)..2 * Real.pi * L,
      fderiv ℝ (nlsNonlin p) (ofGalB L N a x) (ofGalB L N b x) *
        starRingEnd ℂ (mode L k x) := by
  have hD : IntervalIntegrable (galCoeffIntegrandD p L N k a) volume 0
      (2 * Real.pi * L) :=
    ((continuous_galCoeffIntegrandD p hp L N k).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [galCoeffD, ContinuousLinearMap.intervalIntegral_apply hD]
  apply intervalIntegral.integral_congr
  intro x _
  change starRingEnd ℂ (mode L k x) *
    fderiv ℝ (nlsNonlin p) (ofGalB L N a x) (ofGalB L N b x) = _
  exact mul_comm _ _

private lemma ofGalB_single (L N : ℝ) (k : ↥(modes L N)) (z : ℂ) (x : ℝ) :
    ofGalB L N (Pi.single k z) x = z * mode L k.1 x := by
  classical
  rw [ofGalB_apply_sum]
  simp only [Finset.univ_eq_attach, Pi.single_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_attach, ↓reduceIte]

private lemma nlsDerivative_trace_pair (p : ℝ) (hp : 3 ≤ p) (z e : ℂ) :
    (fderiv ℝ (nlsNonlin p) z e * starRingEnd ℂ e).im =
      (fderiv ℝ (nlsNonlin p) z (Complex.I * e) * starRingEnd ℂ e).re := by
  have halg (A : ℝ) (B : ℂ) :
      (((A : ℂ) * e + B * starRingEnd ℂ e) * starRingEnd ℂ e).im =
        (((A : ℂ) * (Complex.I * e) + B * starRingEnd ℂ (Complex.I * e)) *
          starRingEnd ℂ e).re := by
    simp only [map_mul, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [(hasFDerivAt_nlsNonlin p hp z).fderiv]
  exact halg _ _

private lemma fderiv_galField_apply (p : ℝ) (hp : 3 ≤ p) (L N : ℝ)
    (a b : GalSpace L N) (k : ↥(modes L N)) :
    fderiv ℝ (galField p L N) a b k =
      -(Complex.I * (((((k.1 : ℝ) / L) ^ 2 : ℝ) : ℂ) * b k + galCoeffD p L N k.1 a b)) := by
  rw [(hasFDerivAt_galField p hp L N a).fderiv]
  rfl

private lemma integral_re_aux (f : ℝ → ℂ) (u v : ℝ)
    (hf : IntervalIntegrable f volume u v) :
    (∫ x in u..v, f x).re = ∫ x in u..v, (f x).re :=
  (Complex.reCLM.intervalIntegral_comp_comm hf).symm

private lemma integral_im_aux (f : ℝ → ℂ) (u v : ℝ)
    (hf : IntervalIntegrable f volume u v) :
    (∫ x in u..v, f x).im = ∫ x in u..v, (f x).im :=
  (Complex.imCLM.intervalIntegral_comp_comm hf).symm

private lemma galField_trace_pair (p : ℝ) (hp : 3 ≤ p) (L N : ℝ)
    (a : GalSpace L N) (k : ↥(modes L N)) :
    (fderiv ℝ (galField p L N) a (Pi.single k 1) k).re +
      (fderiv ℝ (galField p L N) a (Pi.single k Complex.I) k).im = 0 := by
  classical
  have hc (z : ℂ) : Continuous (fun x ↦
      fderiv ℝ (nlsNonlin p) (ofGalB L N a x) (z * mode L k.1 x) *
        starRingEnd ℂ (mode L k.1 x)) :=
    (((contDiff_nlsNonlin p hp).continuous_fderiv one_ne_zero |>.comp
      (ofGalB L N a).continuous).clm_apply
      (continuous_const.mul (mode L k.1).continuous)).mul
      (Complex.continuous_conj.comp (mode L k.1).continuous)
  have he : (galCoeffD p L N k.1 a (Pi.single k 1)).im =
      (galCoeffD p L N k.1 a (Pi.single k Complex.I)).re := by
    rw [galCoeffD_apply p hp, galCoeffD_apply p hp]
    simp_rw [ofGalB_single, one_mul]
    rw [integral_im_aux _ _ _
      (by simpa only [one_mul] using (hc 1).intervalIntegrable 0 (2 * Real.pi * L)),
      integral_re_aux _ _ _ ((hc Complex.I).intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro x _
    exact nlsDerivative_trace_pair p hp _ _
  rw [fderiv_galField_apply p hp, fderiv_galField_apply p hp]
  simp only [Pi.single_eq_same, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    one_mul, mul_one, add_zero, zero_add, sub_zero, zero_sub]
  rw [he]
  ring

/-- Lemma 6.1(b): `div X = 0`, computed from the Wirtinger derivative of `F` (Deviation 22). -/
theorem trace_fderiv_galField (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N : ℝ)
    (a : GalSpace L N) :
    LinearMap.trace ℝ (GalSpace L N) (fderiv ℝ (galField p L N) a) = 0 := by
  classical
  have _hL := hL.ne'
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basis fun _ : ↥(modes L N) ↦ Complex.basisOneI)]
  simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, Pi.basis_repr,
    Pi.basis_apply, Fintype.sum_sigma, Fin.sum_univ_two, Complex.coe_basisOneI_repr,
    Complex.coe_basisOneI, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  exact Finset.sum_eq_zero fun k _ ↦ galField_trace_pair p hp L N a k

private lemma hasFDerivAt_galMass (L N : ℝ) (a : GalSpace L N) :
    HasFDerivAt (galMass L N)
      (∑ k, 2 • (innerSL ℝ (a k)).comp (ContinuousLinearMap.proj k)) a := by
  apply HasFDerivAt.fun_sum
  intro k _
  exact (ContinuousLinearMap.proj k : GalSpace L N →L[ℝ] ℂ).hasFDerivAt.norm_sq

private lemma differentiable_galMass (L N : ℝ) : Differentiable ℝ (galMass L N) :=
  fun a ↦ (hasFDerivAt_galMass L N a).differentiableAt

private lemma fderiv_galMass_apply (L N : ℝ) (a b : GalSpace L N) :
    fderiv ℝ (galMass L N) a b = 2 * (∑ k, starRingEnd ℂ (a k) * b k).re := by
  rw [(hasFDerivAt_galMass L N a).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, innerSL_apply_apply, Complex.inner, nsmul_eq_mul,
    Complex.re_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (b k)]
  norm_num

private lemma galMass_field (p : ℝ) (hp : 3 ≤ p) (L N : ℝ) (a : GalSpace L N) :
    fderiv ℝ (galMass L N) a (galField p L N a) = 0 := by
  have hf : Continuous (fun x ↦ nlsNonlin p (ofGalB L N a x)) :=
    (continuous_nlsNonlin p (by linarith)).comp (ofGalB L N a).continuous
  have hi : IntervalIntegrable
      (fun x ↦ nlsNonlin p (ofGalB L N a x) * starRingEnd ℂ (ofGalB L N a x))
      volume 0 (2 * Real.pi * L) :=
    (hf.mul (Complex.continuous_conj.comp (ofGalB L N a).continuous)).intervalIntegrable _ _
  have hz : (∑ k, starRingEnd ℂ (a k) *
      coeff L k.1 (fun x ↦ nlsNonlin p (ofGalB L N a x))).im = 0 := by
    rw [galCoeff_pairing L N a _ hf, integral_im_aux _ _ _ hi]
    calc
      _ = ∫ _x in (0 : ℝ)..2 * Real.pi * L, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        rw [nlsNonlin, mul_assoc, Complex.mul_conj]
        simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, zero_mul, add_zero]
      _ = 0 := intervalIntegral.integral_zero
  rw [fderiv_galMass_apply, Complex.re_sum]
  have he : (∑ k, (starRingEnd ℂ (a k) * galField p L N a k).re) =
      (∑ k, starRingEnd ℂ (a k) *
        coeff L k.1 (fun x ↦ nlsNonlin p (ofGalB L N a x))).im := by
    rw [Complex.im_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [galField, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.add_re, Complex.add_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [he, hz, mul_zero]

private lemma isCompact_galMass_sublevel (L N R : ℝ) :
    IsCompact {a : GalSpace L N | galMass L N a ≤ R} := by
  apply (isCompact_closedBall (0 : GalSpace L N) (Real.sqrt (max R 0))).of_isClosed_subset
    (isClosed_le (differentiable_galMass L N).continuous continuous_const)
  intro a ha
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro k
  have hk : ‖a k‖ ^ 2 ≤ galMass L N a :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖a i‖) (Finset.mem_univ k)
  have hr := Real.sq_sqrt (le_max_right R 0)
  have hb := hk.trans (ha.trans (le_max_left R 0))
  nlinarith [norm_nonneg (a k), Real.sqrt_nonneg (max R 0)]

/-- Lemma 6.1(d): the global flow. -/
theorem galFlow_spec (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N : ℝ) (a : GalSpace L N) :
    galFlow p L N 0 a = a ∧
      ∀ t, HasDerivAt (fun s ↦ galFlow p L N s a) (galField p L N (galFlow p L N t a)) t := by
  exact odeFlow_spec (galField p L N) (contDiff_galField p hp L hL N) (galMass L N)
    (differentiable_galMass L N) (galMass_field p hp L N) (isCompact_galMass_sublevel L N) a

theorem continuous_galFlow (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N : ℝ) :
    Continuous fun q : ℝ × GalSpace L N ↦ galFlow p L N q.1 q.2 := by
  exact continuous_odeFlow (galField p L N) (contDiff_galField p hp L hL N) (galMass L N)
    (differentiable_galMass L N) (galMass_field p hp L N) (isCompact_galMass_sublevel L N)

theorem galFlow_add (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N s t : ℝ) (a : GalSpace L N) :
    galFlow p L N (s + t) a = galFlow p L N s (galFlow p L N t a) := by
  exact odeFlow_add (galField p L N) (contDiff_galField p hp L hL N) (galMass L N)
    (differentiable_galMass L N) (galMass_field p hp L N) (isCompact_galMass_sublevel L N) s t a

/-- Lemma 6.1(c): conservation of `H_N` and `M`. -/
theorem galHam_galFlow (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N t : ℝ) (a : GalSpace L N) :
    galHam p L N (galFlow p L N t a) = galHam p L N a ∧
      galMass L N (galFlow p L N t a) = galMass L N a := by
  have hH := fderiv_galHam p hp L hL N
  have hHX : ∀ b, fderiv ℝ (galHam p L N) b (galField p L N b) = 0 := by
    intro b
    rw [hH.2, Complex.re_sum]
    apply Finset.sum_eq_zero
    intro k _
    simp only [map_mul, Complex.conj_I, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im]
    ring
  constructor
  · exact odeFlow_conserved (galField p L N) (contDiff_galField p hp L hL N) (galMass L N)
      (differentiable_galMass L N) (galMass_field p hp L N) (isCompact_galMass_sublevel L N)
      (galHam p L N) hH.1 hHX t a
  · exact odeFlow_conserved (galField p L N) (contDiff_galField p hp L hL N) (galMass L N)
      (differentiable_galMass L N) (galMass_field p hp L N) (isCompact_galMass_sublevel L N)
      (galMass L N) (differentiable_galMass L N) (galMass_field p hp L N) t a

/-- Lemma 6.1(d): `Ψ^N_t` is `C¹` with `det DΨ^N_t ≡ 1`. -/
theorem contDiff_galFlow (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N t : ℝ) :
    ContDiff ℝ 1 (galFlow p L N t) ∧ ∀ a, (fderiv ℝ (galFlow p L N t) a).det = 1 := by
  constructor
  · exact contDiff_odeFlow (galField p L N) (contDiff_galField p hp L hL N) (galMass L N)
      (differentiable_galMass L N) (galMass_field p hp L N) (isCompact_galMass_sublevel L N) t
  · exact det_fderiv_odeFlow (galField p L N) (contDiff_galField p hp L hL N) (galMass L N)
      (differentiable_galMass L N) (galMass_field p hp L N) (isCompact_galMass_sublevel L N)
      (trace_fderiv_galField p hp L hL N) t

end InfiniteVolume.Periodic

end
