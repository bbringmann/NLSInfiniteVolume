module

public import InfiniteVolume.ODE.FlowInvariance
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Kernel.Invariance

/-!
# Hamiltonian momentum refresh

The definitions of §7 of `docs/notes/stochastic-heat-langevin.md` are followed by Gibbs
integrability, Hamiltonian flow invariance, Gaussian momentum refresh, and the explicit one-step
remainder estimate.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- (U1)–(U4) of §7 with data `(c_U, C_U, A, m, K_U)` (`∇U = gradient U`; the four hypotheses
bundled in one structure). -/
structure IsLangevinPotential (U : E → ℝ) (cU CU A m KU : ℝ) : Prop where
  contDiff : ContDiff ℝ 2 U
  coercive : 0 < cU ∧ 0 ≤ CU ∧ ∀ q, cU * ‖q‖ ^ 2 - CU ≤ U q
  lipschitz : 1 ≤ A ∧ 1 ≤ m ∧
    ∀ q q', ‖gradient U q - gradient U q'‖ ≤ A * (1 + ‖q‖ + ‖q'‖) ^ (m - 1) * ‖q - q'‖
  growth : ∀ q, ‖gradient U q‖ ≤ A * (1 + ‖q‖) ^ m ∧ |U q| ≤ A * (1 + ‖q‖) ^ (m + 1)
  monotone : 0 ≤ KU ∧ ∀ q q', -KU * ‖q - q'‖ ^ 2 ≤ ⟪gradient U q - gradient U q', q - q'⟫_ℝ

/-- The Gibbs law `ν = 𝖹_U⁻¹ e^{-U} μ`, `𝖹_U = ∫ e^{-U} dμ` (Lemma S7.2), for an add-Haar `μ`. Junk:
the zero measure if `e^{-U}` is not `μ`-integrable (good case `gibbsLawU_spec`). -/
def gibbsLawU (μ : Measure E) (U : E → ℝ) : Measure E :=
  μ.withDensity fun q ↦ ENNReal.ofReal ((∫ q', Real.exp (-U q') ∂μ)⁻¹ * Real.exp (-U q))

/-- The auxiliary Hamiltonian `ℋ(q, ξ) = U(q) + |ξ|²/2` (Lemma S7.3). -/
def hamFn (U : E → ℝ) (z : E × E) : ℝ := U z.1 + ‖z.2‖ ^ 2 / 2

/-- The Hamiltonian field `𝒥(q, ξ) = (ξ, -∇U(q))` (Lemma S7.3). -/
def hamField (U : E → ℝ) (z : E × E) : E × E := (z.2, -gradient U z.1)

/-- The Hamiltonian flow `𝒯_t = odeFlow 𝒥 t` (Lemma S7.3). -/
def hamFlow (U : E → ℝ) (t : ℝ) : E × E → E × E := odeFlow (hamField U) t

/-- `𝒯^q_τ(q, ξ) = pr₁ 𝒯_τ(q, ξ)` (Prop. S7.4). -/
def hamPos (U : E → ℝ) (τ : ℝ) (q ξ : E) : E := (hamFlow U τ (q, ξ)).1

/-- `𝒬_τ(q, ·) = (𝒯^q_τ(q, ·))_* γ_E` (Prop. S7.4). -/
def refreshKernelFun (U : E → ℝ) (τ : ℝ) (q : E) : Measure E := (stdGaussian E).map (hamPos U τ q)

/-- The Gaussian-momentum-refresh kernel (junk `0` if not measurable; it is, `hamPos` is
continuous). -/
def refreshKernel (U : E → ℝ) (τ : ℝ) : Kernel E E := by
  classical
  exact if h : Measurable (refreshKernelFun U τ) then ⟨refreshKernelFun U τ, h⟩ else 0

/-- The one-step remainder `r_τ(q, ξ) = 𝒯^q_τ(q, ξ) - (q + τξ - τ²/2 ∇U(q))` (Lemma S7.5). -/
def refreshRem (U : E → ℝ) (τ : ℝ) (q ξ : E) : E :=
  hamPos U τ q ξ - (q + τ • ξ - (τ ^ 2 / 2) • gradient U q)

/-- `c_v = (2A + 1 + 2C_U)^{1/2}` (Lemma S7.5). -/
def refreshCv (A CU : ℝ) : ℝ := Real.sqrt (2 * A + 1 + 2 * CU)

/-- `C₁ = A/6 (2 + c_v)^{m-1} c_v` (Lemma S7.5). -/
def refreshC1 (A m CU : ℝ) : ℝ := A / 6 * (2 + refreshCv A CU) ^ (m - 1) * refreshCv A CU

end

end InfiniteVolume.Stochastic

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem contDiff_gradient_of_langevinPotential (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) : ContDiff ℝ 1 (gradient U) := by
  change ContDiff ℝ 1 ((toDual ℝ E).symm ∘ fun q => fderiv ℝ U q)
  exact (toDual ℝ E).symm.contDiff.comp
    (hU.contDiff.fderiv_right (by norm_num))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem differentiable_hamFn_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) : Differentiable ℝ (hamFn U) := by
  change Differentiable ℝ (fun z : E × E => U z.1 + ‖z.2‖ ^ 2 / 2)
  have hU1 := hU.contDiff.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
  have hUc : ContDiff ℝ 1 (fun z : E × E => U z.1) := hU1.comp contDiff_fst
  have hn : ContDiff ℝ 1 (fun x : E => ‖x‖ ^ 2) := contDiff_norm_sq ℝ
  have hnc : ContDiff ℝ 1 (fun z : E × E => ‖z.2‖ ^ 2) := hn.comp contDiff_snd
  exact (hUc.add (hnc.div_const 2)).differentiable (by norm_num)

omit [MeasurableSpace E] [BorelSpace E] in
private theorem hamFn_conserved_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (z : E × E) :
    fderiv ℝ (hamFn U) z (hamField U z) = 0 := by
  rcases z with ⟨q, ξ⟩
  change fderiv ℝ (fun z : E × E => U z.1 + ‖z.2‖ ^ 2 / 2) (q, ξ)
    (ξ, -gradient U q) = 0
  have hUdiff := hU.contDiff.differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hUat := hUdiff q
  have hUa : DifferentiableAt ℝ (fun z : E × E => U z.1) (q, ξ) :=
    DifferentiableAt.comp (f := Prod.fst) (x := (q, ξ)) hUat differentiableAt_fst
  have hsqAt : DifferentiableAt ℝ (fun x : E => ‖x‖ ^ 2) ξ :=
    (hasStrictFDerivAt_norm_sq ξ).differentiableAt
  have hscaled : DifferentiableAt ℝ (fun x : E => ‖x‖ ^ 2 / 2) ξ := by
    convert hsqAt.const_mul (1 / 2 : ℝ) using 1
    ext x
    ring
  have hna : DifferentiableAt ℝ (fun z : E × E => ‖z.2‖ ^ 2 / 2) (q, ξ) :=
    DifferentiableAt.comp (f := Prod.snd) (x := (q, ξ)) hscaled differentiableAt_snd
  rw [fderiv_fun_add hUa hna]
  rw [show (fun z : E × E => U z.1) = U ∘ Prod.fst by rfl]
  rw [fderiv_comp (x := (q, ξ)) hUat differentiableAt_fst]
  rw [show (fun z : E × E => ‖z.2‖ ^ 2 / 2) =
    (fun x : E => ‖x‖ ^ 2 / 2) ∘ Prod.snd by rfl]
  rw [fderiv_comp (x := (q, ξ)) hscaled differentiableAt_snd]
  rw [show (fun x : E => ‖x‖ ^ 2 / 2) =
    (fun x : E => (1 / 2 : ℝ) * ‖x‖ ^ 2) by funext x; ring]
  rw [fderiv_const_mul hsqAt (1 / 2 : ℝ), fderiv_norm_sq_apply]
  simp only [fderiv_fst, fderiv_snd]
  simp only [one_div, innerSL, ContinuousLinearMap.smul_comp, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', smul_apply,
    ContinuousLinearMap.coe_snd', LinearMap.mkContinuous₂_apply, innerₛₗ_apply_apply,
    inner_neg_right, inner_gradient_right, conj_trivial, smul_neg, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, mul_neg, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    inv_mul_cancel_left₀, add_neg_cancel]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compact_hamFn_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (R : ℝ) : IsCompact {z | hamFn U z ≤ R} := by
  apply Metric.isCompact_iff_isClosed_bounded.2
  refine ⟨isClosed_le (differentiable_hamFn_aux U cU CU A m KU hU).continuous continuous_const, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  let B := |R| + CU
  have hc := hU.coercive.1
  have hCU := hU.coercive.2.1
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B / cU + 2 * B + 2, fun z hz => ?_⟩
  have hz' : U z.1 + ‖z.2‖ ^ 2 / 2 ≤ R := hz
  have hu := hU.coercive.2.2 z.1
  have hq : ‖z.1‖ ^ 2 ≤ B / cU := by
    apply (le_div_iff₀ hc).2
    dsimp [B]
    nlinarith [sq_nonneg ‖z.2‖, le_abs_self R]
  have hξ : ‖z.2‖ ^ 2 ≤ 2 * B := by
    dsimp [B]
    nlinarith [mul_nonneg hc.le (sq_nonneg ‖z.1‖), le_abs_self R]
  rw [Prod.norm_def]
  apply max_le
  · nlinarith [sq_nonneg (‖z.1‖ - 1)]
  · have hbdiv : 0 ≤ B / cU := div_nonneg hB hc.le
    nlinarith [sq_nonneg (‖z.2‖ - 1)]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem trace_hamField_aux (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (z : E × E) :
    LinearMap.trace ℝ (E × E) (fderiv ℝ (hamField U) z) = 0 := by
  let d := fderiv ℝ (gradient U) z.1
  let B := -(d.comp (ContinuousLinearMap.fst ℝ E E))
  have hg := (contDiff_gradient_of_langevinPotential U cU CU A m KU hU).differentiable one_ne_zero
  have hd : fderiv ℝ (hamField U) z = (ContinuousLinearMap.snd ℝ E E).prod B := by
    exact (hasFDerivAt_snd.prodMk ((hg z.1).hasFDerivAt.comp z hasFDerivAt_fst).neg).fderiv
  have he : ((ContinuousLinearMap.snd ℝ E E).prod B).toLinearMap =
      (LinearMap.inl ℝ E E).comp (LinearMap.snd ℝ E E) +
        (LinearMap.inr ℝ E E).comp B.toLinearMap := by
    apply LinearMap.ext
    intro x
    change (x.2, B x) = (x.2, (0 : E)) + (0, B x)
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  rw [hd, he, map_add, LinearMap.trace_comp_comm' (LinearMap.snd ℝ E E),
    LinearMap.trace_comp_comm' B.toLinearMap]
  have h₁ : (LinearMap.snd ℝ E E).comp (LinearMap.inl ℝ E E) = 0 := by ext x; rfl
  have h₂ : B.toLinearMap.comp (LinearMap.inr ℝ E E) = 0 := by
    ext x
    simp [B]
  simp only [h₁, h₂, map_zero, add_zero]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Lemma S7.3(a)–(c): `𝒥 ∈ C¹`, `ℋ` is conserved with compact sublevels, `tr D𝒥 = 0`. -/
theorem hamField_spec (U : E → ℝ) (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) :
    ContDiff ℝ 1 (hamField U) ∧ Differentiable ℝ (hamFn U) ∧
      (∀ z, fderiv ℝ (hamFn U) z (hamField U z) = 0) ∧ (∀ R : ℝ, IsCompact {z | hamFn U z ≤ R}) ∧
      ∀ z, LinearMap.trace ℝ (E × E) (fderiv ℝ (hamField U) z) = 0 := by
  refine ⟨?_, differentiable_hamFn_aux U cU CU A m KU hU,
    hamFn_conserved_aux U cU CU A m KU hU, compact_hamFn_aux U cU CU A m KU hU,
    trace_hamField_aux U cU CU A m KU hU⟩
  have hg := contDiff_gradient_of_langevinPotential U cU CU A m KU hU
  unfold hamField
  fun_prop

/-- Lemma S7.3(d): `𝒯_t` preserves `e^{-ℋ} dq dξ`. -/
theorem map_hamFlow_withDensity (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (t : ℝ) :
    ((μ.prod μ).withDensity fun z ↦ ENNReal.ofReal (Real.exp (-hamFn U z))).map (hamFlow U t) =
      (μ.prod μ).withDensity fun z ↦ ENNReal.ofReal (Real.exp (-hamFn U z)) := by
  obtain ⟨hX, hM, hMX, hMc, hdiv⟩ := hamField_spec U cU CU A m KU hU
  apply map_withDensity_odeFlow (μ.prod μ) (hamField U) hX (hamFn U) hM hMX hMc hdiv t
  · exact (Real.continuous_exp.comp hM.continuous.neg).measurable.ennreal_ofReal
  · intro z
    rw [odeFlow_conserved (hamField U) hX (hamFn U) hM hMX hMc (hamFn U) hM hMX t z]

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_hamPos (U : E → ℝ) (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU)
    (τ : ℝ) : Continuous fun z : E × E ↦ hamPos U τ z.1 z.2 := by
  obtain ⟨hX, hM, hMX, hMc, _⟩ := hamField_spec U cU CU A m KU hU
  exact continuous_fst.comp ((continuous_odeFlow (hamField U) hX (hamFn U) hM hMX hMc).comp
    (continuous_const.prodMk continuous_id))

private theorem gaussian_pi_density_aux {ι : Type*} [Fintype ι] :
    Measure.pi (fun _ : ι => gaussianReal 0 1) =
      (Measure.pi fun _ : ι => (volume : Measure ℝ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (fun i => (integrable_gaussianPDFReal 0 1).restrict))
    (Filter.Eventually.of_forall (fun x => Finset.prod_nonneg
      (fun i _ => gaussianPDFReal_nonneg 0 1 (x i)))), integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg
    (fun x => gaussianPDFReal_nonneg 0 1 x))]
  apply Finset.prod_congr rfl
  intro i _
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ (hs i)]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_gaussianPDFReal 0 1).restrict
    (Filter.Eventually.of_forall (fun x => gaussianPDFReal_nonneg 0 1 x)))

private theorem map_density_equiv_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y => f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, setLIntegral_map (μ := μ) (f := fun y => f (e.symm y)) hs
      (hf.comp e.symm.measurable) e.measurable]
  simp only [e.symm_apply_apply]

/-- The standard Gaussian of `E` has Gaussian density with respect to any add-Haar measure. -/
theorem stdGaussian_eq_smul_withDensity (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∃ c : ℝ≥0∞, c ≠ 0 ∧ c ≠ ⊤ ∧
      stdGaussian E = c • μ.withDensity fun ξ ↦ ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2 / 2)) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let e := b.toBasis.equivFunL.symm
  let em := e.toHomeomorph.toMeasurableEquiv
  let ν := (Measure.pi fun _ : Fin (Module.finrank ℝ E) => (volume : Measure ℝ)).map e
  have hν : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map _
  let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ ^ Module.finrank ℝ E
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hpdf : ∀ ξ : E, (∏ i, gaussianPDFReal 0 1 (em.symm ξ i)) =
      c₀ * Real.exp (-‖ξ‖ ^ 2 / 2) := by
    intro ξ
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    change c₀ * Real.exp (∑ i, -(em.symm ξ i) ^ 2 / 2) = _
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
    congr 2
    have hcoords : ∀ i, em.symm ξ i = ⟪b i, ξ⟫_ℝ := by
      intro i
      change b.toBasis.equivFun ξ i = _
      rw [Module.Basis.equivFun_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply]
    simp only [hcoords, OrthonormalBasis.sum_sq_inner_right]
  have hs : stdGaussian E = ENNReal.ofReal c₀ • ν.withDensity
      (fun ξ => ENNReal.ofReal (Real.exp (-‖ξ‖ ^ 2 / 2))) := by
    rw [stdGaussian_eq_map_pi_orthonormalBasis b]
    have he : (fun x => ∑ i, x i • b i) = ⇑em := by
      funext x
      exact (Module.Basis.equivFun_symm_apply b.toBasis x).symm
    rw [he, gaussian_pi_density_aux, map_density_equiv_aux _ em _ (by fun_prop)]
    change ν.withDensity (fun ξ => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (em.symm ξ i))) = _
    simp only [hpdf, ENNReal.ofReal_mul hc₀.le]
    exact withDensity_smul _ (by fun_prop)
  have hhaar := Measure.isAddLeftInvariant_eq_smul ν μ
  let c := ENNReal.ofReal c₀ * ENNReal.ofReal (Measure.addHaarScalarFactor ν μ)
  refine ⟨c, ?_, ?_, ?_⟩
  · dsimp [c]
    apply mul_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr hc₀)
    exact ENNReal.ofReal_ne_zero_iff.mpr (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν μ)
  · dsimp [c]
    finiteness
  · rw [hs, hhaar]
    rw [← Measure.coe_nnreal_smul, withDensity_smul_measure, smul_smul]
    simp only [c, ENNReal.ofReal_coe_nnreal]

private theorem integrable_gaussian_aux (μ : Measure E) [μ.IsAddHaarMeasure]
    (c : ℝ) (hc : 0 < c) : Integrable (fun q : E => Real.exp (-c * ‖q‖ ^ 2)) μ := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := E) (b := (c : ℂ)) (by simpa only [Complex.ofReal_re] using hc) 0 0).re
  have hv : Integrable (fun q : E => Real.exp (-c * ‖q‖ ^ 2)) volume := by
    convert h using 1
    funext q
    simp only [zero_mul, add_zero, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
      ← Complex.ofReal_mul]
    change Real.exp (-c * ‖q‖ ^ 2) = (Complex.exp ((-c * ‖q‖ ^ 2 : ℝ) : ℂ)).re
    rw [Complex.exp_ofReal_re]
  rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  exact hv.smul_measure_nnreal

private theorem polynomial_gaussian_aux (μ : Measure E) [μ.IsAddHaarMeasure]
    (c k : ℝ) (hc : 0 < c) (hk : 0 ≤ k) :
    Integrable (fun q : E => (1 + ‖q‖) ^ k * Real.exp (-c * ‖q‖ ^ 2)) μ := by
  have hb : ∀ r : ℝ, 0 ≤ r → (1 + r) ^ k * Real.exp (-c * r ^ 2) ≤
      Real.exp (k ^ 2 / (2 * c)) * Real.exp (-(c / 2) * r ^ 2) := by
    intro r hr
    have hl := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + r)
    have hpow : (1 + r) ^ k ≤ Real.exp (k * r) := by
      rw [Real.rpow_def_of_pos (by positivity)]
      apply Real.exp_le_exp.mpr
      nlinarith
    calc
      (1 + r) ^ k * Real.exp (-c * r ^ 2) ≤ Real.exp (k * r) * Real.exp (-c * r ^ 2) :=
        mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ ≤ Real.exp (k ^ 2 / (2 * c)) * Real.exp (-(c / 2) * r ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hdiv : k ^ 2 / (2 * c) * (2 * c) = k ^ 2 :=
          div_mul_cancel₀ _ (by positivity)
        nlinarith [sq_nonneg (c * r - k)]
  apply ((integrable_gaussian_aux μ (c / 2) (by positivity)).const_mul
    (Real.exp (k ^ 2 / (2 * c)))).mono' (by fun_prop)
  exact Filter.Eventually.of_forall (fun q => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hb ‖q‖ (norm_nonneg _))

private theorem polynomial_gibbs_density_aux (μ : Measure E) [μ.IsAddHaarMeasure]
    (U : E → ℝ) (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU)
    (k : ℝ) (hk : 0 ≤ k) : Integrable (fun q => (1 + ‖q‖) ^ k * Real.exp (-U q)) μ := by
  apply ((polynomial_gaussian_aux μ cU k hU.coercive.1 hk).const_mul
    (Real.exp CU)).mono' (by have hc := hU.contDiff.continuous; fun_prop)
  filter_upwards [] with q
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have he : Real.exp (-U q) ≤ Real.exp CU * Real.exp (-cU * ‖q‖ ^ 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hU.coercive.2.2 q])
  have hmul := mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (x := 1 + ‖q‖) (by positivity) k)
  nlinarith

/-- Lemma S7.2: `𝖹_U ∈ (0, ∞)`, `ν` is a probability measure with all polynomial moments, and so
is `ν ⊗ γ_E`. -/
theorem gibbsLawU_spec (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) :
    0 < ∫ q, Real.exp (-U q) ∂μ ∧ Integrable (fun q ↦ Real.exp (-U q)) μ ∧
      IsProbabilityMeasure (gibbsLawU μ U) ∧
      ∀ k : ℝ, 0 ≤ k → ∫⁻ z, ENNReal.ofReal ((1 + ‖z.1‖ + ‖z.2‖) ^ k)
        ∂(gibbsLawU μ U).prod (stdGaussian E) < ⊤ := by
  have hUcont := hU.contDiff.continuous
  have hi : Integrable (fun q => Real.exp (-U q)) μ := by
    simpa only [Real.rpow_zero, one_mul] using
      polynomial_gibbs_density_aux μ U cU CU A m KU hU 0 le_rfl
  have hz : 0 < ∫ q, Real.exp (-U q) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun q => (Real.exp_pos _).le) hi]
    have hs : Function.support (fun q : E => Real.exp (-U q)) = univ := by
      ext q
      change Real.exp (-U q) ≠ 0 ↔ True
      exact iff_true_intro (Real.exp_ne_zero _)
    rw [hs]
    exact Measure.measure_univ_pos.mpr (NeZero.ne μ)
  have hprob : IsProbabilityMeasure (gibbsLawU μ U) := by
    constructor
    rw [gibbsLawU, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
        (Filter.Eventually.of_forall (fun q => by positivity)), integral_const_mul,
      inv_mul_cancel₀ hz.ne', ENNReal.ofReal_one]
  refine ⟨hz, hi, hprob, fun k hk => ?_⟩
  have hgm : Integrable (fun q => (1 + ‖q‖) ^ k) (gibbsLawU μ U) := by
    rw [gibbsLawU]
    apply (integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall (fun q => ENNReal.ofReal_lt_top))).mpr
    have hh := (polynomial_gibbs_density_aux μ U cU CU A m KU hU k hk).const_mul
      ((∫ q, Real.exp (-U q) ∂μ)⁻¹)
    convert hh using 1
    funext q
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    ring
  obtain ⟨c, hc0, hctop, hgamma⟩ := stdGaussian_eq_smul_withDensity μ
  have hγm : Integrable (fun q => (1 + ‖q‖) ^ k) (stdGaussian E) := by
    rw [hgamma]
    apply Integrable.smul_measure _ hctop
    apply (integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (Filter.Eventually.of_forall (fun q => ENNReal.ofReal_lt_top))).mpr
    have hh := polynomial_gaussian_aux μ (1 / 2) k (by norm_num) hk
    convert hh using 1
    funext q
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    rw [show -‖q‖ ^ 2 / 2 = -(1 / 2 : ℝ) * ‖q‖ ^ 2 by ring, mul_comm]
  have hjoint : Integrable (fun z : E × E => (1 + ‖z.1‖ + ‖z.2‖) ^ k)
      ((gibbsLawU μ U).prod (stdGaussian E)) := by
    apply (hgm.mul_prod hγm).mono' (by fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← Real.mul_rpow (by positivity : 0 ≤ 1 + ‖z.1‖) (by positivity : 0 ≤ 1 + ‖z.2‖)]
    exact Real.rpow_le_rpow (by positivity)
      (by nlinarith [mul_nonneg (norm_nonneg z.1) (norm_nonneg z.2)]) hk
  rw [← ofReal_integral_eq_lintegral_ofReal hjoint
    (Filter.Eventually.of_forall (fun z => Real.rpow_nonneg (by positivity) _))]
  exact ENNReal.ofReal_lt_top

/-- Prop. S7.4 (exact invariance of the refresh kernel): `ν𝒬_τ = ν`, and
`𝒯_τ(q, ξ) ∼ ν ⊗ γ_E` for `(q, ξ) ∼ ν ⊗ γ_E`. -/
theorem refreshKernel_invariant (μ : Measure E) [μ.IsAddHaarMeasure] (U : E → ℝ)
    (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU) (τ : ℝ) :
    (refreshKernel U τ).Invariant (gibbsLawU μ U) ∧
      ((gibbsLawU μ U).prod (stdGaussian E)).map (hamFlow U τ) =
        (gibbsLawU μ U).prod (stdGaussian E) := by
  have hUc := hU.contDiff.continuous
  have hz := (gibbsLawU_spec μ U cU CU A m KU hU).1
  obtain ⟨c, _, _, hgamma⟩ := stdGaussian_eq_smul_withDensity μ
  let Z := ∫ q, Real.exp (-U q) ∂μ
  let ρ := fun z : E × E => ENNReal.ofReal (Real.exp (-hamFn U z))
  have hd : (gibbsLawU μ U).prod (stdGaussian E) =
      (ENNReal.ofReal Z⁻¹ * c) • (μ.prod μ).withDensity ρ := by
    have hg : gibbsLawU μ U = ENNReal.ofReal Z⁻¹ •
        μ.withDensity (fun q => ENNReal.ofReal (Real.exp (-U q))) := by
      unfold gibbsLawU
      simp only [ENNReal.ofReal_mul (inv_nonneg.mpr hz.le)]
      exact withDensity_smul _ (by fun_prop)
    rw [hg, hgamma, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      prod_withDensity (by fun_prop) (by fun_prop)]
    congr 2
    funext z
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    dsimp [ρ, hamFn]
    ring
  obtain ⟨hX, hM, hMX, hMc, _⟩ := hamField_spec U cU CU A m KU hU
  have hflow : Measurable (hamFlow U τ) :=
    ((continuous_odeFlow (hamField U) hX (hamFn U) hM hMX hMc).comp
      (continuous_const.prodMk continuous_id)).measurable
  have hinv : ((gibbsLawU μ U).prod (stdGaussian E)).map (hamFlow U τ) =
      (gibbsLawU μ U).prod (stdGaussian E) := by
    rw [hd, Measure.map_smul _ hflow.aemeasurable, map_hamFlow_withDensity μ U cU CU A m KU hU τ]
  refine ⟨?_, hinv⟩
  let F := fun z : E × E => hamPos U τ z.1 z.2
  have hF : Measurable F := (continuous_hamPos U cU CU A m KU hU τ).measurable
  have hkernel : Measurable (refreshKernelFun U τ) := by
    have hh := (Measure.measurable_map F hF).comp
      (Measurable.map_prodMk_left (ν := stdGaussian E))
    convert hh using 1
    funext q
    change refreshKernelFun U τ q = ((stdGaussian E).map (Prod.mk q)).map F
    rw [Measure.map_map hF measurable_prodMk_left]
    rfl
  have hbind : (gibbsLawU μ U).bind (refreshKernel U τ) =
      ((gibbsLawU μ U).prod (stdGaussian E)).map F := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hF hs,
      Measure.prod_apply (hF hs)]
    apply lintegral_congr
    intro q
    rw [refreshKernel, dite_eq_left hkernel]
    change (stdGaussian E).map (hamPos U τ q) s = _
    have hpos : Measurable (hamPos U τ q) := hF.comp
      (measurable_const.prodMk measurable_id : Measurable (fun ξ : E => (q, ξ)))
    rw [Measure.map_apply hpos hs]
    rfl
  change (gibbsLawU μ U).bind (refreshKernel U τ) = gibbsLawU μ U
  rw [hbind]
  change ((gibbsLawU μ U).prod (stdGaussian E)).map (Prod.fst ∘ hamFlow U τ) = _
  rw [← Measure.map_map measurable_fst hflow, hinv, Measure.map_fst_prod, measure_univ, one_smul]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem integral_remainder_aux (Q V G : ℝ → E) (q ξ g : E)
    (hQ0 : Q 0 = q) (hV0 : V 0 = ξ) (hQ : ∀ s, HasDerivAt Q (V s) s)
    (hV : ∀ s, HasDerivAt V (-G s) s) (hGc : Continuous G)
    (D τ : ℝ) (hτ : 0 ≤ τ) (hb : ∀ s ∈ Icc 0 τ, ‖G s - g‖ ≤ D * s) :
    ‖Q τ - (q + τ • ξ - (τ ^ 2 / 2) • g)‖ ≤ D * τ ^ 3 / 6 := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := fun s => V s - ξ + s • g
  let R := fun s => Q s - q - s • ξ + (s ^ 2 / 2) • g
  have hAc : Continuous A := by
    dsimp [A]
    exact ((continuous_iff_continuousAt.mpr (fun s => (hV s).continuousAt)).sub
      continuous_const).add (continuous_id.smul continuous_const)
  have hAd : ∀ s, HasDerivAt A (-G s + g) s := by
    intro s
    convert ((hV s).sub_const ξ).add ((hasDerivAt_id s).smul_const g) using 1
    · funext r
      simp only [A, Pi.add_apply, id_eq]
    · simp only [one_smul]
  have hA0 : A 0 = 0 := by simp only [A, hV0, sub_self, zero_smul, add_zero]
  have hAbound : ∀ s ∈ Icc 0 τ, ‖A s‖ ≤ D * s ^ 2 / 2 := by
    intro s hs
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ => hAd r) ((hGc.neg.add continuous_const).intervalIntegrable 0 s)
    rw [hA0, sub_zero] at hf
    rw [← hf]
    have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hs.1
      (Filter.Eventually.of_forall (fun r hr => show ‖-G r + g‖ ≤ D * r from by
        rw [neg_add_eq_sub, norm_sub_rev]
        exact hb r ⟨hr.1.le, hr.2.trans hs.2⟩))
      ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
    rw [intervalIntegral.integral_const_mul, integral_id] at hi
    simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero, mul_div_assoc] using hi
  have hRd : ∀ s, HasDerivAt R (A s) s := by
    intro s
    have hh := (((hQ s).sub_const q).sub ((hasDerivAt_id s).smul_const ξ)).add
      (((hasDerivAt_id s).pow 2).div_const 2 |>.smul_const g)
    convert hh using 1
    · funext r
      simp only [R, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq]
    · dsimp [A]
      simp only [one_smul, pow_one, mul_one,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hR0 : R 0 = 0 := by simp only [R, hQ0, sub_self, zero_smul, zero_pow
    (by norm_num : (2 : ℕ) ≠ 0), zero_div, add_zero]
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hRd r)
    (hAc.intervalIntegrable 0 τ)
  rw [hR0, sub_zero] at hf
  have hi := intervalIntegral.norm_integral_le_of_norm_le (μ := volume) hτ
    (Filter.Eventually.of_forall (fun r hr => hAbound r ⟨hr.1.le, hr.2⟩))
    ((continuous_const.mul (continuous_id.pow 2) |>.div_const 2).intervalIntegrable 0 τ)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
    integral_pow] at hi
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, zero_pow, sub_zero] at hi
  rw [hf] at hi
  have he : R τ = Q τ - (q + τ • ξ - (τ ^ 2 / 2) • g) := by dsimp [R]; abel
  rw [he] at hi
  convert hi using 1
  ring

omit [MeasurableSpace E] [BorelSpace E] in
/-- Lemma S7.5 (one-step expansion; only the local Lipschitz bound of `∇U`). -/
theorem refreshRem_le (U : E → ℝ) (cU CU A m KU : ℝ) (hU : IsLangevinPotential U cU CU A m KU)
    (τ : ℝ) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (q ξ : E) :
    ‖refreshRem U τ q ξ‖ ≤ refreshC1 A m CU * τ ^ 3 * (1 + ‖q‖ + ‖ξ‖) ^ (m * (m + 1) / 2) ∧
      ‖hamPos U τ q ξ - q‖ ≤ refreshCv A CU * τ * (1 + ‖q‖ + ‖ξ‖) ^ ((m + 1) / 2) := by
  obtain ⟨hX, hM, hMX, hMc, _⟩ := hamField_spec U cU CU A m KU hU
  let Q := fun s => (hamFlow U s (q, ξ)).1
  let V := fun s => (hamFlow U s (q, ξ)).2
  have hs := odeFlow_spec (hamField U) hX (hamFn U) hM hMX hMc (q, ξ)
  have hQ0 : Q 0 = q := congrArg Prod.fst hs.1
  have hV0 : V 0 = ξ := congrArg Prod.snd hs.1
  have hQd : ∀ s, HasDerivAt Q (V s) s := fun s => (hs.2 s).fst
  have hVd : ∀ s, HasDerivAt V (-gradient U (Q s)) s := fun s => (hs.2 s).snd
  have hQc : Continuous Q := continuous_iff_continuousAt.mpr (fun s => (hQd s).continuousAt)
  have hGc : Continuous (fun s => gradient U (Q s)) :=
    (contDiff_gradient_of_langevinPotential U cU CU A m KU hU).continuous.comp hQc
  let B := 1 + ‖q‖ + ‖ξ‖
  let p := (m + 1) / 2
  let b₀ := refreshCv A CU * B ^ p
  have hA := hU.lipschitz.1
  have hm := hU.lipschitz.2.1
  have hcU := hU.coercive.1
  have hCU := hU.coercive.2.1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith [norm_nonneg q, norm_nonneg ξ]
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB1
  have hp : 1 ≤ p := by dsimp [p]; linarith
  have hcv : 0 ≤ refreshCv A CU := Real.sqrt_nonneg _
  have hcvSq : refreshCv A CU ^ 2 = 2 * A + 1 + 2 * CU := Real.sq_sqrt (by positivity)
  have hb₀ : 0 ≤ b₀ := mul_nonneg hcv (Real.rpow_nonneg hB.le p)
  have hBp1 : 1 ≤ B ^ (m + 1) := Real.one_le_rpow hB1 (by linarith)
  have hBsq : B ^ 2 ≤ B ^ (m + 1) := by
    rw [← Real.rpow_natCast B 2]
    exact Real.rpow_le_rpow_of_exponent_le hB1 (by norm_num; linarith)
  have hBsqp : (B ^ p) ^ 2 = B ^ (m + 1) := by
    rw [← Real.rpow_mul_natCast hB.le]
    congr 1
    dsimp [p]
    ring
  have hb₀Sq : b₀ ^ 2 = (2 * A + 1 + 2 * CU) * B ^ (m + 1) := by
    dsimp [b₀]
    rw [mul_pow, hcvSq, hBsqp]
  have hVbound : ∀ s, ‖V s‖ ≤ b₀ := by
    intro s
    have he := odeFlow_conserved (hamField U) hX (hamFn U) hM hMX hMc
      (hamFn U) hM hMX s (q, ξ)
    change U (Q s) + ‖V s‖ ^ 2 / 2 = U q + ‖ξ‖ ^ 2 / 2 at he
    have hlow := hU.coercive.2.2 (Q s)
    have hupper := (le_abs_self (U q)).trans (hU.growth q).2
    have hpow : (1 + ‖q‖) ^ (m + 1) ≤ B ^ (m + 1) :=
      Real.rpow_le_rpow (by positivity) (by dsimp [B]; linarith [norm_nonneg ξ]) (by linarith)
    have hξ : ‖ξ‖ ^ 2 ≤ B ^ (m + 1) := by
      have hξB : ‖ξ‖ ≤ B := by dsimp [B]; linarith [norm_nonneg q]
      exact (pow_le_pow_left₀ (norm_nonneg ξ) hξB 2).trans hBsq
    have hCUle := mul_le_mul_of_nonneg_left hBp1 (by linarith : 0 ≤ 2 * CU)
    have hAle := mul_le_mul_of_nonneg_left hpow (by linarith : 0 ≤ 2 * A)
    have henergy : ‖V s‖ ^ 2 ≤ b₀ ^ 2 := by
      rw [hb₀Sq]
      linarith only [he, hlow, hupper, hAle, hCUle, hξ, mul_nonneg hcU.le (sq_nonneg ‖Q s‖)]
    exact le_of_pow_le_pow_left₀ two_ne_zero hb₀ henergy
  have hdisp : ∀ s ∈ Icc 0 τ, ‖Q s - q‖ ≤ s * b₀ := by
    intro s hs'
    have hh := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun r (_ : r ∈ Icc 0 τ) => (hQd r).hasDerivWithinAt)
      (fun r (_ : r ∈ Ico 0 τ) => hVbound r) s hs'
    rw [hQ0, sub_zero, mul_comm] at hh
    exact hh
  have hBple : B ≤ B ^ p := by
    calc
      B = B ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ B ^ p := Real.rpow_le_rpow_of_exponent_le hB1 hp
  let C := A * ((2 + refreshCv A CU) * B ^ p) ^ (m - 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hgbound : ∀ s ∈ Icc 0 τ,
      ‖gradient U (Q s) - gradient U q‖ ≤ (C * b₀) * s := by
    intro s hs'
    have hsd := hdisp s hs'
    have hs1 : s ≤ 1 := hs'.2.trans hτ1
    have hQs : ‖Q s‖ ≤ ‖q‖ + b₀ := by
      have htri := norm_le_norm_sub_add (Q s) q
      have hsb := mul_le_mul_of_nonneg_right hs1 hb₀
      linarith only [htri, hsd, hsb]
    have hr : 1 + ‖Q s‖ + ‖q‖ ≤ (2 + refreshCv A CU) * B ^ p := by
      have hqB : 1 + 2 * ‖q‖ ≤ 2 * B := by dsimp [B]; linarith [norm_nonneg ξ]
      dsimp [b₀] at hQs
      linarith only [hQs, hqB, hBple]
    have hpows := Real.rpow_le_rpow (by positivity : 0 ≤ 1 + ‖Q s‖ + ‖q‖) hr
      (by linarith : 0 ≤ m - 1)
    have hgrad := hU.lipschitz.2.2 (Q s) q
    have hcoef := mul_le_mul_of_nonneg_left hpows (by linarith : 0 ≤ A)
    have hmul := mul_le_mul hcoef hsd (norm_nonneg (Q s - q)) hC
    calc
      ‖gradient U (Q s) - gradient U q‖ ≤
          A * (1 + ‖Q s‖ + ‖q‖) ^ (m - 1) * ‖Q s - q‖ := hgrad
      _ ≤ (C * b₀) * s := by dsimp [C]; linarith only [hmul]
  have hr := integral_remainder_aux Q V (fun s => gradient U (Q s)) q ξ (gradient U q)
    hQ0 hV0 hQd hVd hGc (C * b₀) τ hτ0.le hgbound
  have hpows : (B ^ p) ^ (m - 1) * B ^ p = B ^ (m * (m + 1) / 2) := by
    rw [← Real.rpow_mul hB.le, ← Real.rpow_add hB]
    congr 1
    dsimp [p]
    ring
  have hconst : C * b₀ * τ ^ 3 / 6 =
      refreshC1 A m CU * τ ^ 3 * B ^ (m * (m + 1) / 2) := by
    dsimp [C, b₀, refreshC1]
    rw [Real.mul_rpow (by positivity : 0 ≤ 2 + refreshCv A CU)
      (Real.rpow_nonneg hB.le p)]
    calc
      A * ((2 + refreshCv A CU) ^ (m - 1) * (B ^ p) ^ (m - 1)) *
          (refreshCv A CU * B ^ p) * τ ^ 3 / 6 =
          (A / 6 * (2 + refreshCv A CU) ^ (m - 1) * refreshCv A CU * τ ^ 3) *
            ((B ^ p) ^ (m - 1) * B ^ p) := by ring
      _ = _ := by rw [hpows]
  rw [hconst] at hr
  refine ⟨hr, ?_⟩
  have hh := hdisp τ ⟨hτ0.le, le_rfl⟩
  change ‖Q τ - q‖ ≤ _
  dsimp [b₀] at hh
  linarith only [hh]

end

end InfiniteVolume.Stochastic
