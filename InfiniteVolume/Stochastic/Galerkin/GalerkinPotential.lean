module

public import InfiniteVolume.Stochastic.Langevin.Hamiltonian
public import InfiniteVolume.Periodic.GalerkinGibbs
public import InfiniteVolume.Stochastic.Nonlinearity
import InfiniteVolume.Periodic.TruncatedGibbs
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The Galerkin potential

Lemmas S8.2 and S8.3 of `docs/notes/stochastic-heat-langevin.md`: the Galerkin potential `U_N` on
the real coordinate space of the Fourier modes satisfies (U1)–(U4) (with `m = p`, `c_U = 1/2`,
`C_U = 0`, `K_U = 0`), its gradient, the Haar measure of the coordinate space, and the Galerkin
Gibbs law on the common Gaussian field.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- The Euclidean Galerkin space `E_N = ℂ^{𝓘_N}` with `|a|² = ∑|a_n|²` (§II.C). -/
abbrev GalE (L N : ℝ) : Type := EuclideanSpace ℂ ↥(Periodic.modes L N)

/-- Coordinates: `E_N ≃ GalSpace L N` (the coordinate space of the periodic flow, sup norm). -/
def galEquiv (L N : ℝ) : GalE L N ≃L[ℂ] Periodic.GalSpace L N := EuclideanSpace.equiv _ ℂ

/-- Lebesgue measure `∏ d Re a_n d Im a_n` on `E_N`, transported from `GalSpace`. -/
def galVol (L N : ℝ) : Measure (GalE L N) :=
  (volume : Measure (Periodic.GalSpace L N)).map (galEquiv L N).symm

/-- The Galerkin energy `U_N(a) = ½∑ λ_n|a_n|² + V(ǎ)` (Lemma S8.2). -/
def galPotE (p L N : ℝ) (a : GalE L N) : ℝ :=
  1 / 2 * ∑ k, jp ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 +
    gibbsPotential p L (Periodic.ofGalB L N (galEquiv L N a)).toContinuousMap

/-- `A_N = 1 + N² + (2πL)^{1/2} p α_N^p + 2πL α_N^{p+1}`,
`α_N = (d_N/2πL)^{1/2}` (Lemma S8.2(c)). -/
def galA (p L N : ℝ) : ℝ :=
  1 + N ^ 2 + (2 * Real.pi * L) ^ (1 / 2 : ℝ) * p *
      (((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L)) ^ (p / 2) +
    2 * Real.pi * L * (((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L)) ^ ((p + 1) / 2)

/-- `a₀(φ) = (φ̂(n))_{n ∈ 𝓘_N} ∈ E_N`. -/
def toGalE (L N : ℝ) (c : ℤ → ℂ) : GalE L N := (galEquiv L N).symm (Periodic.toGal L N c)

private lemma gal_inner_eq_sum (L N : ℝ) (a b : GalE L N) :
    ⟪a, b⟫_ℝ = ∑ k : ↥(Periodic.modes L N),
      ((galEquiv L N a k) * starRingEnd ℂ (galEquiv L N b k)).re := by
  classical
  rw [PiLp.inner_apply]
  simp only [galEquiv, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma gal_norm_sq_eq_sum (L N : ℝ) (a : GalE L N) :
    ‖a‖ ^ 2 = ∑ k : ↥(Periodic.modes L N), ‖galEquiv L N a k‖ ^ 2 := by
  simpa [galEquiv, EuclideanSpace.equiv] using EuclideanSpace.norm_sq_eq a

private lemma ofGalB_apply_sum (L N : ℝ) (a : Periodic.GalSpace L N) (x : ℝ) :
    Periodic.ofGalB L N a x = ∑ k, a k * Periodic.mode L k.1 x := by
  classical
  simp only [Periodic.ofGalB, Periodic.synthB, sum_apply, smul_apply, Periodic.modeB,
    BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_eq_mul]
  rw [← Finset.sum_coe_sort]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Periodic.galExt, dite_eq_left k.property]

private noncomputable def galEvalCLM (L N x : ℝ) :
    Periodic.GalSpace L N →L[ℝ] ℂ :=
  ∑ k : ↥(Periodic.modes L N), Periodic.mode L k.1 x • ContinuousLinearMap.proj k

private lemma galEvalCLM_apply (L N : ℝ) (a : Periodic.GalSpace L N) (x : ℝ) :
    galEvalCLM L N x a = Periodic.ofGalB L N a x := by
  simp only [galEvalCLM, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [ofGalB_apply_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private lemma continuous_galEvalCLM (L N : ℝ) : Continuous (galEvalCLM L N) := by
  change Continuous (fun x ↦ ∑ k : ↥(Periodic.modes L N),
    Periodic.mode L k.1 x • ContinuousLinearMap.proj k)
  exact continuous_finsetSum _ fun k hk ↦ (Periodic.mode L k.1).continuous.smul continuous_const

private lemma continuous_galEval (L N : ℝ) :
    Continuous (fun q : Periodic.GalSpace L N × ℝ ↦ Periodic.ofGalB L N q.1 q.2) := by
  have h : (fun q : Periodic.GalSpace L N × ℝ ↦ Periodic.ofGalB L N q.1 q.2) =
      fun q ↦ galEvalCLM L N q.2 q.1 := by
    funext q
    exact (galEvalCLM_apply L N q.1 q.2).symm
  rw [h]
  exact ((continuous_galEvalCLM L N).comp continuous_snd).clm_apply continuous_fst

private noncomputable def galPotentialIntegrandD (p L N : ℝ)
    (a : Periodic.GalSpace L N) (x : ℝ) : Periodic.GalSpace L N →L[ℝ] ℝ :=
  (innerSL ℝ (nlsNonlin p (Periodic.ofGalB L N a x))).comp (galEvalCLM L N x)

private lemma continuous_galPotentialIntegrandD (p : ℝ) (hp : 1 < p) (L N : ℝ) :
    Continuous (galPotentialIntegrandD p L N).uncurry := by
  exact ((innerSL ℝ).continuous.comp ((continuous_nlsNonlin p hp.le).comp
    (continuous_galEval L N))).clm_comp ((continuous_galEvalCLM L N).comp continuous_snd)

private noncomputable def galPotentialD (p L N : ℝ) (a : Periodic.GalSpace L N) :
    Periodic.GalSpace L N →L[ℝ] ℝ :=
  ∫ x in (0 : ℝ)..2 * Real.pi * L, galPotentialIntegrandD p L N a x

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
  · filter_upwards [] with x hx
    intro b hb
    exact hC (b, x) ⟨Metric.ball_subset_closedBall hb, Set.uIoc_subset_uIcc hx⟩
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall fun x _ b _ ↦ hderiv b x

private lemma hasFDerivAt_potentialDensity (p : ℝ) (hp : 1 < p) (z : ℂ) :
    HasFDerivAt (fun w : ℂ ↦ 1 / (p + 1) * ‖w‖ ^ (p + 1))
      (innerSL ℝ (nlsNonlin p z)) z := by
  have h := ((contDiff_potential p hp).1.differentiable (by norm_num) z).hasFDerivAt
  have hfun : (fun w : ℂ ↦ 1 / (p + 1) * ‖w‖ ^ (p + 1)) =
      fun w ↦ ‖w‖ ^ (p + 1) / (p + 1) := by
    funext w
    ring
  rw [hfun]
  convert h using 1
  ext w
  rw [(contDiff_potential p hp).2 z w]
  simp only [innerSL_apply_apply, Complex.inner]
  ring_nf

private lemma hasFDerivAt_galEval (L N x : ℝ) (a : Periodic.GalSpace L N) :
    HasFDerivAt (fun b : Periodic.GalSpace L N ↦ Periodic.ofGalB L N b x)
      (galEvalCLM L N x) a := by
  have h : HasFDerivAt (galEvalCLM L N x) (galEvalCLM L N x) a :=
    (galEvalCLM L N x).hasFDerivAt
  convert h using 1
  funext b
  exact (galEvalCLM_apply L N b x).symm

private lemma hasFDerivAt_galPotential (p : ℝ) (hp : 1 < p) (L N : ℝ)
    (a : Periodic.GalSpace L N) :
    HasFDerivAt (fun b : Periodic.GalSpace L N ↦
      gibbsPotential p L (Periodic.ofGalB L N b).toContinuousMap)
      (galPotentialD p L N a) a := by
  have hd := integral_hasFDerivAt_of_continuous
    (fun b x ↦ 1 / (p + 1) * ‖Periodic.ofGalB L N b x‖ ^ (p + 1))
    (galPotentialIntegrandD p L N) ?_ (continuous_galPotentialIntegrandD p hp L N)
    (fun b x ↦ (hasFDerivAt_potentialDensity p hp _).comp b
      (hasFDerivAt_galEval L N x b)) a 0 (2 * Real.pi * L)
  · change HasFDerivAt (fun b ↦ 1 / (p + 1) *
      ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖Periodic.ofGalB L N b x‖ ^ (p + 1)) _ a
    simpa only [galPotentialD, intervalIntegral.integral_const_mul] using hd
  · exact continuous_const.mul ((continuous_galEval L N).norm.rpow_const
      (fun _ ↦ Or.inr (by linarith : 0 ≤ p + 1)))

private noncomputable def galPostcomposeCLM (L N x : ℝ) :
    (ℂ →L[ℝ] ℝ) →L[ℝ] (Periodic.GalSpace L N →L[ℝ] ℝ) :=
  (ContinuousLinearMap.apply ℝ (Periodic.GalSpace L N →L[ℝ] ℝ)
    (galEvalCLM L N x)).comp (ContinuousLinearMap.compL ℝ (Periodic.GalSpace L N) ℂ ℝ)

private noncomputable def galPostcomposeD2CLM (L N x : ℝ) :
    (Periodic.GalSpace L N →L[ℝ] (ℂ →L[ℝ] ℝ)) →L[ℝ]
      (Periodic.GalSpace L N →L[ℝ] (Periodic.GalSpace L N →L[ℝ] ℝ)) :=
  ContinuousLinearMap.compL ℝ (Periodic.GalSpace L N) (ℂ →L[ℝ] ℝ)
    (Periodic.GalSpace L N →L[ℝ] ℝ) (galPostcomposeCLM L N x)

private noncomputable def galPotentialIntegrandD2 (p L N : ℝ)
    (a : Periodic.GalSpace L N) (x : ℝ) :
    Periodic.GalSpace L N →L[ℝ] (Periodic.GalSpace L N →L[ℝ] ℝ) :=
  galPostcomposeD2CLM L N x
    (((innerSL ℝ).comp (fderiv ℝ (nlsNonlin p) (Periodic.ofGalB L N a x))).comp
      (galEvalCLM L N x))

private lemma continuous_galPotentialIntegrandD2 (p : ℝ) (hp : 1 < p) (L N : ℝ) :
    Continuous (galPotentialIntegrandD2 p L N).uncurry := by
  have hF : Continuous fun q : Periodic.GalSpace L N × ℝ ↦
      fderiv ℝ (nlsNonlin p) (Periodic.ofGalB L N q.1 q.2) :=
    ((contDiff_nlsNonlin_of_one_lt p hp).continuous_fderiv one_ne_zero).comp
      (continuous_galEval L N)
  apply continuous_clm_apply.mpr
  intro c
  apply continuous_clm_apply.mpr
  intro b
  have hEval : Continuous fun q : Periodic.GalSpace L N × ℝ ↦
      galEvalCLM L N q.2 b :=
    ((continuous_galEvalCLM L N).comp continuous_snd).clm_apply continuous_const
  have hDir : Continuous fun q : Periodic.GalSpace L N × ℝ ↦
      fderiv ℝ (nlsNonlin p) (Periodic.ofGalB L N q.1 q.2) (galEvalCLM L N q.2 c) :=
    hF.clm_apply (((continuous_galEvalCLM L N).comp continuous_snd).clm_apply continuous_const)
  change Continuous (fun q : Periodic.GalSpace L N × ℝ ↦
    inner ℝ (fderiv ℝ (nlsNonlin p) (Periodic.ofGalB L N q.1 q.2)
      (galEvalCLM L N q.2 c)) (galEvalCLM L N q.2 b))
  exact continuous_inner.comp (hDir.prodMk hEval)

private lemma hasFDerivAt_galPotentialIntegrandD (p : ℝ) (hp : 1 < p) (L N : ℝ)
    (a : Periodic.GalSpace L N) (x : ℝ) :
    HasFDerivAt (fun b ↦ galPotentialIntegrandD p L N b x)
      (galPotentialIntegrandD2 p L N a x) a := by
  have hN := ((contDiff_nlsNonlin_of_one_lt p hp).differentiable one_ne_zero
    (Periodic.ofGalB L N a x)).hasFDerivAt
  have he := hasFDerivAt_galEval L N x a
  have h₁ := hN.comp a he
  have h₂ := (innerSL ℝ).hasFDerivAt.comp a h₁
  have h₃ := (galPostcomposeCLM L N x).hasFDerivAt.comp a h₂
  convert h₃ using 1
  · ext b c
    simp only [galPotentialIntegrandD, galPostcomposeCLM,
      ContinuousLinearMap.coe_comp, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.apply_apply, Function.comp_apply]
  · ext b c
    simp [galPotentialIntegrandD2, galPostcomposeD2CLM,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply]

private noncomputable def galPotentialD2 (p L N : ℝ) (a : Periodic.GalSpace L N) :
    Periodic.GalSpace L N →L[ℝ] (Periodic.GalSpace L N →L[ℝ] ℝ) :=
  ∫ x in (0 : ℝ)..2 * Real.pi * L, galPotentialIntegrandD2 p L N a x

private lemma hasFDerivAt_galPotentialD (p : ℝ) (hp : 1 < p) (L N : ℝ)
    (a : Periodic.GalSpace L N) :
    HasFDerivAt (galPotentialD p L N) (galPotentialD2 p L N a) a := by
  have h := integral_hasFDerivAt_of_continuous
    (galPotentialIntegrandD p L N) (galPotentialIntegrandD2 p L N)
    (continuous_galPotentialIntegrandD p hp L N)
    (continuous_galPotentialIntegrandD2 p hp L N)
    (fun a x ↦ hasFDerivAt_galPotentialIntegrandD p hp L N a x) a
    0 (2 * Real.pi * L)
  exact h

private lemma continuous_galPotentialD2 (p : ℝ) (hp : 1 < p) (L N : ℝ) :
    Continuous (galPotentialD2 p L N) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_galPotentialIntegrandD2 p hp L N) _ _

private lemma contDiff_galPotentialD (p : ℝ) (hp : 1 < p) (L N : ℝ) :
    ContDiff ℝ 1 (galPotentialD p L N) := by
  have hderiv : fderiv ℝ (galPotentialD p L N) = galPotentialD2 p L N :=
    funext fun a ↦ (hasFDerivAt_galPotentialD p hp L N a).fderiv
  apply contDiff_one_iff_fderiv.mpr
  constructor
  · intro a
    exact (hasFDerivAt_galPotentialD p hp L N a).differentiableAt
  · rw [hderiv]
    exact continuous_galPotentialD2 p hp L N

private lemma contDiff_gibbsPotential_galSpace (p : ℝ) (hp : 1 < p) (L N : ℝ) :
    ContDiff ℝ 2 (fun a : Periodic.GalSpace L N ↦
      gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap) := by
  have hderiv : ∀ a, HasFDerivAt
      (fun b : Periodic.GalSpace L N ↦
        gibbsPotential p L (Periodic.ofGalB L N b).toContinuousMap)
      (galPotentialD p L N a) a :=
    fun a ↦ hasFDerivAt_galPotential p hp L N a
  have hfd : fderiv ℝ (fun a : Periodic.GalSpace L N ↦
      gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap) = galPotentialD p L N :=
    funext fun a ↦ (hderiv a).fderiv
  have hC1 : ContDiff ℝ 1 (fun a : Periodic.GalSpace L N ↦
      gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap) := by
    apply contDiff_one_iff_fderiv.mpr
    constructor
    · intro a
      exact (hderiv a).differentiableAt
    · rw [hfd]
      exact (contDiff_galPotentialD p hp L N).continuous
  change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) _
  rw [contDiff_succ_iff_fderiv]
  refine ⟨hC1.differentiable (by norm_num), ?_, ?_⟩
  · intro hn
    norm_num at hn
  · rw [hfd]
    exact contDiff_galPotentialD p hp L N

private lemma galCoeff_pairing (L N : ℝ) (b : Periodic.GalSpace L N) (f : ℝ → ℂ)
    (hf : Continuous f) :
    (∑ k, starRingEnd ℂ (b k) * Periodic.coeff L k.1 f) =
      ∫ x in (0 : ℝ)..2 * Real.pi * L, f x * starRingEnd ℂ (Periodic.ofGalB L N b x) := by
  classical
  calc
    _ = ∑ k : ↥(Periodic.modes L N), ∫ x in (0 : ℝ)..2 * Real.pi * L,
        starRingEnd ℂ (b k) * (f x * starRingEnd ℂ (Periodic.mode L k.1 x)) := by
      simp only [Periodic.coeff, intervalIntegral.integral_const_mul]
    _ = ∫ x in (0 : ℝ)..2 * Real.pi * L, ∑ k : ↥(Periodic.modes L N),
        starRingEnd ℂ (b k) * (f x * starRingEnd ℂ (Periodic.mode L k.1 x)) := by
      symm
      apply intervalIntegral.integral_finsetSum
      intro k hk
      exact (continuous_const.mul (hf.mul
        (Complex.continuous_conj.comp (Periodic.mode L k.1).continuous))).intervalIntegrable _ _
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro x hx
      dsimp only
      rw [ofGalB_apply_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      rw [map_mul]
      ring

private lemma galPotentialD_apply (p : ℝ) (hp : 1 < p) (L N : ℝ)
    (a b : Periodic.GalSpace L N) :
    galPotentialD p L N a b =
      (∑ k, starRingEnd ℂ (Periodic.coeff L k.1
        (fun x ↦ nlsNonlin p (Periodic.ofGalB L N a x))) * b k).re := by
  have hf : Continuous (fun x ↦ nlsNonlin p (Periodic.ofGalB L N a x)) :=
    (continuous_nlsNonlin p hp.le).comp (Periodic.ofGalB L N a).continuous
  have hi : IntervalIntegrable
      (fun x ↦ nlsNonlin p (Periodic.ofGalB L N a x) *
        starRingEnd ℂ (Periodic.ofGalB L N b x)) volume 0 (2 * Real.pi * L) :=
    (hf.mul (Complex.continuous_conj.comp
      (Periodic.ofGalB L N b).continuous)).intervalIntegrable _ _
  have hD : IntervalIntegrable (galPotentialIntegrandD p L N a) volume 0
      (2 * Real.pi * L) :=
    ((continuous_galPotentialIntegrandD p hp L N).comp
      (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  rw [galPotentialD, ContinuousLinearMap.intervalIntegral_apply hD]
  calc
    _ = ∫ x in (0 : ℝ)..2 * Real.pi * L,
        (nlsNonlin p (Periodic.ofGalB L N a x) *
          starRingEnd ℂ (Periodic.ofGalB L N b x)).re := by
      apply intervalIntegral.integral_congr
      intro x hx
      change (innerSL ℝ (nlsNonlin p (Periodic.ofGalB L N a x))).comp
        (galEvalCLM L N x) b = _
      rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, galEvalCLM_apply]
      rw [real_inner_comm, Complex.inner]
    _ = (∫ x in (0 : ℝ)..2 * Real.pi * L,
        nlsNonlin p (Periodic.ofGalB L N a x) *
          starRingEnd ℂ (Periodic.ofGalB L N b x)).re := Complex.reCLM.intervalIntegral_comp_comm hi
    _ = (∑ k, starRingEnd ℂ (b k) * Periodic.coeff L k.1
        (fun x ↦ nlsNonlin p (Periodic.ofGalB L N a x))).re :=
      congrArg Complex.re (galCoeff_pairing L N b _ hf).symm
    _ = _ := by
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring

private noncomputable def galEquivR (L N : ℝ) :
    GalE L N →L[ℝ] Periodic.GalSpace L N :=
  (((galEquiv L N).toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv)

private lemma galEquivR_apply (L N : ℝ) (a : GalE L N) :
    galEquivR L N a = galEquiv L N a := rfl

private noncomputable def galQuadraticD (L N : ℝ) (a : GalE L N) :
    GalE L N →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ∑ k : ↥(Periodic.modes L N),
    (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) •
      ((2 : ℕ) • (innerSL ℝ (a k)).comp
        ((ContinuousLinearMap.proj k).comp (galEquivR L N)))

private lemma hasFDerivAt_galQuadratic (L N : ℝ) (a : GalE L N) :
    HasFDerivAt (fun b : GalE L N ↦
      1 / 2 * ∑ k, (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖b k‖ ^ 2)
      (galQuadraticD L N a) a := by
  unfold galQuadraticD
  apply HasFDerivAt.const_mul
  apply HasFDerivAt.fun_sum
  intro k hk
  have hproj : HasFDerivAt (fun b : GalE L N ↦ b k)
      ((ContinuousLinearMap.proj k).comp (galEquivR L N)) a := by
    convert ((ContinuousLinearMap.proj k).comp (galEquivR L N)).hasFDerivAt using 1; rfl
  exact hproj.norm_sq.const_mul (jp ((k.1 : ℝ) / L) ^ 2 : ℝ)

private lemma hasGradientAt_galPotE (p L N : ℝ) (hp : 1 < p) (hL : 0 < L)
    (a : GalE L N) :
    HasGradientAt (galPotE p L N)
      ((galEquiv L N).symm fun k ↦
        (jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * a k +
          Periodic.coeff L k.1 (fun x ↦
            nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x))) a := by
  have _hL := hL
  have hq := hasFDerivAt_galQuadratic L N a
  have hpCoord := hasFDerivAt_galPotential p hp L N (galEquiv L N a)
  have he : HasFDerivAt (galEquivR L N) (galEquivR L N) a :=
    (galEquivR L N).hasFDerivAt
  have hpot₀ := hpCoord.comp a he
  have hpot : HasFDerivAt
      (fun b : GalE L N ↦ gibbsPotential p L
        (Periodic.ofGalB L N (galEquiv L N b)).toContinuousMap)
      ((galPotentialD p L N (galEquiv L N a)).comp (galEquivR L N)) a := by
    convert hpot₀ using 1
    all_goals rfl
  have hfunc : galPotE p L N =
      (fun b : GalE L N ↦ 1 / 2 * ∑ k,
        (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖b k‖ ^ 2) +
      (fun b ↦ gibbsPotential p L
        (Periodic.ofGalB L N (galEquiv L N b)).toContinuousMap) := by
    funext b
    rfl
  have hsum : HasFDerivAt (galPotE p L N)
      (galQuadraticD L N a + (galPotentialD p L N (galEquiv L N a)).comp (galEquivR L N)) a := by
    rw [hfunc]
    exact hq.add hpot
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsum using 1
  ext b
  rw [InnerProductSpace.toDual_apply_apply, gal_inner_eq_sum]
  rw [add_apply, ContinuousLinearMap.comp_apply, galEquivR_apply]
  conv_rhs =>
    arg 2
    rw [galPotentialD_apply p hp L N (galEquiv L N a) (galEquiv L N b)]
  simp only [galEquiv, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply,
    PiLp.continuousLinearEquiv_symm_apply]
  simp only [galQuadraticD, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, innerSL_apply_apply]
  simp only [Complex.re_sum]
  rw [galEquivR_apply, Finset.smul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show galEquiv L N b k = b k by rfl]
  rw [← Complex.ofReal_pow]
  simp only [Complex.inner, Complex.mul_re, Complex.add_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
  ring_nf

/-- Lemma S8.2(a): `∇U_N(a) = (λ_n a_n + (F(ǎ))^(n))_n`. -/
theorem gradient_galPotE (p L N : ℝ) (hp : 1 < p) (hL : 0 < L) (a : GalE L N) :
    gradient (galPotE p L N) a = (galEquiv L N).symm fun k ↦
      (jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * a k +
        Periodic.coeff L k.1 (fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x)) := by
  exact (hasGradientAt_galPotE p L N hp hL a).gradient

private lemma galPotential_nonneg_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) : 0 ≤ gibbsPotential p L φ := by
  unfold gibbsPotential
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity)
  intro x hx
  exact Real.rpow_nonneg (norm_nonneg _) _

private lemma jp_sq_ge_one_aux (x : ℝ) : 1 ≤ jp x ^ 2 := by
  rw [jp, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg x]

private lemma jp_sq_le_one_add_sq_aux (x : ℝ) : jp x ^ 2 = 1 + x ^ 2 := by
  rw [jp, Real.sq_sqrt (by positivity)]

private lemma mode_norm_aux (L : ℝ) (hL : 0 < L) (k : ℤ) (x : ℝ) :
    ‖Periodic.mode L k x‖ = (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) := by
  have hT : 0 < 2 * Real.pi * L := by positivity
  change ‖(((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)‖ = _
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hT _)]

private lemma gal_ofGalB_pointwise_bound_aux (L : ℝ) (hL : 0 < L) (N : ℝ)
    (a : GalE L N) (x : ℝ) :
    ‖Periodic.ofGalB L N (galEquiv L N a) x‖ ≤
      Real.sqrt (((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L)) * ‖a‖ := by
  let S := Periodic.modes L N
  let T := 2 * Real.pi * L
  have hT : 0 < T := by dsimp [T]; positivity
  have hd : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hnorm : ‖a‖ ^ 2 = ∑ k : ↥S, ‖galEquiv L N a k‖ ^ 2 := by
    rw [gal_norm_sq_eq_sum]
  have hcard : (∑ k : ↥S, (1 : ℝ) ^ 2) = Fintype.card (↥S) := by
    simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcs : (∑ k : ↥S, ‖galEquiv L N a k‖) ≤
      Real.sqrt (S.card : ℝ) * ‖a‖ := by
    calc
      (∑ k : ↥S, ‖galEquiv L N a k‖) ≤
          Real.sqrt (Fintype.card (↥S) : ℝ) *
            Real.sqrt (∑ k : ↥S, ‖galEquiv L N a k‖ ^ 2) := by
        have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (↥S))
          (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖galEquiv L N a k‖)
        rw [hcard] at h
        simpa only [one_mul] using h
      _ = Real.sqrt (S.card : ℝ) * ‖a‖ := by
        rw [Fintype.card_coe, ← hnorm, Real.sqrt_sq (norm_nonneg a)]
  have hsumEq :
      ∑ k : ↥S, ‖galEquiv L N a k * Periodic.mode L k.1 x‖ =
        T ^ (-(1 / 2 : ℝ)) * ∑ k : ↥S, ‖galEquiv L N a k‖ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [norm_mul, mode_norm_aux L hL k.1 x]
    ring
  have hconst : T ^ (-(1 / 2 : ℝ)) * Real.sqrt (S.card : ℝ) =
      Real.sqrt ((S.card : ℝ) / T) := by
    calc
      T ^ (-(1 / 2 : ℝ)) * Real.sqrt (S.card : ℝ) =
          Real.sqrt (S.card : ℝ) / Real.sqrt T := by
        rw [Real.rpow_neg hT.le, ← Real.sqrt_eq_rpow]
        simp [div_eq_mul_inv, mul_comm]
      _ = Real.sqrt ((S.card : ℝ) / T) := (Real.sqrt_div hd T).symm
  calc
    ‖Periodic.ofGalB L N (galEquiv L N a) x‖ =
        ‖∑ k : ↥S, galEquiv L N a k * Periodic.mode L k.1 x‖ := by
          rw [ofGalB_apply_sum]
    _ ≤ ∑ k : ↥S, ‖galEquiv L N a k * Periodic.mode L k.1 x‖ := norm_sum_le _ _
    _ = T ^ (-(1 / 2 : ℝ)) * ∑ k : ↥S, ‖galEquiv L N a k‖ := hsumEq
    _ ≤ T ^ (-(1 / 2 : ℝ)) * (Real.sqrt (S.card : ℝ) * ‖a‖) :=
      mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hT.le _)
    _ = (T ^ (-(1 / 2 : ℝ)) * Real.sqrt (S.card : ℝ)) * ‖a‖ := by ring
    _ = Real.sqrt ((S.card : ℝ) / T) * ‖a‖ := by rw [hconst]

private lemma gal_coeff_sq_bessel_aux (L : ℝ) (hL : 0 < L) (N : ℝ)
    (f : ℝ → ℂ) (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi * L)) :
    (∑ k : ↥(Periodic.modes L N), ‖Periodic.coeff L k.1 f‖ ^ 2) ≤
      ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ 2 := by
  have hparse := Periodic.hasSum_norm_coeff_sq L hL f hf hper
  calc
    (∑ k : ↥(Periodic.modes L N), ‖Periodic.coeff L k.1 f‖ ^ 2) =
        ∑ k ∈ Periodic.modes L N, ‖Periodic.coeff L k f‖ ^ 2 :=
      Finset.sum_coe_sort (Periodic.modes L N)
        (fun k : ℤ ↦ ‖Periodic.coeff L k f‖ ^ 2)
    _ ≤
        ∑' k : ℤ, ‖Periodic.coeff L k f‖ ^ 2 :=
      hparse.summable.sum_le_tsum (Periodic.modes L N) fun _ _ ↦ sq_nonneg _
    _ = ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ 2 := hparse.tsum_eq

private noncomputable def galCoeffProjection (L N : ℝ) (f : ℝ → ℂ) : GalE L N :=
  (galEquiv L N).symm fun k : ↥(Periodic.modes L N) ↦ Periodic.coeff L k.1 f

private lemma galCoeffProjection_norm_le (L : ℝ) (hL : 0 < L) (N : ℝ)
    (f : ℝ → ℂ) (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi * L))
    (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ x, ‖f x‖ ≤ M) :
    ‖galCoeffProjection L N f‖ ≤ Real.sqrt (2 * Real.pi * L) * M := by
  have hcoord : galEquiv L N (galCoeffProjection L N f) =
      fun k : ↥(Periodic.modes L N) ↦ Periodic.coeff L k.1 f :=
    (galEquiv L N).apply_symm_apply _
  have hnorm : ‖galCoeffProjection L N f‖ ^ 2 =
      ∑ k : ↥(Periodic.modes L N), ‖Periodic.coeff L k.1 f‖ ^ 2 := by
    rw [gal_norm_sq_eq_sum, hcoord]
  have hcoeff := gal_coeff_sq_bessel_aux L hL N f hf hper
  have hT : 0 < 2 * Real.pi * L := by positivity
  have hInt : (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖f x‖ ^ 2) ≤
      (2 * Real.pi * L) * M ^ 2 := by
    have hmono := intervalIntegral.integral_mono (by positivity)
      ((hf.norm.pow 2).intervalIntegrable _ _)
      (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ M ^ 2)
        volume 0 (2 * Real.pi * L))
      (fun x ↦ by
        change ‖f x‖ ^ 2 ≤ M ^ 2
        simpa only [pow_two] using
          mul_self_le_mul_self (norm_nonneg (f x)) (hbound x))
    simpa only [Pi.pow_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hmono
  have hsq : ‖galCoeffProjection L N f‖ ^ 2 ≤ (2 * Real.pi * L) * M ^ 2 :=
    hnorm ▸ hcoeff.trans hInt
  calc
    ‖galCoeffProjection L N f‖ = Real.sqrt (‖galCoeffProjection L N f‖ ^ 2) :=
      (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((2 * Real.pi * L) * M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (2 * Real.pi * L) * M := by
      rw [Real.sqrt_mul hT.le, Real.sqrt_sq hM]

private noncomputable def galAlpha (L N : ℝ) : ℝ :=
  Real.sqrt (((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L))

private lemma galAlpha_nonneg_aux (L : ℝ) (_hL : 0 < L) (N : ℝ) :
    0 ≤ galAlpha L N := Real.sqrt_nonneg _

private lemma galAlpha_rpow_aux (L : ℝ) (hL : 0 < L) (N p : ℝ) :
    galAlpha L N ^ p = (((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L)) ^ (p / 2) := by
  let x := ((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  calc
    galAlpha L N ^ p = (x ^ (1 / 2 : ℝ)) ^ p := by
      rw [galAlpha, Real.sqrt_eq_rpow]
    _ = x ^ ((1 / 2 : ℝ) * p) := (Real.rpow_mul hx _ _).symm
    _ = x ^ (p / 2) := by congr 1; ring

private noncomputable def galDiagonalPart (L N : ℝ) (a : GalE L N) : GalE L N :=
  (galEquiv L N).symm fun k : ↥(Periodic.modes L N) ↦
    (jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * galEquiv L N a k

private lemma jp_sq_modes_le_aux (L N : ℝ) (hL : 0 < L) (hN : 0 < N)
    (k : ↥(Periodic.modes L N)) :
    jp ((k.1 : ℝ) / L) ^ 2 ≤ 1 + N ^ 2 := by
  rw [jp_sq_le_one_add_sq_aux]
  have hk := (Periodic.mem_modes L N hL k.1).1 k.2
  have hk' := abs_lt.mp hk
  nlinarith [sq_nonneg (N - (k.1 : ℝ) / L),
    sq_nonneg (N + (k.1 : ℝ) / L)]

private lemma galDiagonalPart_norm_le (L N : ℝ) (hL : 0 < L) (hN : 0 < N)
    (a : GalE L N) :
    ‖galDiagonalPart L N a‖ ≤ (1 + N ^ 2) * ‖a‖ := by
  have hcoord : galEquiv L N (galDiagonalPart L N a) =
      fun k : ↥(Periodic.modes L N) ↦
        (jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * galEquiv L N a k :=
    (galEquiv L N).apply_symm_apply _
  have hnorm := gal_norm_sq_eq_sum L N (galDiagonalPart L N a)
  rw [hcoord] at hnorm
  have hbase : ∀ k : ↥(Periodic.modes L N),
      ‖(jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * galEquiv L N a k‖ ≤
        (1 + N ^ 2) * ‖galEquiv L N a k‖ := by
    intro k
    rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_right (jp_sq_modes_le_aux L N hL hN k)
      (norm_nonneg _)
  have hsum : (∑ k : ↥(Periodic.modes L N),
      ‖(jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * galEquiv L N a k‖ ^ 2) ≤
      (1 + N ^ 2) ^ 2 * ‖a‖ ^ 2 := by
    calc
      _ ≤ ∑ k : ↥(Periodic.modes L N),
          ((1 + N ^ 2) * ‖galEquiv L N a k‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        simpa only [pow_two] using
          mul_self_le_mul_self (norm_nonneg _) (hbase k)
      _ = _ := by
        simp only [mul_pow]
        rw [← Finset.mul_sum, gal_norm_sq_eq_sum]
  have hsq : ‖galDiagonalPart L N a‖ ^ 2 ≤ (1 + N ^ 2) ^ 2 * ‖a‖ ^ 2 := by
    rw [gal_norm_sq_eq_sum L N (galDiagonalPart L N a), hcoord]
    exact hsum
  have hC : 0 ≤ 1 + N ^ 2 := by positivity
  have hA : 0 ≤ ‖a‖ := norm_nonneg _
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC hA)).1 (by
    nlinarith [hsq])

private lemma coeff_sub_aux (L : ℝ) (k : ℤ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    Periodic.coeff L k (f - g) = Periodic.coeff L k f - Periodic.coeff L k g := by
  unfold Periodic.coeff
  have hfun : (fun x : ℝ ↦ (f - g) x * starRingEnd ℂ (Periodic.mode L k x)) =
      fun x ↦ f x * starRingEnd ℂ (Periodic.mode L k x) -
        g x * starRingEnd ℂ (Periodic.mode L k x) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [hfun, intervalIntegral.integral_sub]
  · exact (hf.mul (Complex.continuous_conj.comp (Periodic.mode L k).continuous)).intervalIntegrable
      0 (2 * Real.pi * L)
  · exact (hg.mul (Complex.continuous_conj.comp (Periodic.mode L k).continuous)).intervalIntegrable
      0 (2 * Real.pi * L)

private lemma galCoeffProjection_sub (L N : ℝ) (f g : ℝ → ℂ)
    (hf : Continuous f) (hg : Continuous g) :
    galCoeffProjection L N (f - g) = galCoeffProjection L N f - galCoeffProjection L N g := by
  apply (galEquiv L N).injective
  simp only [galCoeffProjection, ContinuousLinearEquiv.map_sub,
    ContinuousLinearEquiv.apply_symm_apply]
  funext k
  exact coeff_sub_aux L k.1 f g hf hg

private lemma galDiagonalPart_sub (L N : ℝ) (a b : GalE L N) :
    galDiagonalPart L N (a - b) = galDiagonalPart L N a - galDiagonalPart L N b := by
  apply (galEquiv L N).injective
  simp only [galDiagonalPart, ContinuousLinearEquiv.apply_symm_apply, map_sub]
  funext k
  simp only [Pi.sub_apply]
  ring

private lemma galGradient_parts (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a : GalE L N) :
    gradient (galPotE p L N) a = galDiagonalPart L N a + galCoeffProjection L N
      (fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x)) := by
  rw [gradient_galPotE p L N hp hL a]
  dsimp [galDiagonalPart, galCoeffProjection]
  exact map_add ((galEquiv L N).symm) _ _

private lemma gal_ofGalB_sub_bound_aux (L : ℝ) (hL : 0 < L) (N : ℝ)
    (a b : GalE L N) (x : ℝ) :
    ‖Periodic.ofGalB L N (galEquiv L N a) x -
      Periodic.ofGalB L N (galEquiv L N b) x‖ ≤ galAlpha L N * ‖a - b‖ := by
  have heq : Periodic.ofGalB L N (galEquiv L N (a - b)) x =
      Periodic.ofGalB L N (galEquiv L N a) x - Periodic.ofGalB L N (galEquiv L N b) x := by
    rw [ofGalB_apply_sum, ofGalB_apply_sum, ofGalB_apply_sum]
    rw [map_sub]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Pi.sub_apply]
    rw [sub_mul]
  rw [← heq]
  simpa only [galAlpha] using gal_ofGalB_pointwise_bound_aux L hL N (a - b) x

private lemma gal_nonlinear_diff_norm_le (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a b : GalE L N) :
    ‖galCoeffProjection L N
      (fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x) -
        nlsNonlin p (Periodic.ofGalB L N (galEquiv L N b) x))‖ ≤
      Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p *
        max ‖a‖ ‖b‖ ^ (p - 1) * ‖a - b‖ := by
  let f : ℝ → ℂ := fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x) -
    nlsNonlin p (Periodic.ofGalB L N (galEquiv L N b) x)
  let A := max ‖a‖ ‖b‖
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hα : 0 ≤ galAlpha L N := galAlpha_nonneg_aux L hL N
  have hp0 : 0 ≤ p - 1 := by linarith
  have hf : Continuous f := by
    dsimp [f]
    exact ((continuous_nlsNonlin p hp.le).comp
      (Periodic.ofGalB L N (galEquiv L N a)).continuous).sub
        ((continuous_nlsNonlin p hp.le).comp
          (Periodic.ofGalB L N (galEquiv L N b)).continuous)
  have hψa : Function.Periodic (Periodic.ofGalB L N (galEquiv L N a))
      (2 * Real.pi * L) := by
    change Function.Periodic
      (Periodic.synthB L (Periodic.modes L N) (Periodic.galExt L N (galEquiv L N a))) _
    exact Periodic.periodic_synthB L hL (Periodic.modes L N)
      (Periodic.galExt L N (galEquiv L N a))
  have hψb : Function.Periodic (Periodic.ofGalB L N (galEquiv L N b))
      (2 * Real.pi * L) := by
    change Function.Periodic
      (Periodic.synthB L (Periodic.modes L N) (Periodic.galExt L N (galEquiv L N b))) _
    exact Periodic.periodic_synthB L hL (Periodic.modes L N)
      (Periodic.galExt L N (galEquiv L N b))
  have hper : Function.Periodic f (2 * Real.pi * L) := by
    intro x
    dsimp [f]
    rw [hψa x, hψb x]
  have hpoint (x : ℝ) : ‖f x‖ ≤ p * (galAlpha L N * A) ^ (p - 1) *
      (galAlpha L N * ‖a - b‖) := by
    dsimp [f, A]
    have hmax : max
        ‖Periodic.ofGalB L N (galEquiv L N a) x‖
          ‖Periodic.ofGalB L N (galEquiv L N b) x‖ ≤ galAlpha L N * max ‖a‖ ‖b‖ := by
      refine max_le ?_ ?_
      · exact (gal_ofGalB_pointwise_bound_aux L hL N a x).trans
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hα)
      · exact (gal_ofGalB_pointwise_bound_aux L hL N b x).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hα)
    have hdiff := gal_ofGalB_sub_bound_aux L hL N a b x
    have hnls := norm_nlsNonlin_sub_le_max p hp
      (Periodic.ofGalB L N (galEquiv L N a) x)
      (Periodic.ofGalB L N (galEquiv L N b) x)
    have hmax0 : 0 ≤ max
        ‖Periodic.ofGalB L N (galEquiv L N a) x‖
          ‖Periodic.ofGalB L N (galEquiv L N b) x‖ :=
      le_trans (norm_nonneg _) (le_max_left _ _)
    have hrpow := Real.rpow_le_rpow hmax0 hmax hp0
    have hp0' : 0 ≤ p := by linarith
    have hcoef : p * max
        ‖Periodic.ofGalB L N (galEquiv L N a) x‖
          ‖Periodic.ofGalB L N (galEquiv L N b) x‖ ^ (p - 1) ≤
        p * (galAlpha L N * max ‖a‖ ‖b‖) ^ (p - 1) :=
      mul_le_mul_of_nonneg_left hrpow hp0'
    exact hnls.trans (mul_le_mul hcoef hdiff (norm_nonneg _) (by positivity))
  have hM : 0 ≤ p * (galAlpha L N * A) ^ (p - 1) *
      (galAlpha L N * ‖a - b‖) := by positivity
  have hproj := galCoeffProjection_norm_le L hL N f hf hper _ hM hpoint
  have hpow : (galAlpha L N * A) ^ (p - 1) *
      (galAlpha L N * ‖a - b‖) = galAlpha L N ^ p * A ^ (p - 1) * ‖a - b‖ := by
    rw [Real.mul_rpow hα hA]
    have hpowα : galAlpha L N ^ (p - 1) * galAlpha L N = galAlpha L N ^ p := by
      calc
        galAlpha L N ^ (p - 1) * galAlpha L N =
            galAlpha L N ^ (p - 1) * galAlpha L N ^ 1 := by rw [Real.rpow_one]
        _ = galAlpha L N ^ ((p - 1) + 1) :=
          (Real.rpow_add_of_nonneg hα hp0 (by norm_num)).symm
        _ = galAlpha L N ^ p := by congr 1; ring
    calc
      _ = (galAlpha L N ^ (p - 1) * galAlpha L N) *
          (A ^ (p - 1) * ‖a - b‖) := by ring
      _ = _ := by rw [hpowα]; ring
  calc
    ‖galCoeffProjection L N f‖ ≤ Real.sqrt (2 * Real.pi * L) *
        (p * (galAlpha L N * A) ^ (p - 1) * (galAlpha L N * ‖a - b‖)) := hproj
    _ = _ := by
      calc
        _ = Real.sqrt (2 * Real.pi * L) * p *
            ((galAlpha L N * A) ^ (p - 1) * (galAlpha L N * ‖a - b‖)) := by ring
        _ = Real.sqrt (2 * Real.pi * L) * p *
            (galAlpha L N ^ p * A ^ (p - 1) * ‖a - b‖) := by rw [hpow]
        _ = _ := by dsimp [A]; ring

private lemma gal_nonlinear_norm_le (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a : GalE L N) :
    ‖galCoeffProjection L N
      (fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x))‖ ≤
      Real.sqrt (2 * Real.pi * L) * galAlpha L N ^ p * ‖a‖ ^ p := by
  let ψ := Periodic.ofGalB L N (galEquiv L N a)
  let f : ℝ → ℂ := fun x ↦ nlsNonlin p (ψ x)
  have hα : 0 ≤ galAlpha L N := galAlpha_nonneg_aux L hL N
  have hnorm : 0 ≤ ‖a‖ := norm_nonneg _
  have hp0 : 0 ≤ p := by linarith
  have hpplus : 0 ≤ p + 1 := by linarith
  have hf : Continuous f := by
    dsimp [f, ψ]
    exact (continuous_nlsNonlin p hp.le).comp ψ.continuous
  have hψ : Function.Periodic ψ (2 * Real.pi * L) := by
    change Function.Periodic
      (Periodic.synthB L (Periodic.modes L N) (Periodic.galExt L N (galEquiv L N a))) _
    exact Periodic.periodic_synthB L hL (Periodic.modes L N)
      (Periodic.galExt L N (galEquiv L N a))
  have hper : Function.Periodic f (2 * Real.pi * L) := by
    intro x
    dsimp [f]
    rw [hψ x]
  have hbound (x : ℝ) : ‖f x‖ ≤ galAlpha L N ^ p * ‖a‖ ^ p := by
    dsimp [f, ψ]
    rw [norm_nlsNonlin p hp.le]
    calc
      ‖Periodic.ofGalB L N (galEquiv L N a) x‖ ^ p ≤
          (galAlpha L N * ‖a‖) ^ p :=
        Real.rpow_le_rpow (norm_nonneg _) (gal_ofGalB_pointwise_bound_aux L hL N a x) hp0
      _ = galAlpha L N ^ p * ‖a‖ ^ p := by rw [Real.mul_rpow hα hnorm]
  have hM : 0 ≤ galAlpha L N ^ p * ‖a‖ ^ p := by positivity
  have hproj := galCoeffProjection_norm_le L hL N f hf hper _ hM hbound
  simpa only [f, mul_assoc] using hproj

private lemma gal_potential_upper_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a : GalE L N) :
    gibbsPotential p L (Periodic.ofGalB L N (galEquiv L N a)).toContinuousMap ≤
      2 * Real.pi * L * galAlpha L N ^ (p + 1) * ‖a‖ ^ (p + 1) := by
  let ψ := Periodic.ofGalB L N (galEquiv L N a)
  let T := 2 * Real.pi * L
  let B := galAlpha L N * ‖a‖
  have hT : 0 < T := by dsimp [T]; positivity
  have hα : 0 ≤ galAlpha L N := galAlpha_nonneg_aux L hL N
  have hnorm : 0 ≤ ‖a‖ := norm_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hq : 0 ≤ p + 1 := by linarith
  have hcont : Continuous (fun x : ℝ ↦ ‖ψ x‖ ^ (p + 1)) := by
    exact (continuous_norm.comp ψ.continuous).rpow_const (fun _ ↦ Or.inr hq)
  have hpoint (x : ℝ) : ‖ψ x‖ ^ (p + 1) ≤ B ^ (p + 1) := by
    dsimp [B, ψ]
    exact Real.rpow_le_rpow (norm_nonneg _) (gal_ofGalB_pointwise_bound_aux L hL N a x) hq
  have hInt : (∫ x in (0 : ℝ)..T, ‖ψ x‖ ^ (p + 1)) ≤ T * B ^ (p + 1) := by
    calc
      _ ≤ ∫ _ in (0 : ℝ)..T, B ^ (p + 1) := by
        exact intervalIntegral.integral_mono hT.le (hcont.intervalIntegrable 0 T)
          intervalIntegrable_const (fun x ↦ hpoint x)
      _ = T * B ^ (p + 1) := by
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hI : 0 ≤ ∫ x in (0 : ℝ)..T, ‖ψ x‖ ^ (p + 1) :=
    intervalIntegral.integral_nonneg hT.le (fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hpden : 0 < p + 1 := by linarith
  have hcoef : 0 ≤ 1 / (p + 1) ∧ 1 / (p + 1) ≤ 1 := by
    constructor
    · positivity
    · exact (div_le_one hpden).2 (by linarith)
  have hpot : gibbsPotential p L ψ.toContinuousMap =
      1 / (p + 1) * ∫ x in (0 : ℝ)..T, ‖ψ x‖ ^ (p + 1) := by
    rfl
  rw [hpot]
  calc
    1 / (p + 1) * ∫ x in (0 : ℝ)..T, ‖ψ x‖ ^ (p + 1) ≤
        ∫ x in (0 : ℝ)..T, ‖ψ x‖ ^ (p + 1) := by nlinarith [hI, hcoef.2]
    _ ≤ T * B ^ (p + 1) := hInt
    _ = 2 * Real.pi * L * galAlpha L N ^ (p + 1) * ‖a‖ ^ (p + 1) := by
      dsimp [B, T]
      rw [Real.mul_rpow hα hnorm]
      ring

private lemma contDiff_galPotE_aux (p : ℝ) (hp : 1 < p) (L N : ℝ) :
    ContDiff ℝ 2 (galPotE p L N) := by
  have hquad : ContDiff ℝ 2 (fun a : GalE L N ↦
      (1 / 2 : ℝ) * ∑ k : ↥(Periodic.modes L N),
        (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2) := by
    apply contDiff_const.mul
    apply ContDiff.sum
    intro k hk
    exact contDiff_const.mul ((contDiff_norm_sq ℝ).comp
      ((contDiff_apply ℝ (F' := fun _ : ↥(Periodic.modes L N) ↦ ℂ) k).comp
        (galEquivR L N).contDiff))
  have hpot := (contDiff_gibbsPotential_galSpace p hp L N).comp
    (galEquivR L N).contDiff
  have hform : galPotE p L N =
      (fun a : GalE L N ↦ (1 / 2 : ℝ) * ∑ k : ↥(Periodic.modes L N),
        (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2) +
      fun a ↦ gibbsPotential p L
        (Periodic.ofGalB L N (galEquiv L N a)).toContinuousMap := by
    funext a
    rfl
  rw [hform]
  exact hquad.add hpot

private lemma galPotE_coercive_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a : GalE L N) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 ≤ galPotE p L N a := by
  rw [galPotE]
  have hsum : (∑ k : ↥(Periodic.modes L N), ‖a k‖ ^ 2) ≤
      ∑ k, (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro k hk
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (jp_sq_ge_one_aux _) (sq_nonneg (‖a k‖))
  have hnorm : ‖a‖ ^ 2 = ∑ k : ↥(Periodic.modes L N), ‖a k‖ ^ 2 := by
    rw [gal_norm_sq_eq_sum]
    simp only [galEquiv, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply]
  have hpot := galPotential_nonneg_aux p hp L hL
    (Periodic.ofGalB L N (galEquiv L N a)).toContinuousMap
  nlinarith

private lemma galA_bounds_aux (p L N : ℝ) (hp : 1 < p) (hL : 0 < L) :
    1 ≤ galA p L N ∧
      1 + N ^ 2 + Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p ≤ galA p L N ∧
      2 * Real.pi * L * galAlpha L N ^ (p + 1) ≤ galA p L N := by
  have hαp := galAlpha_rpow_aux L hL N p
  have hαp1 := galAlpha_rpow_aux L hL N (p + 1)
  have hT : 0 ≤ 2 * Real.pi * L := by positivity
  have hbase : 0 ≤ ((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L) := by
    positivity
  have hp0 : 0 ≤ p := by linarith
  have hpow : 0 ≤ (((Periodic.modes L N).card : ℝ) /
      (2 * Real.pi * L)) ^ (p / 2) := Real.rpow_nonneg hbase _
  have hpow1 : 0 ≤ (((Periodic.modes L N).card : ℝ) /
      (2 * Real.pi * L)) ^ ((p + 1) / 2) := Real.rpow_nonneg hbase _
  have hB1 : 0 ≤ (2 * Real.pi * L) ^ (1 / 2 : ℝ) * p *
      (((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L)) ^ (p / 2) :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hT _) hp0) hpow
  have hB2 : 0 ≤ (2 * Real.pi * L) *
      (((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L)) ^ ((p + 1) / 2) :=
    mul_nonneg hT hpow1
  constructor
  · unfold galA
    nlinarith [hB1, hB2, sq_nonneg N]
  constructor
  · unfold galA
    rw [galAlpha_rpow_aux L hL N p, Real.sqrt_eq_rpow]
    exact le_add_of_nonneg_right (by positivity)
  · unfold galA
    rw [galAlpha_rpow_aux L hL N (p + 1)]
    nlinarith [hB1, hB2, sq_nonneg N]

private lemma galPotential_abs_le_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a : GalE L N) :
    |gibbsPotential p L (Periodic.ofGalB L N (galEquiv L N a)).toContinuousMap| ≤
      2 * Real.pi * L * galAlpha L N ^ (p + 1) * ‖a‖ ^ (p + 1) := by
  have hnonneg := galPotential_nonneg_aux p hp L hL
    (Periodic.ofGalB L N (galEquiv L N a)).toContinuousMap
  rw [abs_of_nonneg hnonneg]
  exact gal_potential_upper_aux p hp L hL N a

private lemma galGradient_norm_le_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (hN : 0 < N) (a : GalE L N) :
    ‖gradient (galPotE p L N) a‖ ≤ galA p L N * (1 + ‖a‖) ^ p := by
  have hα : 0 ≤ galAlpha L N := galAlpha_nonneg_aux L hL N
  have hpowα : 0 ≤ galAlpha L N ^ p := by positivity
  have hpowx : 0 ≤ (1 + ‖a‖) ^ p := by positivity
  have hq : 0 ≤ p - 1 := by linarith
  have hx : 1 ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
  have hxp : ‖a‖ ≤ (1 + ‖a‖) ^ p := by
    calc
      ‖a‖ ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
      _ = (1 + ‖a‖) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (1 + ‖a‖) ^ p := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hnormp : ‖a‖ ^ p ≤ (1 + ‖a‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (by linarith) (by linarith)
  have hdiag := galDiagonalPart_norm_le L N hL hN a
  have hnonlin := gal_nonlinear_norm_le p hp L hL N a
  have hcoef : 1 + N ^ 2 + Real.sqrt (2 * Real.pi * L) * galAlpha L N ^ p ≤ galA p L N := by
    have hb := (galA_bounds_aux p L N hp hL).2.1
    have hfactor : Real.sqrt (2 * Real.pi * L) * galAlpha L N ^ p ≤
        Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p := by
      have hp1 : 1 ≤ p := by linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * Real.pi * L)) hpowα]
    nlinarith
  rw [galGradient_parts p hp L hL N a]
  calc
    ‖galDiagonalPart L N a + galCoeffProjection L N
        (fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x))‖ ≤
        ‖galDiagonalPart L N a‖ + ‖galCoeffProjection L N
          (fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x))‖ := norm_add_le _ _
    _ ≤ (1 + N ^ 2) * ‖a‖ +
        Real.sqrt (2 * Real.pi * L) * galAlpha L N ^ p * ‖a‖ ^ p :=
      add_le_add hdiag hnonlin
    _ ≤ galA p L N * (1 + ‖a‖) ^ p := by
      have hC0 : 0 ≤ 1 + N ^ 2 := by positivity
      have hC1 : 0 ≤ Real.sqrt (2 * Real.pi * L) * galAlpha L N ^ p := by positivity
      calc
        _ ≤ ((1 + N ^ 2) + Real.sqrt (2 * Real.pi * L) * galAlpha L N ^ p) *
            (1 + ‖a‖) ^ p := by
          calc
            _ ≤ (1 + N ^ 2) * (1 + ‖a‖) ^ p +
                Real.sqrt (2 * Real.pi * L) * galAlpha L N ^ p * (1 + ‖a‖) ^ p :=
              add_le_add (mul_le_mul_of_nonneg_left hxp hC0)
                (mul_le_mul_of_nonneg_left hnormp hC1)
            _ = _ := by ring
        _ ≤ galA p L N * (1 + ‖a‖) ^ p :=
          mul_le_mul_of_nonneg_right hcoef hpowx

private lemma galPotential_norm_sq_le_aux (L N : ℝ) (hL : 0 < L) (a : GalE L N) :
    (1 / 2 : ℝ) * ∑ k : ↥(Periodic.modes L N),
        (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2 ≤
      (1 + N ^ 2) * ‖a‖ ^ 2 := by
  have hmodeBound (k : ↥(Periodic.modes L N)) : jp ((k.1 : ℝ) / L) ^ 2 ≤ 1 + N ^ 2 := by
    rw [jp_sq_le_one_add_sq_aux]
    have hk := (Periodic.mem_modes L N hL k.1).1 k.2
    have hk' := abs_lt.mp hk
    nlinarith [sq_nonneg (N - (k.1 : ℝ) / L), sq_nonneg (N + (k.1 : ℝ) / L)]
  have hsum : (∑ k : ↥(Periodic.modes L N),
      (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2) ≤
      (1 + N ^ 2) * ‖a‖ ^ 2 := by
    calc
      _ ≤ ∑ k : ↥(Periodic.modes L N), (1 + N ^ 2) * ‖a k‖ ^ 2 :=
        Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hmodeBound k) (sq_nonneg (‖a k‖))
      _ = (1 + N ^ 2) * ‖a‖ ^ 2 := by
        have hnorm := gal_norm_sq_eq_sum L N a
        simp only [galEquiv, EuclideanSpace.equiv, PiLp.continuousLinearEquiv_apply] at hnorm
        rw [← Finset.mul_sum, hnorm]
  nlinarith

private lemma galPotential_growth_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a : GalE L N) :
    |galPotE p L N a| ≤ galA p L N * (1 + ‖a‖) ^ (p + 1) := by
  have hquad := galPotential_norm_sq_le_aux L N hL a
  have hV := galPotential_abs_le_aux p hp L hL N a
  have hpot := galPotential_nonneg_aux p hp L hL
    (Periodic.ofGalB L N (galEquiv L N a)).toContinuousMap
  have hAterms := galA_bounds_aux p L N hp hL
  have hq : 0 ≤ p + 1 := by linarith
  have hα : 0 ≤ galAlpha L N := galAlpha_nonneg_aux L hL N
  have hx : 1 ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
  have hnorm : ‖a‖ ≤ 1 + ‖a‖ := by linarith [norm_nonneg a]
  have hnormSq : ‖a‖ ^ 2 ≤ (1 + ‖a‖) ^ (p + 1) := by
    have h₂ : ‖a‖ ^ 2 ≤ (1 + ‖a‖) ^ 2 := by
      nlinarith [norm_nonneg a]
    have htwo : (↑(2 : ℕ) : ℝ) ≤ p + 1 := by norm_num; linarith [hp]
    have hmono : (1 + ‖a‖) ^ (↑(2 : ℕ) : ℝ) ≤ (1 + ‖a‖) ^ (p + 1) :=
      Real.rpow_le_rpow_of_exponent_le hx htwo
    have hmono' : (1 + ‖a‖) ^ 2 ≤ (1 + ‖a‖) ^ (p + 1) := by
      simpa only [Real.rpow_natCast] using hmono
    calc
      ‖a‖ ^ 2 ≤ (1 + ‖a‖) ^ 2 := h₂
      _ ≤ (1 + ‖a‖) ^ (p + 1) := hmono'
  have hnormPow : ‖a‖ ^ (p + 1) ≤ (1 + ‖a‖) ^ (p + 1) :=
    Real.rpow_le_rpow (norm_nonneg _) hnorm hq
  have hquad_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑ k : ↥(Periodic.modes L N),
      (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2 := by positivity
  rw [galPotE, abs_of_nonneg (add_nonneg hquad_nonneg hpot)]
  calc
    1 / 2 * ∑ k, (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2 +
        gibbsPotential p L (Periodic.ofGalB L N (galEquiv L N a)).toContinuousMap ≤
      (1 + N ^ 2) * ‖a‖ ^ 2 +
        2 * Real.pi * L * galAlpha L N ^ (p + 1) * ‖a‖ ^ (p + 1) :=
      add_le_add hquad (gal_potential_upper_aux p hp L hL N a)
    _ ≤ galA p L N * (1 + ‖a‖) ^ (p + 1) := by
      have hC0 : 0 ≤ 1 + N ^ 2 := by positivity
      have hC1 : 0 ≤ 2 * Real.pi * L * galAlpha L N ^ (p + 1) :=
        mul_nonneg (by positivity) (Real.rpow_nonneg hα _)
      calc
        _ ≤ ((1 + N ^ 2) + 2 * Real.pi * L * galAlpha L N ^ (p + 1)) *
            (1 + ‖a‖) ^ (p + 1) := by
          nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hnormSq),
            mul_nonneg hC1 (sub_nonneg.mpr hnormPow)]
        _ ≤ galA p L N * (1 + ‖a‖) ^ (p + 1) := by
          have hcoef : 1 + N ^ 2 + 2 * Real.pi * L * galAlpha L N ^ (p + 1) ≤
              galA p L N := by
            rw [galAlpha_rpow_aux L hL N (p + 1)]
            unfold galA
            have hbase : 0 ≤ ((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L) := by
              positivity
            have hfirst : 0 ≤ (2 * Real.pi * L) ^ (1 / 2 : ℝ) * p *
                (((Periodic.modes L N).card : ℝ) / (2 * Real.pi * L)) ^ (p / 2) := by
              positivity
            nlinarith
          exact mul_le_mul_of_nonneg_right hcoef (by positivity)

private lemma gal_ofGalB_sub_eq_aux (L : ℝ) (N : ℝ) (a b : GalE L N) (x : ℝ) :
    Periodic.ofGalB L N (galEquiv L N (a - b)) x =
      Periodic.ofGalB L N (galEquiv L N a) x -
        Periodic.ofGalB L N (galEquiv L N b) x := by
  rw [ofGalB_apply_sum, ofGalB_apply_sum, ofGalB_apply_sum, map_sub,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Pi.sub_apply]
  rw [sub_mul]

private lemma galCoeffProjection_inner_eq_integral_aux (L N : ℝ)
    (f : ℝ → ℂ) (hf : Continuous f) (b : GalE L N) :
    ⟪galCoeffProjection L N f, b⟫_ℝ =
      (∫ x in (0 : ℝ)..2 * Real.pi * L,
        f x * starRingEnd ℂ (Periodic.ofGalB L N (galEquiv L N b) x)).re := by
  have hcoord : galEquiv L N (galCoeffProjection L N f) =
      fun k : ↥(Periodic.modes L N) ↦ Periodic.coeff L k.1 f :=
    (galEquiv L N).apply_symm_apply _
  rw [gal_inner_eq_sum L N, hcoord]
  have hswap : (∑ k : ↥(Periodic.modes L N),
      Periodic.coeff L k.1 f * starRingEnd ℂ (galEquiv L N b k)) =
      ∑ k : ↥(Periodic.modes L N),
        starRingEnd ℂ (galEquiv L N b k) * Periodic.coeff L k.1 f := by
    apply Finset.sum_congr rfl
    intro k hk
    ring
  calc
    (∑ k : ↥(Periodic.modes L N),
        (Periodic.coeff L k.1 f * starRingEnd ℂ (galEquiv L N b k)).re) =
        (∑ k : ↥(Periodic.modes L N),
          Periodic.coeff L k.1 f * starRingEnd ℂ (galEquiv L N b k)).re := by
      rw [Complex.re_sum]
    _ = (∑ k : ↥(Periodic.modes L N),
        starRingEnd ℂ (galEquiv L N b k) * Periodic.coeff L k.1 f).re := congrArg Complex.re hswap
    _ = (∫ x in (0 : ℝ)..2 * Real.pi * L,
        f x * starRingEnd ℂ (Periodic.ofGalB L N (galEquiv L N b) x)).re :=
      congrArg Complex.re (galCoeff_pairing L N (galEquiv L N b) f hf)

private lemma galGradient_diff_le_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (hN : 0 < N) (a b : GalE L N) :
    ‖gradient (galPotE p L N) a - gradient (galPotE p L N) b‖ ≤
      galA p L N * (1 + ‖a‖ + ‖b‖) ^ (p - 1) * ‖a - b‖ := by
  let fa : ℝ → ℂ := fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x)
  let fb : ℝ → ℂ := fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N b) x)
  have hfa : Continuous fa := by
    dsimp [fa]
    exact (continuous_nlsNonlin p hp.le).comp
      (Periodic.ofGalB L N (galEquiv L N a)).continuous
  have hfb : Continuous fb := by
    dsimp [fb]
    exact (continuous_nlsNonlin p hp.le).comp
      (Periodic.ofGalB L N (galEquiv L N b)).continuous
  have hα : 0 ≤ galAlpha L N := galAlpha_nonneg_aux L hL N
  have hp0 : 0 ≤ p - 1 := by linarith
  have hA : 0 ≤ galA p L N := le_trans (by norm_num) (galA_bounds_aux p L N hp hL).1
  have hq : 0 ≤ (1 + ‖a‖ + ‖b‖) ^ (p - 1) := by positivity
  have hx : 1 ≤ 1 + ‖a‖ + ‖b‖ := by nlinarith [norm_nonneg a, norm_nonneg b]
  have hxp : 1 ≤ (1 + ‖a‖ + ‖b‖) ^ (p - 1) := Real.one_le_rpow hx hp0
  have hmax : max ‖a‖ ‖b‖ ≤ 1 + ‖a‖ + ‖b‖ := by
    refine max_le ?_ ?_ <;> linarith [norm_nonneg a, norm_nonneg b]
  have hmax0 : 0 ≤ max ‖a‖ ‖b‖ := le_trans (norm_nonneg a) (le_max_left _ _)
  have hmaxpow : max ‖a‖ ‖b‖ ^ (p - 1) ≤
      (1 + ‖a‖ + ‖b‖) ^ (p - 1) :=
    Real.rpow_le_rpow hmax0 hmax hp0
  have hdiag := galDiagonalPart_norm_le L N hL hN (a - b)
  have hnonlin := gal_nonlinear_diff_norm_le p hp L hL N a b
  have hcoef : 1 + N ^ 2 + Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p ≤
      galA p L N := (galA_bounds_aux p L N hp hL).2.1
  have hC1 : 0 ≤ Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p := by positivity
  have hgrad : gradient (galPotE p L N) a - gradient (galPotE p L N) b =
      galDiagonalPart L N (a - b) + galCoeffProjection L N (fa - fb) := by
    rw [galGradient_parts p hp L hL N a, galGradient_parts p hp L hL N b]
    calc
      _ = (galDiagonalPart L N a - galDiagonalPart L N b) +
          (galCoeffProjection L N fa - galCoeffProjection L N fb) := by abel
      _ = _ := by rw [galDiagonalPart_sub, ← galCoeffProjection_sub L N fa fb hfa hfb]
  rw [hgrad]
  calc
    ‖galDiagonalPart L N (a - b) + galCoeffProjection L N (fa - fb)‖ ≤
        ‖galDiagonalPart L N (a - b)‖ + ‖galCoeffProjection L N (fa - fb)‖ := norm_add_le _ _
    _ ≤ (1 + N ^ 2) * ‖a - b‖ + Real.sqrt (2 * Real.pi * L) * p *
        galAlpha L N ^ p * max ‖a‖ ‖b‖ ^ (p - 1) * ‖a - b‖ :=
      add_le_add hdiag hnonlin
    _ ≤ ((1 + N ^ 2) + Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p *
        (1 + ‖a‖ + ‖b‖) ^ (p - 1)) * ‖a - b‖ := by
      have hC0 : 0 ≤ 1 + N ^ 2 := by positivity
      calc
        _ ≤ (1 + N ^ 2) * ‖a - b‖ + (Real.sqrt (2 * Real.pi * L) * p *
            galAlpha L N ^ p * (1 + ‖a‖ + ‖b‖) ^ (p - 1)) * ‖a - b‖ :=
          add_le_add (le_refl ((1 + N ^ 2) * ‖a - b‖)) (by
            calc
              _ = (Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p *
                  max ‖a‖ ‖b‖ ^ (p - 1)) * ‖a - b‖ := by ring
              _ ≤ (Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p *
                  (1 + ‖a‖ + ‖b‖) ^ (p - 1)) * ‖a - b‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hmaxpow hC1) (norm_nonneg (a - b))
              _ = _ := by ring)
        _ = _ := by ring
    _ ≤ galA p L N * (1 + ‖a‖ + ‖b‖) ^ (p - 1) * ‖a - b‖ := by
      have hcoeff : 1 + N ^ 2 + Real.sqrt (2 * Real.pi * L) * p *
          galAlpha L N ^ p * (1 + ‖a‖ + ‖b‖) ^ (p - 1) ≤
          galA p L N * (1 + ‖a‖ + ‖b‖) ^ (p - 1) := by
        calc
          _ ≤ (1 + N ^ 2 + Real.sqrt (2 * Real.pi * L) * p * galAlpha L N ^ p) *
              (1 + ‖a‖ + ‖b‖) ^ (p - 1) := by
            nlinarith [mul_nonneg hC1 (sub_nonneg.mpr hxp)]
          _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hq
      exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

private lemma galDiagonal_inner_nonneg_aux (L N : ℝ) (a b : GalE L N) :
    0 ≤ ⟪galDiagonalPart L N (a - b), a - b⟫_ℝ := by
  let d := a - b
  have hcoord : galEquiv L N (galDiagonalPart L N d) =
      fun k : ↥(Periodic.modes L N) ↦
        (jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * galEquiv L N d k :=
    (galEquiv L N).apply_symm_apply _
  rw [gal_inner_eq_sum L N, hcoord]
  apply Finset.sum_nonneg
  intro k hk
  have hterm :
      (((jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * galEquiv L N d k) *
        starRingEnd ℂ (galEquiv L N d k)).re =
        jp ((k.1 : ℝ) / L) ^ 2 * ‖galEquiv L N d k‖ ^ 2 := by
    rw [mul_assoc, Complex.mul_conj]
    rw [Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hterm]
  positivity

private lemma galNonlinear_inner_nonneg_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a b : GalE L N) :
    0 ≤ ⟪galCoeffProjection L N
      (fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x) -
        nlsNonlin p (Periodic.ofGalB L N (galEquiv L N b) x)), a - b⟫_ℝ := by
  let ψa := Periodic.ofGalB L N (galEquiv L N a)
  let ψb := Periodic.ofGalB L N (galEquiv L N b)
  let f : ℝ → ℂ := fun x ↦ nlsNonlin p (ψa x) - nlsNonlin p (ψb x)
  have hf : Continuous f := by
    dsimp [f, ψa, ψb]
    exact ((continuous_nlsNonlin p hp.le).comp
      (Periodic.ofGalB L N (galEquiv L N a)).continuous).sub
      ((continuous_nlsNonlin p hp.le).comp
        (Periodic.ofGalB L N (galEquiv L N b)).continuous)
  have hpair := galCoeffProjection_inner_eq_integral_aux L N f hf (a - b)
  have hT : 0 ≤ 2 * Real.pi * L := by positivity
  have hpoint (x : ℝ) : 0 ≤
      (f x * starRingEnd ℂ (Periodic.ofGalB L N (galEquiv L N (a - b)) x)).re := by
    rw [gal_ofGalB_sub_eq_aux L N a b x]
    dsimp [f, ψa, ψb]
    have h := nlsNonlin_monotone p hp (ψa x) (ψb x)
    exact le_trans h.2 h.1
  have hi : IntervalIntegrable
      (fun x ↦ f x * starRingEnd ℂ (Periodic.ofGalB L N (galEquiv L N (a - b)) x))
      volume 0 (2 * Real.pi * L) :=
    (hf.mul (Complex.continuous_conj.comp
      (Periodic.ofGalB L N (galEquiv L N (a - b))).continuous)).intervalIntegrable _ _
  have hRe : (∫ x in (0 : ℝ)..2 * Real.pi * L,
      f x * starRingEnd ℂ (Periodic.ofGalB L N (galEquiv L N (a - b)) x)).re =
      ∫ x in (0 : ℝ)..2 * Real.pi * L,
        (f x * starRingEnd ℂ (Periodic.ofGalB L N (galEquiv L N (a - b)) x)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hi).symm
  rw [hpair]
  rw [hRe]
  exact intervalIntegral.integral_nonneg hT (fun x _ ↦ hpoint x)

private lemma galGradient_monotone_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (_hN : 0 < N) (a b : GalE L N) :
    0 ≤ ⟪gradient (galPotE p L N) a - gradient (galPotE p L N) b, a - b⟫_ℝ := by
  let fa : ℝ → ℂ := fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N a) x)
  let fb : ℝ → ℂ := fun x ↦ nlsNonlin p (Periodic.ofGalB L N (galEquiv L N b) x)
  have hfa : Continuous fa := by
    dsimp [fa]
    exact (continuous_nlsNonlin p hp.le).comp
      (Periodic.ofGalB L N (galEquiv L N a)).continuous
  have hfb : Continuous fb := by
    dsimp [fb]
    exact (continuous_nlsNonlin p hp.le).comp
      (Periodic.ofGalB L N (galEquiv L N b)).continuous
  have hgrad : gradient (galPotE p L N) a - gradient (galPotE p L N) b =
      galDiagonalPart L N (a - b) + galCoeffProjection L N (fa - fb) := by
    rw [galGradient_parts p hp L hL N a, galGradient_parts p hp L hL N b]
    calc
      _ = (galDiagonalPart L N a - galDiagonalPart L N b) +
          (galCoeffProjection L N fa - galCoeffProjection L N fb) := by abel
      _ = _ := by rw [galDiagonalPart_sub, ← galCoeffProjection_sub L N fa fb hfa hfb]
  rw [hgrad, inner_add_left]
  exact add_nonneg (galDiagonal_inner_nonneg_aux L N a b)
    (galNonlinear_inner_nonneg_aux p hp L hL N a b)

/-- Lemma S8.2 (and S8.1(d)): `U_N` satisfies (U1)–(U4) with `c_U = ½`, `C_U = 0`, `m = p`,
`K_U = 0`, for every real `p > 1`. -/
theorem isLangevinPotential_galPotE (p L N : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hN : 0 < N) :
    IsLangevinPotential (galPotE p L N) (1 / 2) 0 (galA p L N) p 0 := by
  refine ⟨contDiff_galPotE_aux p hp L N, ?_, ?_, ?_, ?_⟩
  · constructor
    · norm_num
    constructor
    · norm_num
    · intro a
      simpa using galPotE_coercive_aux p hp L hL N a
  · refine ⟨(galA_bounds_aux p L N hp hL).1, ?_, ?_⟩
    · linarith
    · intro a b
      exact galGradient_diff_le_aux p hp L hL N hN a b
  · intro a
    exact ⟨galGradient_norm_le_aux p hp L hL N hN a,
      galPotential_growth_aux p hp L hL N a⟩
  · constructor
    · norm_num
    · intro a b
      simpa using galGradient_monotone_aux p hp L hL N hN a b

private lemma integral_withDensity_real_aux {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (r : α → ℝ) (hr : Measurable r) (hr0 : ∀ x, 0 ≤ r x)
    (f : α → ℝ) :
    ∫ x, f x ∂μ.withDensity (fun x ↦ ENNReal.ofReal (r x)) = ∫ x, r x * f x ∂μ := by
  have hd : Measurable (fun x ↦ ENNReal.ofReal (r x)) := ENNReal.measurable_ofReal.comp hr
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (r x) < ⊤ :=
    ae_of_all μ fun x ↦ ENNReal.ofReal_lt_top
  calc
    _ = ∫ x, (ENNReal.ofReal (r x)).toReal • f x ∂μ :=
      integral_withDensity_eq_integral_toReal_smul hd htop f
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [ENNReal.toReal_ofReal (hr0 x), smul_eq_mul]

private lemma galPotE_symm_formula (p L N : ℝ) (a : Periodic.GalSpace L N) :
    galPotE p L N ((galEquiv L N).symm a) =
      1 / 2 * ∑ k : ↥(Periodic.modes L N),
        (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2 +
        gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap := by
  unfold galPotE
  rw [(galEquiv L N).apply_symm_apply]
  congr 1

private lemma gal_ofGalB_toGal_coeffVec_aux (L N : ℝ) (φ : C(ℝ, ℂ)) :
    (Periodic.ofGalB L N (Periodic.toGal L N (Periodic.coeffVec L φ))).toContinuousMap =
      Periodic.proj L N φ := by
  change (Periodic.synthB L (Periodic.modes L N)
      (Periodic.galExt L N (Periodic.toGal L N (Periodic.coeffVec L φ)))).toContinuousMap =
    (Periodic.synthB L (Periodic.modes L N) (fun k ↦ Periodic.coeff L k φ)).toContinuousMap
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Periodic.galExt, Periodic.toGal, Periodic.coeffVec, dite_eq_left hk]

private lemma galZ_eq_const_mul_galEnergyIntegral (p : ℝ) (hp : 1 < p)
    (L : ℝ) (hL : 0 < L) (N : ℝ) :
    Periodic.galZ p L N =
      (∏ k : ↥(Periodic.modes L N), jp ((k.1 : ℝ) / L) ^ 2 / (2 * Real.pi)) *
        ∫ a : Periodic.GalSpace L N,
          Real.exp (-(1 / 2 * ∑ k, (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2 +
            gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap)) := by
  let T : C(ℝ, ℂ) → Periodic.GalSpace L N := fun φ ↦
    Periodic.toGal L N (Periodic.coeffVec L φ)
  let Q : Periodic.GalSpace L N → ℝ := fun a ↦
    1 / 2 * ∑ k : ↥(Periodic.modes L N),
      (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2
  let c : ℝ := ∏ k : ↥(Periodic.modes L N), jp ((k.1 : ℝ) / L) ^ 2 / (2 * Real.pi)
  let V : Periodic.GalSpace L N → ℝ := fun a ↦
    gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap
  let f : Periodic.GalSpace L N → ℝ := fun a ↦ Real.exp (-V a)
  let r : Periodic.GalSpace L N → ℝ := fun a ↦ c * Real.exp (-Q a)
  have hT : Measurable T := by
    apply Continuous.measurable
    change Continuous (fun φ : C(ℝ, ℂ) ↦
      fun k : ↥(Periodic.modes L N) ↦ Periodic.coeff L k.1 φ)
    exact continuous_pi fun k ↦ Periodic.continuous_coeff L k.1
  have hV : Continuous V := by
    dsimp [V]
    exact (contDiff_gibbsPotential_galSpace p hp L N).continuous
  have hf : Continuous f := by
    dsimp [f]
    exact Real.continuous_exp.comp hV.neg
  have hr : Measurable r := by
    dsimp [r, c, Q]
    fun_prop
  have hr0 : ∀ a, 0 ≤ r a := by
    intro a
    dsimp [r]
    positivity
  have hproj (φ : C(ℝ, ℂ)) :
      Real.exp (-gibbsPotential p L (Periodic.proj L N φ)) = f (T φ) := by
    dsimp [f, V, T]
    rw [← gal_ofGalB_toGal_coeffVec_aux L N φ]
  rw [Periodic.galZ]
  calc
    _ = ∫ φ, f (T φ) ∂gff L := by
      apply integral_congr_ae
      filter_upwards [] with φ
      exact hproj φ
    _ = ∫ a, f a ∂(gff L).map T :=
      (MeasureTheory.integral_map hT.aemeasurable hf.measurable.aestronglyMeasurable).symm
    _ = ∫ a, f a ∂(volume.withDensity fun a ↦ ENNReal.ofReal (r a)) := by
      rw [Periodic.map_toGal_gff L hL N]
    _ = ∫ a, r a * f a ∂volume := integral_withDensity_real_aux volume r hr hr0 f
    _ = c * ∫ a, Real.exp (-(Q a + V a)) ∂volume := by
      calc
        _ = ∫ a, c * (Real.exp (-Q a) * Real.exp (-V a)) ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with a
          dsimp [r, f]
          ring
        _ = c * ∫ a, Real.exp (-(Q a + V a)) ∂volume := by
          rw [integral_const_mul]
          congr 1
          apply integral_congr_ae
          filter_upwards [] with a
          rw [← Real.exp_add]
          congr 1
          ring

private lemma galVol_galPotE_exp_integral (p L N : ℝ) :
    ∫ a : GalE L N, Real.exp (-galPotE p L N a) ∂galVol L N =
      ∫ a : Periodic.GalSpace L N,
        Real.exp (-(1 / 2 * ∑ k, (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2 +
          gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap)) ∂volume := by
  let e : Periodic.GalSpace L N ≃ᵐ GalE L N :=
    (galEquiv L N).symm.toHomeomorph.toMeasurableEquiv
  have he : (e : Periodic.GalSpace L N → GalE L N) = (galEquiv L N).symm := rfl
  calc
    _ = ∫ a : Periodic.GalSpace L N,
        Real.exp (-galPotE p L N (e a)) ∂volume := by
      rw [galVol, ← he]
      exact MeasureTheory.integral_map_equiv e _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with a
      change Real.exp (-galPotE p L N ((galEquiv L N).symm a)) = _
      rw [galPotE_symm_formula]

private theorem map_density_equiv_gal_aux {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (e : α ≃ᵐ β) (f : α → ℝ≥0∞)
    (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y ↦ f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, setLIntegral_map (μ := μ) (f := fun y ↦ f (e.symm y)) hs
      (hf.comp e.symm.measurable) e.measurable]
  simp only [e.symm_apply_apply]

theorem isAddHaarMeasure_galVol (L N : ℝ) : (galVol L N).IsAddHaarMeasure := by
  let e : Periodic.GalSpace L N ≃ₗ[ℝ] GalE L N :=
    ((galEquiv L N).symm.toLinearEquiv).restrictScalars ℝ
  have he : (e : Periodic.GalSpace L N → GalE L N) = (galEquiv L N).symm := rfl
  rw [galVol, ← he]
  infer_instance

/-- Lemma S8.3(a): the Gibbs law of `U_N` is the measure `ν_N = galGibbs p L N` of the periodic
flow. -/
theorem map_galGibbs_galEquiv (p L N : ℝ) (hp : 1 < p) (hL : 0 < L) :
    (Periodic.galGibbs p L N).map (galEquiv L N).symm =
      gibbsLawU (galVol L N) (galPotE p L N) := by
  let c : ℝ := ∏ k : ↥(Periodic.modes L N), jp ((k.1 : ℝ) / L) ^ 2 / (2 * Real.pi)
  let ZU : ℝ := ∫ a : GalE L N, Real.exp (-galPotE p L N a) ∂galVol L N
  let e : Periodic.GalSpace L N ≃ᵐ GalE L N :=
    (galEquiv L N).symm.toHomeomorph.toMeasurableEquiv
  have hc : 0 < c := by
    dsimp [c]
    apply Finset.prod_pos
    intro k hk
    have hj : 0 < jp ((k.1 : ℝ) / L) := by unfold jp; positivity
    positivity
  have hprod :
      (∏ k : ↥(Periodic.modes L N), jp ((k.1 : ℝ) / L) ^ 2 / (2 * Real.pi)) =
        ∏ k ∈ (Periodic.modes L N).attach,
          jp ((k : ℝ) / L) ^ 2 / (2 * Real.pi) := by
    calc
      _ = ∏ k ∈ Periodic.modes L N, jp ((k : ℝ) / L) ^ 2 / (2 * Real.pi) :=
        Finset.prod_coe_sort _ _
      _ = _ := (Finset.prod_attach _ _).symm
  have hnorm : Periodic.galZ p L N = c * ZU := by
    have hgalZ := galZ_eq_const_mul_galEnergyIntegral p hp L hL N
    have hvol := galVol_galPotE_exp_integral p L N
    dsimp [ZU, c]
    rw [← hvol] at hgalZ
    rw [hprod] at hgalZ
    exact hgalZ
  have hgalZpos : 0 < Periodic.galZ p L N :=
    (Periodic.galZ_pos p hp L hL N).1
  have hZUpos : 0 < ZU := by
    rw [hnorm] at hgalZpos
    exact (mul_pos_iff_of_pos_left hc).mp hgalZpos
  have hconst : c * (Periodic.galZ p L N)⁻¹ = ZU⁻¹ := by
    rw [hnorm]
    field_simp [hc.ne', hZUpos.ne']
  have he : (e : Periodic.GalSpace L N → GalE L N) = (galEquiv L N).symm := rfl
  have henergy (y : GalE L N) :
      galPotE p L N y =
        1 / 2 * ∑ k : ↥(Periodic.modes L N),
          (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖(e.symm y) k‖ ^ 2 +
          gibbsPotential p L (Periodic.ofGalB L N (e.symm y)).toContinuousMap := by
    have h := galPotE_symm_formula p L N (e.symm y)
    have hleft : (galEquiv L N).symm (e.symm y) = y := by
      change e (e.symm y) = y
      exact e.apply_symm_apply y
    rw [hleft] at h
    exact h
  have hden (y : GalE L N) :
      ENNReal.ofReal (c * Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
        (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖(e.symm y) k‖ ^ 2)) *
        ENNReal.ofReal ((Periodic.galZ p L N)⁻¹ * Real.exp
          (-gibbsPotential p L (Periodic.ofGalB L N (e.symm y)).toContinuousMap)) =
        ENNReal.ofReal (ZU⁻¹ * Real.exp (-galPotE p L N y)) := by
    rw [← ENNReal.ofReal_mul (mul_nonneg hc.le (Real.exp_nonneg _))]
    congr 1
    calc
      c * Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
          (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖(e.symm y) k‖ ^ 2) *
          ((Periodic.galZ p L N)⁻¹ * Real.exp
            (-gibbsPotential p L (Periodic.ofGalB L N (e.symm y)).toContinuousMap)) =
        (c * (Periodic.galZ p L N)⁻¹) *
          (Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
            (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖(e.symm y) k‖ ^ 2) *
            Real.exp (-gibbsPotential p L (Periodic.ofGalB L N (e.symm y)).toContinuousMap)) := by
        ring
      _ = ZU⁻¹ * Real.exp (-galPotE p L N y) := by
        rw [hconst, ← Real.exp_add, henergy]
        congr 1
        congr 1
        ring
  have hmap :
      (Periodic.galGibbs p L N).map e =
        (galVol L N).withDensity (fun y ↦ ENNReal.ofReal
          (ZU⁻¹ * Real.exp (-galPotE p L N y))) := by
    rw [Periodic.galGibbs, Periodic.map_toGal_gff L hL N]
    have hbase (a : Periodic.GalSpace L N) :
        ENNReal.ofReal ((∏ k : ↥(Periodic.modes L N),
          jp ((k.1 : ℝ) / L) ^ 2 / (2 * Real.pi)) *
          Real.exp (-(1 / 2 * ∑ k, (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2))) =
        ENNReal.ofReal (c * Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
          (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2)) := by
      dsimp [c]
      congr 1
      congr 1
      congr 1
      ring
    have hbaseFun :
        (fun a : Periodic.GalSpace L N ↦ ENNReal.ofReal
          ((∏ k : ↥(Periodic.modes L N), jp ((k.1 : ℝ) / L) ^ 2 / (2 * Real.pi)) *
            Real.exp (-(1 / 2 * ∑ k, (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2)))) =
        (fun a ↦ ENNReal.ofReal (c * Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
          (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2))) := funext hbase
    rw [hbaseFun]
    have hV : Continuous (fun a : Periodic.GalSpace L N ↦
        gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap) :=
      (contDiff_gibbsPotential_galSpace p hp L N).continuous
    have hsecond : Measurable (fun a : Periodic.GalSpace L N ↦
        ENNReal.ofReal ((Periodic.galZ p L N)⁻¹ *
          Real.exp (-gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap))) := by
      exact ENNReal.measurable_ofReal.comp
        (measurable_const.mul (Real.continuous_exp.comp hV.neg).measurable)
    rw [← withDensity_mul volume
      (f := fun a : Periodic.GalSpace L N ↦ ENNReal.ofReal
        (c * Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
          (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2)))
      (g := fun a ↦ ENNReal.ofReal ((Periodic.galZ p L N)⁻¹ *
        Real.exp (-gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap)))
      (by fun_prop) hsecond]
    have hfg : Measurable (fun a : Periodic.GalSpace L N ↦
        ENNReal.ofReal (c * Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
          (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2)) *
        ENNReal.ofReal ((Periodic.galZ p L N)⁻¹ *
          Real.exp (-gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap))) := by
      fun_prop
    change (volume.withDensity (fun a : Periodic.GalSpace L N ↦
      ENNReal.ofReal (c * Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
        (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖a k‖ ^ 2)) *
      ENNReal.ofReal ((Periodic.galZ p L N)⁻¹ *
        Real.exp (-gibbsPotential p L (Periodic.ofGalB L N a).toContinuousMap)))).map e = _
    calc
      _ = (volume.map e).withDensity (fun y : GalE L N ↦
          ENNReal.ofReal (c * Real.exp (-1 / 2 * ∑ k : ↥(Periodic.modes L N),
            (jp ((k.1 : ℝ) / L) ^ 2 : ℝ) * ‖(e.symm y) k‖ ^ 2)) *
          ENNReal.ofReal ((Periodic.galZ p L N)⁻¹ *
            Real.exp (-gibbsPotential p L (Periodic.ofGalB L N (e.symm y)).toContinuousMap))) := by
        exact map_density_equiv_gal_aux volume e _ hfg
      _ = _ := by
        rw [galVol, ← he]
        congr 1
        funext y
        exact hden y
  rw [show (Periodic.galGibbs p L N).map (galEquiv L N).symm =
      (Periodic.galGibbs p L N).map e by rw [← he]]
  rw [hmap, gibbsLawU]

end InfiniteVolume.Stochastic
