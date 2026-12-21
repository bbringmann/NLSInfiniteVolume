module

public import InfiniteVolume.Stochastic.Galerkin.GalerkinPotential
public import InfiniteVolume.Stochastic.Langevin.RefreshChain
public import InfiniteVolume.Stochastic.OUModes

import InfiniteVolume.Stochastic.WienerFubini
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.InfinitePi
import InfiniteVolume.Periodic.TruncatedGibbs
import InfiniteVolume.Gibbs.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import InfiniteVolume.Stochastic.NoiseWindow

/-!
# Galerkin Brownian dynamics and the weighted Gibbs identity

Brownian coordinates, the pathwise OU equation, Galerkin Langevin dynamics,
and the truncated Gibbs change of density.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- `B^{(N)} = (β_n)_{n ∈ 𝓘_N}` as a path in `E_N` (Lemma S8.4). -/
def galBrown {Ω : Type*} (L N : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (ω : Ω) : C(ℝ, GalE L N) :=
  ⟨fun t ↦ (galEquiv L N).symm fun k ↦ brownMode L W k.1 ω t,
    (galEquiv L N).symm.continuous.comp (continuous_pi fun k ↦ (brownMode L W k.1 ω).continuous)⟩

/-- `Lan_N = Lan_{U_N}` (Lemma S8.5). -/
def galLan (p L N : ℝ) (a₀ : GalE L N) (w : C(ℝ, GalE L N)) : C(ℝ, GalE L N) :=
  langevinSol (galPotE p L N) a₀ w

/-- The Galerkin solution on `Ω̄ = NoiseSpace × C(ℝ, ℂ)`, started from `Π_N φ₀` and driven by the
same Brownian modes (Cor. S8.7, §9). -/
def galLanSol (p L N : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) : C(ℝ, GalE L N) :=
  galLan p L N (toGalE L N (Periodic.coeffVec L q.2)) (Real.sqrt 2 • galBrown L N stdNoise q.1)

/-- `ψ_N(t) = (a(t))^∨` (Lemma S8.5). -/
def galSlice (p L N t : ℝ) (q : NoiseSpace × C(ℝ, ℂ)) : C(ℝ, ℂ) :=
  (Periodic.ofGalB L N (galEquiv L N (galLanSol p L N q t))).toContinuousMap

private theorem continuous_gradient_galPot (p L N : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hN : 0 < N) : Continuous (gradient (galPotE p L N)) := by
  have hU := isLangevinPotential_galPotE p L N hp hL hN
  have hc : ContDiff ℝ 1 (gradient (galPotE p L N)) := by
    change ContDiff ℝ 1 ((InnerProductSpace.toDual ℝ (GalE L N)).symm ∘
      fun q => fderiv ℝ (galPotE p L N) q)
    exact (InnerProductSpace.toDual ℝ (GalE L N)).symm.contDiff.comp
      (hU.contDiff.fderiv_right (by norm_num))
  exact hc.continuous

section GalerkinEquation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}

private theorem convolution_resolvent (a : ℝ) (b : C(ℝ, ℂ)) (t : ℝ) :
    let J := fun t => ∫ u in (0 : ℝ)..t, (Real.exp (-a * (t - u)) : ℂ) * b u
    b t - (a : ℂ) * J t = b t - (a : ℂ) * ∫ s in (0 : ℝ)..t, (b s - (a : ℂ) * J s) := by
  let H : ℝ → ℂ := fun t => ∫ u in (0 : ℝ)..t, (Real.exp (a * u) : ℂ) * b u
  let J : ℝ → ℂ := fun t => (Real.exp (-a * t) : ℂ) * H t
  have hcont : Continuous (fun u : ℝ => (Real.exp (a * u) : ℂ) * b u) := by fun_prop
  have hH (r : ℝ) : HasDerivAt H ((Real.exp (a * r) : ℂ) * b r) r :=
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 r)
      hcont.aestronglyMeasurable.stronglyMeasurableAtFilter hcont.continuousAt
  have hfactor (r : ℝ) : (Real.exp (-a * r) : ℂ) * (Real.exp (a * r) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -a * r + a * r = 0 by ring,
      Real.exp_zero, Complex.ofReal_one]
  have hJ (r : ℝ) : HasDerivAt J (b r - (a : ℂ) * J r) r := by
    have hd := (((hasDerivAt_id r).const_mul (-a)).exp.ofReal_comp).mul (hH r)
    convert hd using 1
    · rfl
    · change b r - (a : ℂ) * ((Real.exp (-a * r) : ℂ) * H r) = _
      simp only [id_eq, mul_one, Complex.ofReal_mul, Complex.ofReal_neg]
      have hf := hfactor r
      linear_combination -(b r) * hf
  have hJc : Continuous J := continuous_iff_continuousAt.mpr fun r => (hJ r).continuousAt
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hJ r)
    ((b.continuous.sub (continuous_const.mul hJc)).intervalIntegrable 0 t)
  have hJ0 : J 0 = 0 := by simp only [J, H, intervalIntegral.integral_same, mul_zero]
  rw [hJ0, sub_zero] at hInt
  have hconv (r : ℝ) : (∫ u in (0 : ℝ)..r, (Real.exp (-a * (r - u)) : ℂ) * b u) = J r := by
    dsimp only [J, H]
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [show -a * (r - u) = -a * r + a * u by ring, Real.exp_add, Complex.ofReal_mul, mul_assoc]
  dsimp only
  simp_rw [hconv]
  rw [hInt]

/-- Lemma S8.4(b): `z_n(t) = √2 β_n(t) - λ_n ∫_0^t z_n`, for every `ω`. -/
theorem ouMode_integral_eq (L : ℝ) (hL : 0 < L) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (k : ℤ) (ω : Ω)
    (t : ℝ) (ht : 0 ≤ t) :
    ouMode L W k ω t = (Real.sqrt 2 : ℂ) * brownMode L W k ω t -
      (jp (k / L) ^ 2 : ℝ) * ∫ s in (0 : ℝ)..t, ouMode L W k ω s := by
  have _ := (inferInstance : MeasurableSpace Ω)
  have _ := hL
  have _ := ht
  have hh := convolution_resolvent (jp (k / L) ^ 2) (brownMode L W k ω) t
  dsimp only at hh
  unfold ouMode
  rw [intervalIntegral.integral_const_mul]
  linear_combination (Real.sqrt 2 : ℂ) * hh


private theorem real_inner_gal {ι : Type*} [Fintype ι] (a b : EuclideanSpace ℂ ι) :
    inner ℝ a b = ∑ q : ι × Bool, reIm q.2 (b q.1) * reIm q.2 (a q.1) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply]
  simp only [RCLike.re_eq_complex_re, Fintype.sum_bool, reIm, Bool.false_eq_true, ↓reduceIte,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [MeasurableSpace Ω] in
private theorem brownMode_clamp (L : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (k : ℤ)
    (ω : Ω) (t : ℝ) : brownMode L W k ω t = brownMode L W k ω (max t 0) := by
  unfold brownMode ext1
  split_ifs
  · change dyadicExtend1 _ t = dyadicExtend1 _ (max t 0)
    simp only [dyadicExtend1, max_assoc, max_self]
  · rfl

private theorem gaussian_sum_mean {I J : Type*} [Fintype I] {Z : J → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (f : I → J) (a : I → ℝ)
    (hzero : ∀ i, ∫ ω, Z (f i) ω ∂P = 0) : ∫ ω, (∑ i, a i * Z (f i) ω) ∂P = 0 := by
  classical
  rw [integral_finsetSum Finset.univ
    (fun i _ => (hZ.hasGaussianLaw_eval (f i)).integrable.const_mul (a i))]
  simp only [integral_const_mul, hzero, mul_zero, Finset.sum_const_zero]

private theorem gaussian_sum_cov {I J : Type*} [Fintype I] {Z : J → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (f g : I → J) (a b : I → ℝ) :
    ∫ ω, (∑ i, a i * Z (f i) ω) * (∑ j, b j * Z (g j) ω) ∂P =
      ∑ i, ∑ j, (a i * b j) * ∫ ω, Z (f i) ω * Z (g j) ω ∂P := by
  classical
  have hi (i j : I) : Integrable (fun ω => (a i * b j) * (Z (f i) ω * Z (g j) ω)) P :=
    ((hZ.hasGaussianLaw_eval (f i)).memLp_two.integrable_mul
      (hZ.hasGaussianLaw_eval (g j)).memLp_two).const_mul _
  have he (ω : Ω) : (∑ i, a i * Z (f i) ω) * (∑ j, b j * Z (g j) ω) =
      ∑ i, ∑ j, (a i * b j) * (Z (f i) ω * Z (g j) ω) := by
    rw [Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [he]
  rw [integral_finsetSum Finset.univ
    (fun i _ => integrable_finsetSum Finset.univ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (fun j _ => hi i j)]
  simp only [integral_const_mul]

omit [MeasurableSpace Ω] in
private theorem galBrown_measurable (L N : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (m : MeasurableSpace Ω) (hm : ∀ k t, @Measurable Ω ℂ m inferInstance
      (fun ω => brownMode L W k ω t)) :
    @Measurable Ω C(ℝ, GalE L N) m inferInstance (galBrown L N W) := by
  let : MeasurableSpace Ω := m
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (galEquiv L N).symm.continuous.measurable.comp
    (Measurable.of_eval fun k => hm k.1 t)

/-- Lemma S8.4(a): `B^{(N)}` is a standard Brownian motion on `E_N`, noise-measurable. -/
theorem IsIsonormalPair.isStdBrownian_galBrown (hW : IsIsonormalPair P W) (L N : ℝ) (hL : 0 < L) :
    IsStdBrownian P (galBrown L N W) ∧
      Measurable[windowSigma P W (Set.Ioi 0)] (galBrown L N W) := by
  classical
  have hb := hW.brownMode_spec L hL
  let I := ↥(Periodic.modes L N) × Bool
  let Z : (ℤ × ℝ × Bool) → Ω → ℝ := fun q ω => reIm q.2.2 (brownMode L W q.1 ω q.2.1)
  have hg : IsGaussianProcess Z P := hb.2.2.2.1
  have hmeas : Measurable[windowSigma P W (Ioi 0)] (galBrown L N W) :=
    galBrown_measurable L N W (windowSigma P W (Ioi 0)) hb.2.2.1
  have hinner (t : ℝ) (u : GalE L N) (ω : Ω) :
      inner ℝ (galBrown L N W ω t) u =
        ∑ q : I, reIm q.2 (u q.1) * Z (q.1.1, t, q.2) ω := by
    rw [real_inner_gal]
    rfl
  have hGP : IsGaussianProcess
      (fun q : ℝ × GalE L N => fun ω => inner ℝ (galBrown L N W ω q.1) q.2) P := by
    apply hg.of_isGaussianProcess
    intro q
    let f : I → ℤ × ℝ × Bool := fun j => (j.1.1, q.1, j.2)
    let S : Finset (ℤ × ℝ × Bool) := Finset.univ.image f
    let idx (j : I) : S := ⟨f j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
    let A : (S → ℝ) →L[ℝ] ℝ :=
      ∑ j : I, (ContinuousLinearMap.proj (idx j) : (S → ℝ) →L[ℝ] ℝ).smulRight (reIm j.2 (q.2 j.1))
    refine ⟨S, A, ?_⟩
    intro ω
    rw [hinner]
    simp only [A, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply, Finset.restrict_def, idx, f, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  refine ⟨⟨hmeas.mono (hW.windowSigma_le _) le_rfl, ?_, ?_, hGP, ?_, ?_⟩, hmeas⟩
  · intro ω
    ext k
    change brownMode L W k.1 ω 0 = 0
    exact hb.1 k.1 ω
  · intro ω t
    ext k
    exact brownMode_clamp L W k.1 ω t
  · intro t u
    simp_rw [hinner]
    exact gaussian_sum_mean hg (fun j : I => (j.1.1, t, j.2)) (fun j => reIm j.2 (u j.1))
      (fun j => hb.2.2.2.2.1 _)
  · intro s t u v hs ht
    simp_rw [hinner]
    rw [gaussian_sum_cov hg]
    change (∑ i : I, ∑ j : I, (reIm i.2 (u i.1) * reIm j.2 (v j.1)) *
      ∫ ω, Z (i.1.1, s, i.2) ω * Z (j.1.1, t, j.2) ω ∂P) = min s t * inner ℝ u v
    have hcov (i j : I) : (∫ ω, Z (i.1.1, s, i.2) ω * Z (j.1.1, t, j.2) ω ∂P) =
        if i = j then min s t else 0 := by
      rw [hb.2.2.2.2.2 i.1.1 j.1.1 s t i.2 j.2 hs ht]
      have he : (i.1.1 = j.1.1 ∧ i.2 = j.2) ↔ i = j := by
        constructor
        · rintro ⟨hk, hj⟩
          exact Prod.ext (Subtype.ext hk) hj
        · intro h
          cases h
          exact ⟨rfl, rfl⟩
      simp only [he]
    simp_rw [hcov]
    simp only [mul_ite, mul_zero]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [real_inner_gal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem memLp_brownKer (L : ℝ) (k : ℤ) (t : ℝ) (j : Bool) :
    MemLp (brownKer L k t j) 2 stMeasure := by
  have hs : HasCompactSupport (brownKer L k t j) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).prod
        (isCompact_Icc : IsCompact (Icc (-Real.pi * L) (Real.pi * L))))
    intro z hz
    have hm : z ∈ Ioo 0 t ×ˢ Ico (-(Real.pi * L)) (Real.pi * L) := by
      by_contra hn
      exact hz (indicator_of_notMem hn _)
    exact ⟨⟨hm.1.1.le, hm.1.2.le⟩, ⟨by linarith [hm.2.1], hm.2.2.le⟩⟩
  have hc : Continuous (fun z : ℝ × ℝ =>
      if j then (starRingEnd ℂ (Periodic.mode L k z.2)).im
      else (starRingEnd ℂ (Periodic.mode L k z.2)).re) := by
    cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  have hb (z : ℝ × ℝ) : ‖brownKer L k t j z‖ ≤ ‖Periodic.modeB L k‖ := by
    unfold brownKer
    by_cases hz : z ∈ Ioo 0 t ×ˢ Ico (-(Real.pi * L)) (Real.pi * L)
    · rw [indicator_of_mem hz]
      have hn := (Periodic.modeB L k).norm_coe_le_norm z.2
      change ‖Periodic.mode L k z.2‖ ≤ _ at hn
      cases j
      · exact (Complex.abs_re_le_norm _).trans (by simpa only [Complex.norm_conj] using hn)
      · exact (Complex.abs_im_le_norm _).trans (by simpa only [Complex.norm_conj] using hn)
    · rw [indicator_of_notMem hz, norm_zero]
      exact norm_nonneg _
  have hm : AEStronglyMeasurable (brownKer L k t j) volume :=
    (hc.measurable.indicator (measurableSet_Ioo.prod measurableSet_Ico)).aestronglyMeasurable
  exact (hs.memLp_of_bound hm _ (ae_of_all _ hb)).mono_measure Measure.restrict_le_self

private theorem measurable_brownKer (L : ℝ) (k : ℤ) (t : ℝ) (j : Bool) :
    Measurable (brownKer L k t j) := by
  unfold brownKer
  apply Measurable.indicator _ (measurableSet_Ioo.prod measurableSet_Ico)
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem norm_brownKer_le (L : ℝ) (k : ℤ) (t : ℝ) (j : Bool) (z : ℝ × ℝ) :
    ‖brownKer L k t j z‖ ≤ ‖Periodic.modeB L k‖ := by
  unfold brownKer
  by_cases hz : z ∈ Ioo 0 t ×ˢ Ico (-(Real.pi * L)) (Real.pi * L)
  · rw [indicator_of_mem hz]
    have hn := (Periodic.modeB L k).norm_coe_le_norm z.2
    change ‖Periodic.mode L k z.2‖ ≤ _ at hn
    cases j
    · exact (Complex.abs_re_le_norm _).trans (by simpa only [Complex.norm_conj] using hn)
    · exact (Complex.abs_im_le_norm _).trans (by simpa only [Complex.norm_conj] using hn)
  · rw [indicator_of_notMem hz, norm_zero]
    exact norm_nonneg _

private theorem brownKer_sub_bound (L : ℝ) (k : ℤ) (s t : ℝ) (j : Bool) (z : ℝ × ℝ) :
    ‖brownKer L k s j z - brownKer L k t j z‖ ≤
      ‖(Icc (min s t) (max s t) ×ˢ Icc (-(Real.pi * L)) (Real.pi * L)).indicator
        (fun _ : ℝ × ℝ => 2 * ‖Periodic.modeB L k‖) z‖ := by
  by_cases hz : z ∈ Icc (min s t) (max s t) ×ˢ Icc (-(Real.pi * L)) (Real.pi * L)
  · rw [indicator_of_mem hz]
    rw [Real.norm_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg _))]
    exact (norm_sub_le _ _).trans
      (by linarith [norm_brownKer_le L k s j z, norm_brownKer_le L k t j z])
  · rw [indicator_of_notMem hz, norm_zero]
    have he : (z ∈ Ioo 0 s ×ˢ Ico (-(Real.pi * L)) (Real.pi * L)) ↔
        (z ∈ Ioo 0 t ×ˢ Ico (-(Real.pi * L)) (Real.pi * L)) := by
      simp only [mem_prod, mem_Icc, mem_Ioo, mem_Ico] at hz ⊢
      grind
    have hh : brownKer L k s j z = brownKer L k t j z := by
      unfold brownKer
      simp only [indicator_apply, he]
    rw [hh, sub_self, norm_zero]

private theorem brownKer_eLpNorm_sub_le (L : ℝ) (k : ℤ) (s t : ℝ) (j : Bool) :
    eLpNorm (brownKer L k s j - brownKer L k t j) 2 stMeasure ≤
      ENNReal.ofReal (2 * ‖Periodic.modeB L k‖) *
        (ENNReal.ofReal (max s t - min s t) * ENNReal.ofReal (2 * Real.pi * L)) ^
          (1 / (2 : ℝ)) := by
  let S := Icc (min s t) (max s t) ×ˢ Icc (-(Real.pi * L)) (Real.pi * L)
  have hs : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  calc
    eLpNorm (brownKer L k s j - brownKer L k t j) 2 stMeasure ≤
        eLpNorm (brownKer L k s j - brownKer L k t j) 2 volume :=
      eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ eLpNorm (S.indicator fun _ : ℝ × ℝ => 2 * ‖Periodic.modeB L k‖) 2 volume := by
      apply eLpNorm_mono
      · exact ((measurable_brownKer L k s j).aestronglyMeasurable.sub
          (measurable_brownKer L k t j).aestronglyMeasurable)
      · exact brownKer_sub_bound L k s t j
    _ ≤ _ := by
      have hh := eLpNorm_indicator_const_le (μ := (volume : Measure (ℝ × ℝ)))
        (2 * ‖Periodic.modeB L k‖) 2 hs.nullMeasurableSet
      simpa only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
        sub_neg_eq_add, ← two_mul,
        ENNReal.toReal_ofNat, Real.enorm_eq_ofReal
          (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (Periodic.modeB L k))),
        mul_assoc] using hh

private theorem continuous_brownKer_toLp (L : ℝ) (k : ℤ) (j : Bool) :
    Continuous (fun t => (memLp_brownKer L k t j).toLp (brownKer L k t j)) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_edist_tendsto_0.mpr
  simp only [Lp.edist_toLp_toLp]
  let B := fun s : ℝ => ENNReal.ofReal (2 * ‖Periodic.modeB L k‖) *
    (ENNReal.ofReal (max s t - min s t) * ENNReal.ofReal (2 * Real.pi * L)) ^
      (1 / (2 : ℝ))
  have hc : Continuous B :=
    (ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).comp
      (ENNReal.continuous_rpow_const.comp
        ((ENNReal.continuous_mul_const ENNReal.ofReal_ne_top).comp
          (ENNReal.continuous_ofReal.comp
            ((continuous_id.max continuous_const).sub (continuous_id.min continuous_const)))))
  have hz : B t = 0 := by simp only [B, max_self, min_self, sub_self, ENNReal.ofReal_zero,
    zero_mul, ENNReal.zero_rpow_of_pos (by norm_num : 0 < (1 / (2 : ℝ))), mul_zero]
  have hh : Tendsto B (𝓝 t) (𝓝 0) := hz ▸ hc.continuousAt
  exact tendsto_const_nhds.squeeze hh (fun _ => bot_le)
    (fun s => brownKer_eLpNorm_sub_le L k s t j)

private theorem measurable_uncurry_brownKer (L : ℝ) (k : ℤ) (j : Bool) :
    Measurable (fun q : ℝ × (ℝ × ℝ) => brownKer L k q.1 j q.2) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {q | q.2 ∈
    Ioo 0 q.1 ×ˢ Ico (-(Real.pi * L)) (Real.pi * L)}
  have hs : MeasurableSet S :=
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst measurable_fst)).inter
      ((measurableSet_le measurable_const measurable_snd.snd).inter
        (measurableSet_lt measurable_snd.snd measurable_const))
  change Measurable (S.indicator fun q : ℝ × (ℝ × ℝ) =>
    if j then (starRingEnd ℂ (Periodic.mode L k q.2.2)).im
    else (starRingEnd ℂ (Periodic.mode L k q.2.2)).re)
  apply Measurable.indicator _ hs
  cases j <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop

private theorem measurable_brownMode (hW : IsIsonormalPair P W) (L : ℝ) (hL : 0 < L)
    (k : ℤ) : Measurable (fun ω => brownMode L W k ω) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact ((hW.brownMode_spec L hL).2.2.1 k t).mono (hW.windowSigma_le _) le_rfl

private theorem brownMode_wienerFubini (hW : IsIsonormalPair P W) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (t : ℝ) (a : C(Icc (0 : ℝ) t, ℝ)) :
    let m : Measure (Icc (0 : ℝ) t) :=
      (volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val
    (fun ω => ∫ u, (a u : ℂ) * brownMode L W k ω u ∂m) =ᵐ[P]
      cnoise W (fun z => ∫ u, a u * brownKer L k u false z ∂m)
        (fun z => ∫ u, a u * brownKer L k u true z ∂m) := by
  dsimp only
  let E := Icc (0 : ℝ) t
  let m : Measure E := (volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val
  have hj (j : Bool) : Measurable (fun q : E × (ℝ × ℝ) => brownKer L k q.1 j q.2) :=
    (measurable_uncurry_brownKer L k j).comp
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)
  have hY : Measurable (fun q : E × Ω => brownMode L W k q.2 q.1) := by
    have he : Continuous (fun q : C(ℝ, ℂ) × ℝ => q.1 q.2) := continuous_eval
    exact he.measurable.comp
      (((measurable_brownMode hW L hL k).comp measurable_snd).prodMk
        (measurable_subtype_coe.comp measurable_fst))
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuous.continuousOn
  exact (hW.wienerFubini m (fun u => brownKer L k u false) (fun u => brownKer L k u true)
    (fun u => memLp_brownKer L k u false) (fun u => memLp_brownKer L k u true)
    ((continuous_brownKer_toLp L k false).comp continuous_subtype_val)
    ((continuous_brownKer_toLp L k true).comp continuous_subtype_val) (hj false) (hj true)
    (fun u ω => brownMode L W k ω u) hY
    (fun u => (hW.brownMode_spec L hL).2.1 k u u.2.1) a a.continuous.measurable
    ⟨C, fun u => hC u (mem_univ _)⟩).2

private theorem memLp_integrated_brownKer (L : ℝ) (k : ℤ) (t : ℝ)
    (a : C(Icc (0 : ℝ) t, ℝ)) (j : Bool) :
    let m : Measure (Icc (0 : ℝ) t) :=
      (volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val
    MemLp (fun z => ∫ u, a u * brownKer L k u j z ∂m) 2 stMeasure := by
  dsimp only
  let E := Icc (0 : ℝ) t
  let m : Measure E := (volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val
  let f := fun z : ℝ × ℝ => ∫ u, a u * brownKer L k u j z ∂m
  have hj : Measurable (fun q : E × (ℝ × ℝ) => a q.1 * brownKer L k q.1 j q.2) :=
    (a.continuous.measurable.comp measurable_fst).mul
      ((measurable_uncurry_brownKer L k j).comp
        ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
  have hf : Measurable f := hj.stronglyMeasurable.integral_prod_left.measurable
  have hs : HasCompactSupport f := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_Icc : IsCompact (Icc (0 : ℝ) t)).prod
        (isCompact_Icc : IsCompact (Icc (-Real.pi * L) (Real.pi * L))))
    intro z hz
    by_contra hn
    apply hz
    change (∫ u, a u * brownKer L k u j z ∂m) = 0
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun u => by
      have hu : z ∉ Ioo 0 (u : ℝ) ×ˢ Ico (-(Real.pi * L)) (Real.pi * L) := by
        intro h
        apply hn
        exact ⟨⟨h.1.1.le, h.1.2.le.trans u.2.2⟩,
          ⟨by linarith [h.2.1], h.2.2.le⟩⟩
      dsimp only
      unfold brownKer
      rw [indicator_of_notMem hu, mul_zero]
      rfl
  have hb (z : ℝ × ℝ) : ‖f z‖ ≤ m.real univ * (‖a‖ * ‖Periodic.modeB L k‖) := by
    rw [mul_comm (m.real univ)]
    apply norm_integral_le_of_norm_le_const
    exact ae_of_all _ fun u => by
      rw [norm_mul]
      exact mul_le_mul (a.norm_coe_le_norm u) (norm_brownKer_le L k u j z)
        (norm_nonneg _) (norm_nonneg _)
  exact (hs.memLp_of_bound hf.aestronglyMeasurable _ (ae_of_all _ hb)).mono_measure
    Measure.restrict_le_self

private def realBrownPath (L t : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ)
    (q : ℤ × Bool) (ω : Ω) : C(Icc (0 : ℝ) t, ℝ) :=
  ⟨fun u => reIm q.2 (brownMode L W q.1 ω u), by
    cases q.2 <;> simp only [reIm, Bool.false_eq_true, ↓reduceIte] <;> fun_prop⟩

private theorem iIndepFun_realBrownPath (hW : IsIsonormalPair P W) (L t : ℝ)
    (hL : 0 < L) : iIndepFun (fun q => realBrownPath L t W q) P := by
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let E := Icc (0 : ℝ) t
  let X : (ℤ × Bool) → E → Ω → ℝ := fun q u ω => reIm q.2 (brownMode L W q.1 ω u)
  have hb := hW.brownMode_spec L hL
  have hg : IsGaussianProcess (fun q : (q : ℤ × Bool) × E => X q.1 q.2) P :=
    hb.2.2.2.1.comp_right (fun q : (q : ℤ × Bool) × E =>
      (q.1.1, (q.2 : ℝ), q.1.2))
  have hm (q : ℤ × Bool) (u : E) : AEMeasurable (X q u) P := hg.aemeasurable ⟨q, u⟩
  have hc (q q' : ℤ × Bool) (hne : q ≠ q') (u v : E) :
      cov[X q u, X q' v; P] = 0 := by
    rw [covariance_eq_sub (hg.hasGaussianLaw_eval ⟨q, u⟩).memLp_two
      (hg.hasGaussianLaw_eval ⟨q', v⟩).memLp_two]
    change (∫ ω, reIm q.2 (brownMode L W q.1 ω u) *
      reIm q'.2 (brownMode L W q'.1 ω v) ∂P) -
      (∫ ω, reIm q.2 (brownMode L W q.1 ω u) ∂P) *
      (∫ ω, reIm q'.2 (brownMode L W q'.1 ω v) ∂P) = 0
    rw [hb.2.2.2.2.1 (q.1, u, q.2), hb.2.2.2.2.1 (q'.1, v, q'.2), mul_zero, sub_zero,
      hb.2.2.2.2.2 q.1 q'.1 u v q.2 q'.2 u.2.1 v.2.1]
    exact ite_eq_right_iff.mpr fun h => (hne (Prod.ext h.1 h.2)).elim
  have hi := hg.iIndepFun_of_covariance_eq_zero hm hc
  rw [iIndepFun_iff_iIndep] at hi ⊢
  convert hi using 1
  funext q
  change (borel C(E, ℝ)).comap (realBrownPath L t W q) =
    (MeasurableSpace.pi).comap (fun ω u => X q u ω)
  rw [ContinuousMap.borel_eq_iSup_comap_eval]
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  rfl

private theorem compact_time_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (t : ℝ) (ht : 0 ≤ t) (f : ℝ → V) :
    (∫ u : Icc (0 : ℝ) t, f u ∂(volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val) =
      ∫ u in (0 : ℝ)..t, f u := by
  have he : ((volume.restrict (Icc (0 : ℝ) t)).comap
      (Subtype.val : Icc (0 : ℝ) t → ℝ)) = volume.comap Subtype.val := by
    rw [(MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_restrict]
    have hh : (Subtype.val : Icc (0 : ℝ) t → ℝ) ⁻¹' Icc (0 : ℝ) t = univ := by
      ext u
      simp only [mem_preimage, u.2, mem_univ]
    rw [hh, Measure.restrict_univ]
  rw [he, integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le ht]

private theorem cnoise_linear_ae (hW : IsIsonormalPair P W) (a b : ℝ)
    (h₁ h₂ g₁ g₂ : ℝ × ℝ → ℝ) (hh₁ : MemLp h₁ 2 stMeasure) (hh₂ : MemLp h₂ 2 stMeasure)
    (hg₁ : MemLp g₁ 2 stMeasure) (hg₂ : MemLp g₂ 2 stMeasure) :
    cnoise W (fun z => a * h₁ z + b * g₁ z) (fun z => a * h₂ z + b * g₂ z) =ᵐ[P]
      (fun ω => (a : ℂ) * cnoise W h₁ h₂ ω + (b : ℂ) * cnoise W g₁ g₂ ω) := by
  filter_upwards [hW.linear_ae false a b h₁ g₁ hh₁ hg₁,
    hW.linear_ae true a b h₁ g₁ hh₁ hg₁,
    hW.linear_ae false a b h₂ g₂ hh₂ hg₂,
    hW.linear_ae true a b h₂ g₂ hh₂ hg₂] with ω h1 h2 h3 h4
  apply Complex.ext <;> simp only [cnoise, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    h1, h2, h3, h4] <;> ring

private def brownOUWeight (L : ℝ) (k : ℤ) (t : ℝ) : C(Icc (0 : ℝ) t, ℝ) :=
  ⟨fun u => Real.exp (-(jp (k / L) ^ 2) * (t - u)), by fun_prop⟩

private def integratedBrownKer (L : ℝ) (k : ℤ) (t : ℝ) (j : Bool) : ℝ × ℝ → ℝ :=
  fun z => ∫ u, brownOUWeight L k t u * brownKer L k u j z
    ∂(volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val

private def ouNoiseKer (L : ℝ) (k : ℤ) (t : ℝ) (j : Bool) : ℝ × ℝ → ℝ :=
  fun z => Real.sqrt 2 * brownKer L k t j z +
    (-Real.sqrt 2 * jp (k / L) ^ 2) * integratedBrownKer L k t j z

private theorem memLp_ouNoiseKer (L : ℝ) (k : ℤ) (t : ℝ) (j : Bool) :
    MemLp (ouNoiseKer L k t j) 2 stMeasure := by
  exact ((memLp_brownKer L k t j).const_mul (Real.sqrt 2)).add
    ((memLp_integrated_brownKer L k t (brownOUWeight L k t) j).const_mul _)

private theorem ouMode_ae_eq_cnoise (hW : IsIsonormalPair P W) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    (fun ω => ouMode L W k ω t) =ᵐ[P]
      cnoise W (ouNoiseKer L k t false) (ouNoiseKer L k t true) := by
  have hi := brownMode_wienerFubini hW L hL k t (brownOUWeight L k t)
  have hc := cnoise_linear_ae hW (Real.sqrt 2) (-Real.sqrt 2 * jp (k / L) ^ 2)
    (brownKer L k t false) (brownKer L k t true)
    (integratedBrownKer L k t false) (integratedBrownKer L k t true)
    (memLp_brownKer L k t false) (memLp_brownKer L k t true)
    (memLp_integrated_brownKer L k t (brownOUWeight L k t) false)
    (memLp_integrated_brownKer L k t (brownOUWeight L k t) true)
  filter_upwards [(hW.brownMode_spec L hL).2.1 k t ht, hi, hc] with ω hβ hI hC
  change cnoise W (ouNoiseKer L k t false) (ouNoiseKer L k t true) ω = _ at hC
  rw [hC]
  rw [ouMode, hβ]
  change (∫ u : Icc (0 : ℝ) t, (brownOUWeight L k t u : ℂ) *
    brownMode L W k ω u ∂(volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val) =
      cnoise W (integratedBrownKer L k t false) (integratedBrownKer L k t true) ω at hI
  rw [← hI]
  change _ = _ + _ * ∫ u : Icc (0 : ℝ) t,
    (Real.exp (-(jp (k / L) ^ 2) * (t - u)) : ℂ) * brownMode L W k ω u
    ∂(volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val
  rw [compact_time_integral t ht (fun u =>
    (Real.exp (-(jp (k / L) ^ 2) * (t - u)) : ℂ) * brownMode L W k ω u)]
  push_cast
  ring

private theorem hasGaussianLaw_reIm_cnoise (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) (j : Bool) :
    HasGaussianLaw (fun ω => reIm j (cnoise W h g ω)) P := by
  cases j
  · exact hW.isGaussianProcess.hasGaussianLaw_fun_sub
      (s := (false, ⟨h, hh⟩)) (t := (true, ⟨g, hg⟩))
  · exact hW.isGaussianProcess.hasGaussianLaw_fun_add
      (s := (true, ⟨h, hh⟩)) (t := (false, ⟨g, hg⟩))

private theorem integral_reIm_cnoise (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) (j : Bool) :
    (∫ ω, reIm j (cnoise W h g ω) ∂P) = 0 := by
  have h1 (i : Bool) : Integrable (W i h) P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval (i, ⟨h, hh⟩)).integrable
  have h2 (i : Bool) : Integrable (W i g) P :=
    (hW.isGaussianProcess.hasGaussianLaw_eval (i, ⟨g, hg⟩)).integrable
  cases j
  · change (∫ ω, W false h ω - W true g ω ∂P) = 0
    rw [integral_sub (h1 false) (h2 true), hW.integral_eq_zero _ _ hh,
      hW.integral_eq_zero _ _ hg, sub_zero]
  · change (∫ ω, W true h ω + W false g ω ∂P) = 0
    rw [integral_add (h1 true) (h2 false), hW.integral_eq_zero _ _ hh,
      hW.integral_eq_zero _ _ hg, add_zero]

private theorem integral_reIm_cnoise_sq (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    (∫ ω, reIm false (cnoise W h g ω) ^ 2 ∂P) =
      ∫ ω, reIm true (cnoise W h g ω) ^ 2 ∂P := by
  have hr := (hasGaussianLaw_reIm_cnoise hW h g hh hg false).memLp_two
  have hi := (hasGaussianLaw_reIm_cnoise hW h g hh hg true).memLp_two
  have hf : MemLp (cnoise W h g) 2 P := memLp_re_im_iff.mp ⟨hr, hi⟩
  have hz := congrArg Complex.re (hW.integral_cnoise_mul h g h g hh hg hh hg).2
  have hz := (integral_re (hf.integrable_mul hf)).trans hz
  simp only [RCLike.re_eq_complex_re, Pi.mul_apply, Complex.mul_re, Complex.zero_re] at hz
  change (∫ ω, reIm false (cnoise W h g ω) * reIm false (cnoise W h g ω) -
    reIm true (cnoise W h g ω) * reIm true (cnoise W h g ω) ∂P) = 0 at hz
  rw [integral_sub
    (f := fun ω => reIm false (cnoise W h g ω) * reIm false (cnoise W h g ω))
    (g := fun ω => reIm true (cnoise W h g ω) * reIm true (cnoise W h g ω))
    (hr.integrable_mul hr) (hi.integrable_mul hi)] at hz
  simpa only [pow_two] using sub_eq_zero.mp hz

private theorem gaussian_reIm_ouMode (hW : IsIsonormalPair P W) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) (j : Bool) :
    HasGaussianLaw (fun ω => reIm j (ouMode L W k ω t)) P := by
  apply (hasGaussianLaw_reIm_cnoise hW _ _
    (memLp_ouNoiseKer L k t false) (memLp_ouNoiseKer L k t true) j).congr
  filter_upwards [ouMode_ae_eq_cnoise hW L hL k t ht] with ω hω
  exact congrArg (reIm j) hω.symm

private theorem mean_reIm_ouMode (hW : IsIsonormalPair P W) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) (j : Bool) :
    (∫ ω, reIm j (ouMode L W k ω t) ∂P) = 0 := by
  have he : (fun ω => reIm j (ouMode L W k ω t)) =ᵐ[P]
      (fun ω => reIm j (cnoise W (ouNoiseKer L k t false) (ouNoiseKer L k t true) ω)) :=
    (ouMode_ae_eq_cnoise hW L hL k t ht).fun_comp (reIm j)
  rw [integral_congr_ae he]
  exact integral_reIm_cnoise hW _ _ (memLp_ouNoiseKer L k t false)
    (memLp_ouNoiseKer L k t true) j

private theorem variance_reIm_ouMode (hW : IsIsonormalPair P W) (L : ℝ) (hL : 0 < L)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) (j : Bool) :
    Var[fun ω => reIm j (ouMode L W k ω t); P] =
      (1 - Real.exp (-2 * jp (k / L) ^ 2 * t)) / jp (k / L) ^ 2 := by
  have hr := (gaussian_reIm_ouMode hW L hL k t ht false).memLp_two
  have hi := (gaussian_reIm_ouMode hW L hL k t ht true).memLp_two
  have he (b : Bool) : (∫ ω, reIm b (ouMode L W k ω t) ^ 2 ∂P) =
      ∫ ω, reIm b (cnoise W (ouNoiseKer L k t false) (ouNoiseKer L k t true) ω) ^ 2 ∂P :=
    integral_congr_ae ((ouMode_ae_eq_cnoise hW L hL k t ht).fun_comp
      (fun z => reIm b z ^ 2))
  have heq : (∫ ω, reIm false (ouMode L W k ω t) ^ 2 ∂P) =
      ∫ ω, reIm true (ouMode L W k ω t) ^ 2 ∂P := by
    rw [he false, he true]
    exact integral_reIm_cnoise_sq hW _ _ (memLp_ouNoiseKer L k t false)
      (memLp_ouNoiseKer L k t true)
  have hn := hW.integral_norm_ouMode_sq L hL k t ht
  have hp (z : ℂ) : ‖z‖ ^ 2 = reIm false z ^ 2 + reIm true z ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, reIm, Bool.false_eq_true, ↓reduceIte]
    ring
  simp_rw [hp] at hn
  rw [integral_add hr.integrable_sq hi.integrable_sq, heq, mul_div_assoc] at hn
  rw [variance_of_integral_eq_zero (gaussian_reIm_ouMode hW L hL k t ht j).aemeasurable
    (mean_reIm_ouMode hW L hL k t ht j)]
  cases j
  · rw [heq]
    linarith
  · linarith

private theorem continuous_weighted_time_integral (t : ℝ) (a : C(Icc (0 : ℝ) t, ℝ)) :
    Continuous (fun f : C(Icc (0 : ℝ) t, ℝ) => ∫ u, a u * f u
      ∂(volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val) := by
  let E := Icc (0 : ℝ) t
  let m : Measure E := (volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val
  have he (f : C(E, ℝ)) : (∫ u, ((ContinuousMap.toLp 1 m ℝ) (a * f)) u ∂m) =
      ∫ u, a u * f u ∂m := integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) m (𝕜 := ℝ) (a * f))
  have hc : Continuous (fun f : C(E, ℝ) =>
      ∫ u, ((ContinuousMap.toLp 1 m ℝ) (a * f)) u ∂m) :=
    continuous_integral.comp ((ContinuousMap.toLp 1 m ℝ).continuous.comp
      (continuous_const.mul continuous_id))
  simpa only [he] using hc

omit [MeasurableSpace Ω] in
private theorem reIm_ouMode_formula (L : ℝ) (k : ℤ) (t : ℝ) (ht : 0 ≤ t) (j : Bool)
    (ω : Ω) : reIm j (ouMode L W k ω t) = Real.sqrt 2 *
      (realBrownPath L t W (k, j) ω ⟨t, ht, le_rfl⟩ - jp (k / L) ^ 2 *
        ∫ u, brownOUWeight L k t u * realBrownPath L t W (k, j) ω u
          ∂(volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val) := by
  change _ = Real.sqrt 2 * (reIm j (brownMode L W k ω t) - jp (k / L) ^ 2 *
    ∫ u : Icc (0 : ℝ) t, Real.exp (-(jp (k / L) ^ 2) * (t - u)) *
      reIm j (brownMode L W k ω u) ∂(volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val)
  rw [compact_time_integral t ht (fun u =>
    Real.exp (-(jp (k / L) ^ 2) * (t - u)) * reIm j (brownMode L W k ω u))]
  have hc : Continuous (fun u : ℝ => (Real.exp (-(jp (k / L) ^ 2) * (t - u)) : ℂ) *
      brownMode L W k ω u) := by fun_prop
  cases j
  · have he := Complex.reCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    change (∫ u in (0 : ℝ)..t, ((Real.exp (-(jp (k / L) ^ 2) * (t - u)) : ℂ) *
      brownMode L W k ω u).re) = _ at he
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.reCLM_apply] at he
    simp only [ouMode, reIm, Bool.false_eq_true, ↓reduceIte, Complex.mul_re,
      Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← he]
  · have he := Complex.imCLM.intervalIntegral_comp_comm (hc.intervalIntegrable (μ := volume) 0 t)
    change (∫ u in (0 : ℝ)..t, ((Real.exp (-(jp (k / L) ^ 2) * (t - u)) : ℂ) *
      brownMode L W k ω u).im) = _ at he
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.imCLM_apply] at he
    simp only [ouMode, reIm, ↓reduceIte, Complex.mul_im, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← he]

private theorem iIndepFun_reIm_ouMode (hW : IsIsonormalPair P W) (L : ℝ) (hL : 0 < L)
    (t : ℝ) (ht : 0 ≤ t) : iIndepFun (fun q : ℤ × Bool =>
      fun ω => reIm q.2 (ouMode L W q.1 ω t)) P := by
  let m : Measure (Icc (0 : ℝ) t) :=
    (volume.restrict (Icc (0 : ℝ) t)).comap Subtype.val
  let F (q : ℤ × Bool) (f : C(Icc (0 : ℝ) t, ℝ)) := Real.sqrt 2 *
    (f ⟨t, ht, le_rfl⟩ - jp (q.1 / L) ^ 2 * ∫ u, brownOUWeight L q.1 t u * f u ∂m)
  have hF (q : ℤ × Bool) : Measurable (F q) :=
    (continuous_const.mul ((continuous_eval_const _).sub
      (continuous_const.mul
        (continuous_weighted_time_integral t (brownOUWeight L q.1 t))))).measurable
  have hi := (iIndepFun_realBrownPath hW L t hL).comp F hF
  convert hi using 1
  funext q ω
  exact reIm_ouMode_formula L q.1 t ht q.2 ω

/-- Lemma S8.4(c),(d): at each `t ≥ 0`, the `Re z_n(t)`, `Im z_n(t)` are independent
`N(0, (1 - e^{-2λ_n t})/λ_n)`. -/
theorem IsIsonormalPair.map_ouMode (hW : IsIsonormalPair P W) (L t : ℝ) (hL : 0 < L) (ht : 0 ≤ t) :
    P.map (fun ω (q : ℤ × Bool) ↦ reIm q.2 (ouMode L W q.1 ω t)) =
      Measure.infinitePi fun q : ℤ × Bool ↦ gaussianReal 0
        (Real.toNNReal ((1 - Real.exp (-2 * jp (q.1 / L) ^ 2 * t)) / jp (q.1 / L) ^ 2)) := by
  let : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hi := iIndepFun_reIm_ouMode hW L hL t ht
  rw [iIndepFun.map_fun_eq_infinitePi_map₀'
    (X := fun (q : ℤ × Bool) ω => reIm q.2 (ouMode L W q.1 ω t))
    (fun q => (gaussian_reIm_ouMode hW L hL q.1 t ht q.2).aemeasurable) hi]
  congr 1
  funext q
  rw [(gaussian_reIm_ouMode hW L hL q.1 t ht q.2).map_eq_gaussianReal,
    mean_reIm_ouMode hW L hL q.1 t ht q.2, variance_reIm_ouMode hW L hL q.1 t ht q.2]

end GalerkinEquation

/-- Lemma S8.5(a): (8.2) in coordinates. -/
theorem galLan_coord (p L N : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N) (a₀ : GalE L N)
    (w : C(ℝ, GalE L N)) (t : ℝ) (ht : 0 ≤ t) (k : ↥(Periodic.modes L N)) :
    galLan p L N a₀ w t k = a₀ k + w t k - ∫ s in (0 : ℝ)..t,
      ((jp ((k.1 : ℝ) / L) ^ 2 : ℂ) * galLan p L N a₀ w s k +
        Periodic.coeff L k.1 (fun x ↦
          nlsNonlin p (Periodic.ofGalB L N (galEquiv L N (galLan p L N a₀ w s)) x))) := by
  have hU := isLangevinPotential_galPotE p L N hp hL hN
  have he := (isLangevinSol_langevinSol (galPotE p L N) (1 / 2) 0 (galA p L N) p 0 hU a₀ w).2 t ht
  have hc := (continuous_gradient_galPot p L N hp hL hN).comp (galLan p L N a₀ w).continuous
  have hi := (EuclideanSpace.proj k).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 t)
  change (∫ s in (0 : ℝ)..t, (gradient (galPotE p L N) (galLan p L N a₀ w s)) k) =
    (∫ s in (0 : ℝ)..t, gradient (galPotE p L N) (galLan p L N a₀ w s)) k at hi
  have hcoord := congrArg (fun a : GalE L N => a k) he
  change galLan p L N a₀ w t k = a₀ k + w t k -
    (∫ s in (0 : ℝ)..t, gradient (galPotE p L N) (galLan p L N a₀ w s)) k at hcoord
  rw [← hi] at hcoord
  rw [hcoord]
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [gradient_galPotE p L N hp hL]
  rfl

/-- Thm. S8.6 (Galerkin invariance). -/
theorem galLan_invariant (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N) (ht : 0 ≤ t)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (a₀ : Ω' → GalE L N) (B : Ω' → C(ℝ, GalE L N)) (ha₀ : Measurable a₀)
    (hlaw : Q.map a₀ = gibbsLawU (galVol L N) (galPotE p L N)) (hB : IsStdBrownian Q B)
    (hind : IndepFun a₀ B Q) :
    Q.map (fun ω ↦ galLan p L N (a₀ ω) (Real.sqrt 2 • B ω) t) =
      gibbsLawU (galVol L N) (galPotE p L N) := by
  let : (galVol L N).IsAddHaarMeasure := isAddHaarMeasure_galVol L N
  exact langevin_gibbs_invariant (P := Q) (galVol L N) (galPotE p L N) (1 / 2) 0
    (galA p L N) p 0 (isLangevinPotential_galPotE p L N hp hL hN) a₀ B ha₀ hlaw hB hind t ht

private theorem integral_fst_probability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν] {f : X → ℝ} (hf : Measurable f) :
    ∫ q, f q.1 ∂μ.prod ν = ∫ x, f x ∂μ := by
  have hh := integral_map (μ := μ.prod ν) measurable_fst.aemeasurable
    hf.stronglyMeasurable.aestronglyMeasurable
  rw [Measure.map_fst_prod, measure_univ, one_smul] at hh
  exact hh.symm

private theorem brownian_fst {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure ν]
    (B : X → C(ℝ, E)) (hB : IsStdBrownian μ B) :
    IsStdBrownian (μ.prod ν) (fun q => B q.1) := by
  refine ⟨hB.measurable.comp measurable_fst, fun q => hB.zero q.1,
    fun q t => hB.clamp q.1 t, ?_, ?_, ?_⟩
  · constructor
    intro I
    let F : X → I → ℝ := fun x i => inner ℝ (B x i.1.1) i.1.2
    have hF : Measurable F := Measurable.of_eval fun i =>
      ((ContinuousMap.measurable_eval i.1.1).comp hB.measurable).inner_const
    have hG := hB.isGaussianProcess.hasGaussianLaw I
    have he : (μ.prod ν).map (fun q => F q.1) = μ.map F := by
      rw [show (fun q : X × Y => F q.1) = F ∘ Prod.fst from rfl,
        ← Measure.map_map hF measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    refine ⟨(hF.comp measurable_fst).aemeasurable, ?_⟩
    change IsGaussian ((μ.prod ν).map (fun q => F q.1))
    rw [he]
    exact hG.isGaussian_map
  · intro t u
    rw [integral_fst_probability μ ν (f := fun x => inner ℝ (B x t) u)
      (((ContinuousMap.measurable_eval t).comp hB.measurable).inner_const)]
    exact hB.integral_eq_zero t u
  · intro s t u v hs ht
    rw [integral_fst_probability μ ν
      (f := fun x => inner ℝ (B x s) u * inner ℝ (B x t) v)
      ((((ContinuousMap.measurable_eval s).comp hB.measurable).inner_const).mul
        (((ContinuousMap.measurable_eval t).comp hB.measurable).inner_const))]
    exact hB.integral_mul s t u v hs ht

private theorem measurable_toGalE (L N : ℝ) :
    Measurable (fun φ : C(ℝ, ℂ) => toGalE L N (Periodic.coeffVec L φ)) :=
  (galEquiv L N).symm.continuous.measurable.comp
    (Measurable.of_eval fun k => (Periodic.continuous_coeff L k.1).measurable)

private theorem map_toGalE_trunc (p L N : ℝ) (hp : 1 < p) (hL : 0 < L) :
    (Periodic.truncGibbs p L N).map (fun φ => toGalE L N (Periodic.coeffVec L φ)) =
      gibbsLawU (galVol L N) (galPotE p L N) := by
  have hm : Measurable (fun φ : C(ℝ, ℂ) => Periodic.toGal L N (Periodic.coeffVec L φ)) :=
    Measurable.of_eval fun k => (Periodic.continuous_coeff L k.1).measurable
  rw [show (fun φ => toGalE L N (Periodic.coeffVec L φ)) =
    (galEquiv L N).symm ∘ (fun φ => Periodic.toGal L N (Periodic.coeffVec L φ)) from rfl,
    ← Measure.map_map (galEquiv L N).symm.continuous.measurable hm,
    Periodic.map_toGal_truncGibbs p hp L hL N, map_galGibbs_galEquiv p L N hp hL]

private theorem galLanSol_trunc_law (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hN : 0 < N) (ht : 0 ≤ t) :
    (noiseP.prod (Periodic.truncGibbs p L N)).map (fun q => galLanSol p L N q t) =
        gibbsLawU (galVol L N) (galPotE p L N) ∧
      (noiseP.prod (Periodic.truncGibbs p L N)).map
        (fun q => toGalE L N (Periodic.coeffVec L q.2)) =
          gibbsLawU (galVol L N) (galPotE p L N) := by
  let ρ := Periodic.truncGibbs p L N
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let : IsProbabilityMeasure ρ := (Periodic.truncGibbs_tendsto_gibbs p hp L hL).1 N
  let Q := noiseP.prod ρ
  let : IsProbabilityMeasure Q := inferInstance
  let a₀ : NoiseSpace × C(ℝ, ℂ) → GalE L N := fun q => toGalE L N (Periodic.coeffVec L q.2)
  let B : NoiseSpace × C(ℝ, ℂ) → C(ℝ, GalE L N) := fun q => galBrown L N stdNoise q.1
  have hA := measurable_toGalE L N
  have hAm : Measurable a₀ := hA.comp measurable_snd
  have hBrown := (isIsonormalPair_stdNoise.isStdBrownian_galBrown L N hL).1
  have hB : IsStdBrownian Q B := brownian_fst noiseP ρ (galBrown L N stdNoise) hBrown
  have hAlaw : Q.map a₀ = gibbsLawU (galVol L N) (galPotE p L N) := by
    change (noiseP.prod ρ).map ((fun φ => toGalE L N (Periodic.coeffVec L φ)) ∘ Prod.snd) = _
    rw [← Measure.map_map hA measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
    exact map_toGalE_trunc p L N hp hL
  have hind : IndepFun a₀ B Q := (indepFun_prod (μ := noiseP) (ν := ρ) hBrown.measurable hA).symm
  have hlaw := galLan_invariant p L N t hp hL hN ht Q a₀ B hAm hAlaw hB hind
  exact ⟨hlaw, hAlaw⟩

private theorem measurable_langevin_random {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (a : X → E) (B : X → C(ℝ, E))
    (ha : Measurable a) (hB : Measurable B) (t : ℝ) :
    Measurable (fun x => langevinSol U (a x) (Real.sqrt 2 • B x) t) := by
  exact (ContinuousMap.measurable_eval t).comp
    ((continuous_langevinSol U cU CU A m KU hU).measurable.comp
      (ha.prodMk (hB.const_smul (Real.sqrt 2))))

private theorem measurable_galLanSol (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N) :
    Measurable (fun q => galLanSol p L N q t) := by
  exact measurable_langevin_random (galPotE p L N) (1 / 2) 0 (galA p L N) p 0
    (isLangevinPotential_galPotE p L N hp hL hN)
    (fun q : NoiseSpace × C(ℝ, ℂ) => toGalE L N (Periodic.coeffVec L q.2))
    (fun q => galBrown L N stdNoise q.1)
    ((measurable_toGalE L N).comp measurable_snd)
    (((isIsonormalPair_stdNoise.isStdBrownian_galBrown L N hL).1.measurable).comp measurable_fst) t

/-- Cor. S8.7 (the weighted identity on the common Gaussian field):
`𝔼[ς_N(Φ) υ(a(t))] = 𝔼[ς_N(Φ) υ(a₀)] = ∫ υ dν_N`. -/
theorem galerkin_weighted_identity (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N)
    (ht : 0 ≤ t) (υ : GalE L N → ℝ) (hυ : Measurable υ) (C : ℝ) (hb : ∀ a, |υ a| ≤ C) :
    ∫ q, ((Periodic.galZ p L N)⁻¹ * Real.exp (-gibbsPotential p L (Periodic.proj L N q.2))) *
        υ (galLanSol p L N q t) ∂(noiseP.prod (gff L)) =
        ∫ a, υ a ∂(gibbsLawU (galVol L N) (galPotE p L N)) ∧
      ∫ q, ((Periodic.galZ p L N)⁻¹ * Real.exp (-gibbsPotential p L (Periodic.proj L N q.2))) *
        υ (toGalE L N (Periodic.coeffVec L q.2)) ∂(noiseP.prod (gff L)) =
        ∫ a, υ a ∂(gibbsLawU (galVol L N) (galPotE p L N)) := by
  have _ := hb
  let : IsProbabilityMeasure (gff L) := isProbabilityMeasure_gff L hL
  let ρ := Periodic.truncGibbs p L N
  let Q := noiseP.prod ρ
  let a₀ : NoiseSpace × C(ℝ, ℂ) → GalE L N := fun q => toGalE L N (Periodic.coeffVec L q.2)
  have hAm : Measurable a₀ := (measurable_toGalE L N).comp measurable_snd
  have hqm := measurable_galLanSol p L N t hp hL hN
  have hlaw := (galLanSol_trunc_law p L N t hp hL hN ht).1
  have hAlaw := (galLanSol_trunc_law p L N t hp hL hN ht).2
  have hIt := integral_map (μ := Q) hqm.aemeasurable hυ.stronglyMeasurable.aestronglyMeasurable
  have hI0 := integral_map (μ := Q) hAm.aemeasurable hυ.stronglyMeasurable.aestronglyMeasurable
  rw [hlaw] at hIt
  rw [hAlaw] at hI0
  let d : C(ℝ, ℂ) → ℝ := fun φ => (Periodic.galZ p L N)⁻¹ *
    Real.exp (-gibbsPotential p L (Periodic.proj L N φ))
  have hd : Measurable d := measurable_const.mul (Real.measurable_exp.comp
    (((continuous_gibbsPotential p L hp).measurable.comp
      (Periodic.continuous_proj L N).measurable).neg))
  have hd0 (φ : C(ℝ, ℂ)) : 0 ≤ d φ := by
    apply mul_nonneg (inv_nonneg.mpr (Periodic.galZ_pos p hp L hL N).1.le)
    exact (Real.exp_pos _).le
  have hQ : Q = (noiseP.prod (gff L)).withDensity (fun q => ENNReal.ofReal (d q.2)) :=
    prod_withDensity_right (ENNReal.measurable_ofReal.comp hd)
  have hw (f : NoiseSpace × C(ℝ, ℂ) → ℝ) : ∫ q, d q.2 * f q ∂(noiseP.prod (gff L)) =
      ∫ q, f q ∂Q := by
    rw [hQ]
    have hh := integral_withDensity_eq_integral_toReal_smul
      (μ := noiseP.prod (gff L))
      (f := fun q => ENNReal.ofReal (d q.2))
      (ENNReal.measurable_ofReal.comp (hd.comp measurable_snd))
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
    rw [hh]
    apply integral_congr_ae
    exact ae_of_all _ fun q => by
      dsimp only
      rw [ENNReal.toReal_ofReal (hd0 q.2), smul_eq_mul]
  exact ⟨(hw _).trans hIt.symm, (hw _).trans hI0.symm⟩

end InfiniteVolume.Stochastic
