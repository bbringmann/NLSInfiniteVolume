module

public import InfiniteVolume.Periodic.GalerkinGibbs
public import InfiniteVolume.Periodic.Measures
import InfiniteVolume.Gibbs.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-!
# TruncatedGibbs

Truncated Gibbs measures: Lemmas 7.3 and 7.4 of `docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `μ_{L,N} = 𝒵_N⁻¹ e^{-V(P_N φ)} g_L` (Lemma 7.3). -/
noncomputable def truncGibbs (p L N : ℝ) : Measure C(ℝ, ℂ) :=
  (gff L).withDensity fun φ ↦
    ENNReal.ofReal ((galZ p L N)⁻¹ * Real.exp (-gibbsPotential p L (proj L N φ)))

private lemma truncGibbs_potential_nonneg (p L : ℝ) (hp : 1 < p) (_hL : 0 < L)
    (φ : C(ℝ, ℂ)) : 0 ≤ gibbsPotential p L φ := by
  unfold gibbsPotential
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity)
  intro x hx
  positivity

private lemma continuous_ofGalB (L N : ℝ) :
    Continuous (fun a : GalSpace L N => ofGalB L N a) := by
  have hExt : Continuous (fun a : GalSpace L N => galExt L N a) := by
    apply continuous_pi
    intro k
    by_cases hk : k ∈ modes L N
    · simp only [galExt, dite_eq_left hk]
      exact continuous_apply (⟨k, hk⟩ : ↥(modes L N))
    · simp only [galExt, dite_eq_right hk]
      exact continuous_const
  change Continuous (fun a : GalSpace L N =>
    ∑ k ∈ modes L N, galExt L N a k • modeB L k)
  exact continuous_finsetSum (modes L N) fun k _ =>
    ((continuous_apply k).comp hExt).smul continuous_const

private lemma continuous_galPotential (p L N : ℝ) (hp : 1 < p) :
    Continuous (fun a : GalSpace L N =>
      gibbsPotential p L (ofGalB L N a).toContinuousMap) := by
  have h_eval : Continuous (fun z : GalSpace L N × ℝ => ofGalB L N z.1 z.2) :=
    continuous_eval.comp ((continuous_ofGalB L N).prodMap continuous_id)
  have h_integrand : Continuous (fun z : GalSpace L N × ℝ => ‖ofGalB L N z.1 z.2‖ ^ (p + 1)) :=
    h_eval.norm.rpow continuous_const (by
      intro z
      right
      linarith)
  unfold gibbsPotential
  exact continuous_const.mul <|
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      h_integrand 0 (2 * Real.pi * L)

private lemma continuous_galDensity (p L N : ℝ) (hp : 1 < p) :
    Continuous (fun a : GalSpace L N =>
      ENNReal.ofReal ((galZ p L N)⁻¹ *
        Real.exp (-gibbsPotential p L (ofGalB L N a).toContinuousMap))) := by
  exact ENNReal.continuous_ofReal.comp <|
    continuous_const.mul <| Real.continuous_exp.comp (continuous_galPotential p L N hp).neg

private lemma toGal_coeffVec_continuous (L N : ℝ) :
    Continuous (fun φ : C(ℝ, ℂ) => toGal L N (coeffVec L φ)) := by
  change Continuous (fun φ : C(ℝ, ℂ) => fun k : ↥(modes L N) => coeff L k.1 φ)
  exact continuous_pi fun k => continuous_coeff L k.1

private lemma ofGalB_toGal_coeffVec (L N : ℝ) (φ : C(ℝ, ℂ)) :
    (ofGalB L N (toGal L N (coeffVec L φ))).toContinuousMap = proj L N φ := by
  change (synthB L (modes L N) (galExt L N (toGal L N (coeffVec L φ)))).toContinuousMap =
    (synthB L (modes L N) (fun k => coeff L k φ)).toContinuousMap
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  simp only [galExt, toGal, coeffVec, dite_eq_left hk]

private lemma measurable_map_withDensity_comp {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (T : α → β) (hT : Measurable T)
    (f : β → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity (fun x => f (T x))).map T = (μ.map T).withDensity f := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply f hs,
    withDensity_apply (fun x => f (T x)) (hs.preimage hT)]
  exact (MeasureTheory.setLIntegral_map hs hf hT).symm

private noncomputable def truncExp (p L : ℝ) (m : ℕ) (φ : C(ℝ, ℂ)) : ℝ :=
  Real.exp (-gibbsPotential p L (proj L (2 ^ m) φ))

private noncomputable def gibbsExp (p L : ℝ) (φ : C(ℝ, ℂ)) : ℝ :=
  Real.exp (-gibbsPotential p L φ)

private noncomputable def truncExpAbsDiff (p L : ℝ) (m : ℕ) (φ : C(ℝ, ℂ)) : ℝ :=
  |truncExp p L m φ - gibbsExp p L φ|

private noncomputable def truncExpL1 (p L : ℝ) (m : ℕ) : ℝ :=
  ∫ φ, truncExpAbsDiff p L m φ ∂gff L

private lemma continuous_truncExp (p L : ℝ) (hp : 1 < p) (m : ℕ) :
    Continuous (truncExp p L m) := by
  exact Real.continuous_exp.comp <| (continuous_gibbsPotential p L hp).neg.comp <|
    continuous_proj L (2 ^ m)

private lemma continuous_gibbsExp (p L : ℝ) (hp : 1 < p) : Continuous (gibbsExp p L) := by
  exact Real.continuous_exp.comp (continuous_gibbsPotential p L hp).neg

private lemma ae_tendsto_truncExp (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    ∀ᵐ φ : C(ℝ, ℂ) ∂gff L,
      Tendsto (fun m => truncExp p L m φ) atTop (𝓝 (gibbsExp p L φ)) := by
  filter_upwards [ae_tendstoUniformly_proj L hL] with φ hφ
  have hproj : Tendsto (fun m : ℕ => proj L (2 ^ m) φ) atTop (𝓝 φ) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly hφ.2.tendstoLocallyUniformly
  have hcont := (continuous_gibbsExp p L hp).tendsto φ
  simpa only [truncExp, gibbsExp, Function.comp_def] using hcont.comp hproj

private lemma tendsto_truncExpL1 (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    Tendsto (truncExpL1 p L) atTop (𝓝 0) := by
  have hfinite : IsFiniteMeasure (gff L) := by
    refine ⟨?_⟩
    rw [isProbabilityMeasure_iff.mp (isProbabilityMeasure_gff L hL)]
    norm_num
  have hcont (m : ℕ) : Continuous (truncExpAbsDiff p L m) := by
    exact continuous_abs.comp ((continuous_truncExp p L hp m).sub (continuous_gibbsExp p L hp))
  have hlim : ∀ᵐ φ : C(ℝ, ℂ) ∂gff L,
      Tendsto (fun m => truncExpAbsDiff p L m φ) atTop (𝓝 0) := by
    filter_upwards [ae_tendsto_truncExp p L hp hL] with φ hφ
    have hsub : Tendsto (fun m => truncExp p L m φ - gibbsExp p L φ) atTop
        (𝓝 (gibbsExp p L φ - gibbsExp p L φ)) := by
      exact hφ.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => gibbsExp p L φ) atTop
        (𝓝 (gibbsExp p L φ)))
    have hsub0 : Tendsto (fun m => truncExp p L m φ - gibbsExp p L φ) atTop (𝓝 0) := by
      simpa only [sub_self] using hsub
    have habs := (continuous_abs.tendsto (0 : ℝ)).comp hsub0
    simpa only [truncExpAbsDiff, Function.comp_def, abs_zero] using habs
  have hdom (m : ℕ) : ∀ φ, ‖truncExpAbsDiff p L m φ‖ ≤ 1 := by
    intro φ
    have hfnn := Real.exp_nonneg (-gibbsPotential p L (proj L (2 ^ m) φ))
    have hgnn := Real.exp_nonneg (-gibbsPotential p L φ)
    have hf1 : truncExp p L m φ ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (truncGibbs_potential_nonneg p L hp hL _)
    have hg1 : gibbsExp p L φ ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (truncGibbs_potential_nonneg p L hp hL φ)
    have hft0 : 0 ≤ truncExp p L m φ := hfnn
    have hgt0 : 0 ≤ gibbsExp p L φ := hgnn
    have habs : |truncExp p L m φ - gibbsExp p L φ| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hft0, hgt0, hf1, hg1]
    simpa only [truncExpAbsDiff, Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)] using habs
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun m φ => truncExpAbsDiff p L m φ) (f := fun _ : C(ℝ, ℂ) => (0 : ℝ))
    (bound := fun _ => 1) (F_measurable := fun m => (hcont m).aestronglyMeasurable)
    (bound_integrable := @integrable_const _ ℝ _ (gff L) inferInstance hfinite 1)
    (h_bound := fun m => ae_of_all (gff L) (hdom m)) (h_lim := hlim)
  change Tendsto (fun m => ∫ φ, truncExpAbsDiff p L m φ ∂gff L) atTop (𝓝 0)
  simpa only [integral_zero] using hDCT

private lemma truncGibbs_isProbability (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) : IsProbabilityMeasure (truncGibbs p L N) := by
  have hZpos := (galZ_pos p hp L hL N).1
  let F : C(ℝ, ℂ) → ℝ := fun φ => Real.exp (-gibbsPotential p L (proj L N φ))
  have hFcont : Continuous F := by
    exact Real.continuous_exp.comp <| (continuous_gibbsPotential p L hp).neg.comp <|
      continuous_proj L N
  have hfinite : IsFiniteMeasure (gff L) := by
    refine ⟨?_⟩
    rw [isProbabilityMeasure_iff.mp (isProbabilityMeasure_gff L hL)]
    norm_num
  have hFnonneg : ∀ φ, 0 ≤ F φ := fun φ => Real.exp_nonneg _
  have hFle : ∀ φ, F φ ≤ 1 := by
    intro φ
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (truncGibbs_potential_nonneg p L hp hL (proj L N φ))
  have hFint : Integrable F (gff L) := by
    apply @Integrable.of_bound _ ℝ _ inferInstance (gff L) hfinite F
      hFcont.aestronglyMeasurable 1
    filter_upwards with φ
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hFnonneg φ)] using hFle φ
  have hFlint : (∫⁻ φ, ENNReal.ofReal (F φ) ∂gff L) = ENNReal.ofReal (galZ p L N) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ hFnonneg)]
    rfl
  have hconstant : (∫⁻ φ, ENNReal.ofReal ((galZ p L N)⁻¹ * F φ) ∂gff L) =
      ENNReal.ofReal ((galZ p L N)⁻¹) * ∫⁻ φ, ENNReal.ofReal (F φ) ∂gff L := by
    calc
      _ = ∫⁻ φ, ENNReal.ofReal ((galZ p L N)⁻¹) * ENNReal.ofReal (F φ) ∂gff L := by
        apply lintegral_congr
        intro φ
        rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le)]
      _ = _ := lintegral_const_mul _ (ENNReal.measurable_ofReal.comp hFcont.measurable)
  have hmass : (truncGibbs p L N) Set.univ = 1 := by
    rw [truncGibbs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      (∫⁻ φ, ENNReal.ofReal ((galZ p L N)⁻¹ * F φ) ∂gff L) =
          ENNReal.ofReal ((galZ p L N)⁻¹) * ENNReal.ofReal (galZ p L N) := by
        rw [hconstant, hFlint]
      _ = 1 := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le)]
        rw [inv_mul_cancel₀ hZpos.ne']
        norm_num
  exact isProbabilityMeasure_iff.mpr hmass

private lemma gff_finite (L : ℝ) (hL : 0 < L) : IsFiniteMeasure (gff L) := by
  refine ⟨?_⟩
  rw [isProbabilityMeasure_iff.mp (isProbabilityMeasure_gff L hL)]
  norm_num

private lemma integrable_finite_of_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (hfinite : IsFiniteMeasure μ) (f : α → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ x, ‖f x‖ ≤ C) : Integrable f μ := by
  exact @Integrable.of_bound α ℝ _ inferInstance μ hfinite f hf.aestronglyMeasurable C
    (ae_of_all μ hbound)

private lemma integral_withDensity_ofReal {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (r : α → ℝ) (hr : Measurable r) (hr_nonneg : ∀ x, 0 ≤ r x) (h : α → ℝ) :
    ∫ x, h x ∂μ.withDensity (fun x => ENNReal.ofReal (r x)) =
      ∫ x, r x * h x ∂μ := by
  have hden : Measurable (fun x => ENNReal.ofReal (r x)) :=
    ENNReal.measurable_ofReal.comp hr
  have htop : ∀ᵐ x ∂μ, ENNReal.ofReal (r x) < ⊤ :=
    ae_of_all μ fun x => ENNReal.ofReal_lt_top
  calc
    _ = ∫ x, (ENNReal.ofReal (r x)).toReal • h x ∂μ :=
      integral_withDensity_eq_integral_toReal_smul hden htop h
    _ = ∫ x, r x * h x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      rw [ENNReal.toReal_ofReal (hr_nonneg x), smul_eq_mul]

private lemma tendsto_galZ (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    Tendsto (fun m : ℕ => galZ p L (2 ^ m)) atTop (𝓝 (gibbsZ p L)) := by
  have hlim : ∀ᵐ φ : C(ℝ, ℂ) ∂gff L,
      Tendsto (fun m => truncExp p L m φ) atTop (𝓝 (gibbsExp p L φ)) :=
    ae_tendsto_truncExp p L hp hL
  have hbound (m : ℕ) : ∀ φ : C(ℝ, ℂ), ‖truncExp p L m φ‖ ≤ 1 := by
    intro φ
    change ‖Real.exp (-gibbsPotential p L (proj L (2 ^ m) φ))‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)]
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (truncGibbs_potential_nonneg p L hp hL _)
  have hDCT := MeasureTheory.tendsto_integral_of_dominated_convergence
    (F := fun m φ => truncExp p L m φ) (f := gibbsExp p L)
    (bound := fun _ => 1)
    (F_measurable := fun m => (continuous_truncExp p L hp m).aestronglyMeasurable)
    (bound_integrable := @integrable_const _ ℝ _ (gff L) inferInstance (gff_finite L hL) 1)
    (h_bound := fun m => ae_of_all (gff L) (hbound m)) (h_lim := hlim)
  change Tendsto (fun m => ∫ φ, truncExp p L m φ ∂gff L) atTop (𝓝 (gibbsZ p L))
  simpa only [galZ, gibbsZ, truncExp, gibbsExp] using hDCT

private lemma trunc_density_L1_bound (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (m : ℕ) (hz : 0 < gibbsZ p L) (hzN : 0 < galZ p L (2 ^ m)) :
    ∫ φ, |(galZ p L (2 ^ m))⁻¹ * truncExp p L m φ -
      (gibbsZ p L)⁻¹ * gibbsExp p L φ| ∂gff L ≤
      2 * (galZ p L (2 ^ m))⁻¹ * truncExpL1 p L m := by
  let z := gibbsZ p L
  let zN := galZ p L (2 ^ m)
  let A := zN⁻¹
  let C := z⁻¹
  let K := A * |z - zN| * C
  have hA : 0 ≤ A := inv_nonneg.mpr hzN.le
  have hC : 0 ≤ C := inv_nonneg.mpr hz.le
  have hn0 (φ : C(ℝ, ℂ)) : 0 ≤ truncExp p L m φ := Real.exp_nonneg _
  have hn1 (φ : C(ℝ, ℂ)) : truncExp p L m φ ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (truncGibbs_potential_nonneg p L hp hL _)
  have hg0 (φ : C(ℝ, ℂ)) : 0 ≤ gibbsExp p L φ := Real.exp_nonneg _
  have hg1 (φ : C(ℝ, ℂ)) : gibbsExp p L φ ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (truncGibbs_potential_nonneg p L hp hL φ)
  have hfncont : Continuous (fun φ : C(ℝ, ℂ) => truncExp p L m φ) :=
    continuous_truncExp p L hp m
  have hgcont : Continuous (gibbsExp p L) := continuous_gibbsExp p L hp
  have hfnint : Integrable (truncExp p L m) (gff L) :=
    integrable_finite_of_bound (gff L) (gff_finite L hL) _ hfncont.measurable 1
      (fun φ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hn0 φ)]
        exact hn1 φ)
  have hgint : Integrable (gibbsExp p L) (gff L) :=
    integrable_finite_of_bound (gff L) (gff_finite L hL) _ hgcont.measurable 1
      (fun φ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg0 φ)]
        exact hg1 φ)
  have hdelta0 : 0 ≤ truncExpL1 p L m := by
    rw [truncExpL1]
    exact integral_nonneg fun φ => abs_nonneg _
  have hdeltaInt : Integrable (truncExpAbsDiff p L m) (gff L) := by
    have hcont : Continuous (truncExpAbsDiff p L m) :=
      continuous_abs.comp (hfncont.sub hgcont)
    apply integrable_finite_of_bound (gff L) (gff_finite L hL) _ hcont.measurable 1
    intro φ
    change |truncExpAbsDiff p L m φ| ≤ 1
    simp only [truncExpAbsDiff, abs_abs]
    rw [abs_le]
    constructor <;> nlinarith only [hn0 φ, hn1 φ, hg0 φ, hg1 φ]
  have hzDiff : |z - zN| ≤ truncExpL1 p L m := by
    change |(∫ φ, gibbsExp p L φ ∂gff L) -
      (∫ φ, truncExp p L m φ ∂gff L)| ≤
      ∫ φ, |truncExp p L m φ - gibbsExp p L φ| ∂gff L
    rw [← integral_sub hgint hfnint]
    simpa only [abs_sub_comm] using abs_integral_le_integral_abs
  have hcoeff : |A - C| = A * |z - zN| * C := by
    have hraw : A - C = A * (z - zN) * C := by
      dsimp [A, C, z, zN]
      field_simp [hz.ne', hzN.ne']
    rw [hraw, abs_mul, abs_mul, abs_of_nonneg hA, abs_of_nonneg hC]
  have hpoint (φ : C(ℝ, ℂ)) :
      |A * truncExp p L m φ - C * gibbsExp p L φ| ≤
        A * |truncExp p L m φ - gibbsExp p L φ| + K * gibbsExp p L φ := by
    calc
      _ = |A * (truncExp p L m φ - gibbsExp p L φ) +
          (A - C) * gibbsExp p L φ| := by
        congr 1
        ring
      _ ≤ |A * (truncExp p L m φ - gibbsExp p L φ)| +
          |(A - C) * gibbsExp p L φ| := abs_add_le _ _
      _ = _ := by
        rw [abs_mul, abs_of_nonneg hA, abs_mul, hcoeff, abs_of_nonneg (hg0 φ)]
  have hdenCont : Continuous (fun φ : C(ℝ, ℂ) =>
      |A * truncExp p L m φ - C * gibbsExp p L φ|) :=
    continuous_abs.comp ((continuous_const.mul hfncont).sub (continuous_const.mul hgcont))
  have hdenBound : ∀ φ, ‖|A * truncExp p L m φ - C * gibbsExp p L φ|‖ ≤ A + C := by
    intro φ
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_le]
    constructor <;> nlinarith only [hA, hC, hn0 φ, hn1 φ, hg0 φ, hg1 φ]
  have hdenInt : Integrable (fun φ : C(ℝ, ℂ) =>
      |A * truncExp p L m φ - C * gibbsExp p L φ|) (gff L) :=
    integrable_finite_of_bound (gff L) (gff_finite L hL) _ hdenCont.measurable (A + C)
      hdenBound
  have hqCont : Continuous (fun φ : C(ℝ, ℂ) =>
      A * |truncExp p L m φ - gibbsExp p L φ| + K * gibbsExp p L φ) :=
    (continuous_const.mul (continuous_abs.comp (hfncont.sub hgcont))).add
      (continuous_const.mul hgcont)
  have hqBound : ∀ φ, ‖A * |truncExp p L m φ - gibbsExp p L φ| +
      K * gibbsExp p L φ‖ ≤ A + K := by
    intro φ
    have hK : 0 ≤ K := by dsimp [K]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg
      (mul_nonneg hA (abs_nonneg _)) (mul_nonneg hK (hg0 φ)))]
    have hdeltaφ : |truncExp p L m φ - gibbsExp p L φ| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith only [hn0 φ, hn1 φ, hg0 φ, hg1 φ]
    nlinarith only [hA, hK, hn0 φ, hn1 φ, hg0 φ, hg1 φ, hdeltaφ]
  have hqInt : Integrable (fun φ : C(ℝ, ℂ) =>
      A * |truncExp p L m φ - gibbsExp p L φ| + K * gibbsExp p L φ) (gff L) :=
    integrable_finite_of_bound (gff L) (gff_finite L hL) _ hqCont.measurable (A + K)
      hqBound
  have hterm1Int : Integrable (fun φ : C(ℝ, ℂ) =>
      A * |truncExp p L m φ - gibbsExp p L φ|) (gff L) := by
    have hcont : Continuous (fun φ : C(ℝ, ℂ) =>
        A * |truncExp p L m φ - gibbsExp p L φ|) :=
      continuous_const.mul (continuous_abs.comp (hfncont.sub hgcont))
    apply integrable_finite_of_bound (gff L) (gff_finite L hL) _ hcont.measurable A
    intro φ
    change abs (A * abs (truncExp p L m φ - gibbsExp p L φ)) ≤ A
    rw [abs_of_nonneg (mul_nonneg hA (abs_nonneg _))]
    have hdiff : |truncExp p L m φ - gibbsExp p L φ| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith only [hn0 φ, hn1 φ, hg0 φ, hg1 φ]
    calc
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hdiff hA
      _ = A := by ring
  have hterm2Int : Integrable (fun φ : C(ℝ, ℂ) => K * gibbsExp p L φ) (gff L) := by
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hcont : Continuous (fun φ : C(ℝ, ℂ) => K * gibbsExp p L φ) :=
      continuous_const.mul hgcont
    apply integrable_finite_of_bound (gff L) (gff_finite L hL) _ hcont.measurable K
    intro φ
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (hg0 φ))]
    calc
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left (hg1 φ) hK
      _ = K := by ring
  have hmono := integral_mono hdenInt hqInt (fun φ => hpoint φ)
  have hterm1 : ∫ φ, A * |truncExp p L m φ - gibbsExp p L φ| ∂gff L =
      A * truncExpL1 p L m := by
    calc
      _ = A * ∫ φ, |truncExp p L m φ - gibbsExp p L φ| ∂gff L :=
        integral_const_mul A (fun φ => |truncExp p L m φ - gibbsExp p L φ|)
      _ = A * truncExpL1 p L m := rfl
  have hterm2 : ∫ φ, K * gibbsExp p L φ ∂gff L = A * |z - zN| := by
    calc
      _ = K * ∫ φ, gibbsExp p L φ ∂gff L :=
        integral_const_mul K (gibbsExp p L)
      _ = K * z := rfl
      _ = A * |z - zN| := by
        dsimp [K, C]
        calc
          _ = A * |z - zN| * (z * z⁻¹) := by ring
          _ = A * |z - zN| := by
            rw [mul_inv_cancel₀ hz.ne']
            simp only [mul_one]
  have hsmall : A * |z - zN| ≤ A * truncExpL1 p L m :=
    mul_le_mul_of_nonneg_left hzDiff hA
  change ∫ φ, |A * truncExp p L m φ - C * gibbsExp p L φ| ∂gff L ≤
    2 * (galZ p L (2 ^ m))⁻¹ * truncExpL1 p L m
  calc
    _ ≤ ∫ φ, A * |truncExp p L m φ - gibbsExp p L φ| +
        K * gibbsExp p L φ ∂gff L := hmono
    _ = A * truncExpL1 p L m + A * |z - zN| := by
      rw [integral_add hterm1Int hterm2Int, hterm1, hterm2]
    _ ≤ 2 * A * truncExpL1 p L m := by nlinarith only [hsmall]
    _ = 2 * (galZ p L (2 ^ m))⁻¹ * truncExpL1 p L m := by
      dsimp [A, zN]

private lemma integral_truncGibbs_density (p L : ℝ) (hp : 1 < p) (hL : 0 < L) (m : ℕ)
    (h : C(ℝ, ℂ) → ℝ) :
    ∫ φ, h φ ∂truncGibbs p L (2 ^ m) =
      ∫ φ, ((galZ p L (2 ^ m))⁻¹ * truncExp p L m φ) * h φ ∂gff L := by
  rw [truncGibbs]
  exact integral_withDensity_ofReal (gff L)
    (fun φ => (galZ p L (2 ^ m))⁻¹ * truncExp p L m φ)
    ((continuous_const.mul (continuous_truncExp p L hp m)).measurable)
    (fun φ => mul_nonneg (inv_nonneg.mpr (galZ_pos p hp L hL (2 ^ m)).1.le)
      (Real.exp_nonneg _)) h

private lemma integral_gibbs_density (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (h : C(ℝ, ℂ) → ℝ) :
    ∫ φ, h φ ∂gibbs p L =
      ∫ φ, ((gibbsZ p L)⁻¹ * gibbsExp p L φ) * h φ ∂gff L := by
  obtain ⟨_, Z, _, _, hZ, hμ⟩ := gibbs_characterization p L hp hL
  have hZeq : Z = gibbsZ p L := by simpa only [gibbsZ] using hZ
  rw [hZeq] at hμ
  rw [hμ]
  exact integral_withDensity_ofReal (gff L)
    (fun φ => (gibbsZ p L)⁻¹ * gibbsExp p L φ)
    ((continuous_const.mul (continuous_gibbsExp p L hp)).measurable)
    (fun φ => mul_nonneg (inv_nonneg.mpr (le_of_lt (gibbs_le_gff p hp L hL).1))
      (Real.exp_nonneg _)) h

/-- Lemma 7.3(a) (the low-mode marginal). -/
theorem map_toGal_truncGibbs (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L) (N : ℝ) :
    (truncGibbs p L N).map (fun φ ↦ toGal L N (coeffVec L φ)) = galGibbs p L N := by
  have _hperiod : 0 < 2 * Real.pi * L := mul_pos (by positivity) hL
  let T : C(ℝ, ℂ) → GalSpace L N := fun φ => toGal L N (coeffVec L φ)
  let q : GalSpace L N → ℝ≥0∞ := fun a =>
    ENNReal.ofReal ((galZ p L N)⁻¹ *
      Real.exp (-gibbsPotential p L (ofGalB L N a).toContinuousMap))
  have hT : Measurable T := (toGal_coeffVec_continuous L N).measurable
  have hq : Measurable q := (continuous_galDensity p L N hp).measurable
  have hden : (fun φ : C(ℝ, ℂ) =>
      ENNReal.ofReal ((galZ p L N)⁻¹ *
        Real.exp (-gibbsPotential p L (proj L N φ)))) = fun φ => q (T φ) := by
    funext φ
    dsimp [q, T]
    rw [← ofGalB_toGal_coeffVec L N φ]
  rw [truncGibbs, galGibbs, hden]
  exact measurable_map_withDensity_comp (gff L) T hT q hq

/-- Lemma 7.3(b,c): normalization convergence and total-variation convergence. -/
theorem truncGibbs_tendsto_gibbs (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L) :
    (∀ N, IsProbabilityMeasure (truncGibbs p L N)) ∧
    Tendsto (fun m : ℕ ↦ galZ p L (2 ^ m)) atTop (𝓝 (gibbsZ p L)) ∧
    (∃ m₀ : ℕ, ∀ m, m₀ ≤ m → gibbsZ p L / 2 ≤ galZ p L (2 ^ m)) ∧
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧ ∀ (m : ℕ) (h : C(ℝ, ℂ) → ℝ) (B : ℝ),
      Measurable h → (∀ φ, |h φ| ≤ B) →
        |∫ φ, h φ ∂truncGibbs p L (2 ^ m) - ∫ φ, h φ ∂gibbs p L| ≤ B * ε m := by
  have hZpos := (gibbs_le_gff p hp L hL).1
  have hZlim := tendsto_galZ p L hp hL
  have hZhalf : 0 < gibbsZ p L / 2 := by positivity
  have heventually : ∀ᶠ m : ℕ in atTop, gibbsZ p L / 2 < galZ p L (2 ^ m) :=
    (tendsto_order.1 hZlim).1 _ (by linarith)
  obtain ⟨m₀, hm₀⟩ := (eventually_atTop.1 heventually)
  let ε : ℕ → ℝ := fun m => 2 * (galZ p L (2 ^ m))⁻¹ * truncExpL1 p L m
  have hε : Tendsto ε atTop (𝓝 0) := by
    have hInv : Tendsto (fun m : ℕ => (galZ p L (2 ^ m))⁻¹) atTop
        (𝓝 ((gibbsZ p L)⁻¹)) := hZlim.inv₀ hZpos.ne'
    have hConst : Tendsto (fun _ : ℕ => (2 : ℝ)) atTop (𝓝 2) := tendsto_const_nhds
    have h := hConst.mul hInv
    have h' := h.mul (tendsto_truncExpL1 p L hp hL)
    simpa only [ε, mul_zero] using h'
  constructor
  · intro N
    exact truncGibbs_isProbability p hp L hL N
  constructor
  · exact hZlim
  constructor
  · exact ⟨m₀, fun m hm => (hm₀ m hm).le⟩
  · refine ⟨ε, hε, ?_⟩
    intro m h B hh hbound
    have hB : 0 ≤ B := le_trans (abs_nonneg (h 0)) (hbound 0)
    have hzN : 0 < galZ p L (2 ^ m) := (galZ_pos p hp L hL (2 ^ m)).1
    let A := (galZ p L (2 ^ m))⁻¹
    let C := (gibbsZ p L)⁻¹
    let rN : C(ℝ, ℂ) → ℝ := fun φ => A * truncExp p L m φ
    let r : C(ℝ, ℂ) → ℝ := fun φ => C * gibbsExp p L φ
    have hA : 0 ≤ A := inv_nonneg.mpr hzN.le
    have hC : 0 ≤ C := inv_nonneg.mpr hZpos.le
    have hrNcont : Continuous rN := continuous_const.mul (continuous_truncExp p L hp m)
    have hrcont : Continuous r := continuous_const.mul (continuous_gibbsExp p L hp)
    have hrNnonneg (φ : C(ℝ, ℂ)) : 0 ≤ rN φ := mul_nonneg hA (Real.exp_nonneg _)
    have hrnonneg (φ : C(ℝ, ℂ)) : 0 ≤ r φ := mul_nonneg hC (Real.exp_nonneg _)
    have hrNle (φ : C(ℝ, ℂ)) : rN φ ≤ A := by
      dsimp [rN]
      calc
        _ ≤ A * 1 := mul_le_mul_of_nonneg_left (by
          apply Real.exp_le_one_iff.mpr
          exact neg_nonpos.mpr (truncGibbs_potential_nonneg p L hp hL _)) hA
        _ = A := by ring
    have hrle (φ : C(ℝ, ℂ)) : r φ ≤ C := by
      dsimp [r]
      calc
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left (by
          apply Real.exp_le_one_iff.mpr
          exact neg_nonpos.mpr (truncGibbs_potential_nonneg p L hp hL φ)) hC
        _ = C := by ring
    have hprodN : Integrable (fun φ => rN φ * h φ) (gff L) := by
      apply integrable_finite_of_bound (gff L) (gff_finite L hL) _
        (hrNcont.measurable.mul hh) (A * B)
      intro φ
      change |rN φ * h φ| ≤ A * B
      rw [abs_mul, abs_of_nonneg (hrNnonneg φ)]
      calc
        _ ≤ rN φ * B := mul_le_mul_of_nonneg_left (hbound φ) (hrNnonneg φ)
        _ ≤ A * B := mul_le_mul_of_nonneg_right (hrNle φ) hB
    have hprod : Integrable (fun φ => r φ * h φ) (gff L) := by
      apply integrable_finite_of_bound (gff L) (gff_finite L hL) _
        (hrcont.measurable.mul hh) (C * B)
      intro φ
      change |r φ * h φ| ≤ C * B
      rw [abs_mul, abs_of_nonneg (hrnonneg φ)]
      calc
        _ ≤ r φ * B := mul_le_mul_of_nonneg_left (hbound φ) (hrnonneg φ)
        _ ≤ C * B := mul_le_mul_of_nonneg_right (hrle φ) hB
    have hIntN := integral_truncGibbs_density p L hp hL m h
    have hInt := integral_gibbs_density p L hp hL h
    have hdiffInt : Integrable (fun φ => |rN φ * h φ - r φ * h φ|) (gff L) := by
      have hsub := hprodN.sub hprod
      change Integrable (fun φ => rN φ * h φ - r φ * h φ) (gff L) at hsub
      have hi := hsub.norm
      simpa only [Real.norm_eq_abs] using hi
    have hDensCont : Continuous (fun φ : C(ℝ, ℂ) => |rN φ - r φ|) :=
      continuous_abs.comp (hrNcont.sub hrcont)
    have hDensBound : ∀ φ, ‖|rN φ - r φ|‖ ≤ A + C := by
      intro φ
      rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), abs_le]
      constructor <;> nlinarith only [hA, hC, hrNnonneg φ, hrNle φ, hrnonneg φ, hrle φ]
    have hDensInt : Integrable (fun φ : C(ℝ, ℂ) => |rN φ - r φ|) (gff L) :=
      integrable_finite_of_bound (gff L) (gff_finite L hL) _ hDensCont.measurable (A + C)
        hDensBound
    have hweightedInt : Integrable (fun φ => B * |rN φ - r φ|) (gff L) :=
      hDensInt.const_mul B
    have hpoint (φ : C(ℝ, ℂ)) :
        |rN φ * h φ - r φ * h φ| ≤ B * |rN φ - r φ| := by
      calc
        _ = |(rN φ - r φ) * h φ| := by
          congr 1
          ring
        _ = |rN φ - r φ| * |h φ| := abs_mul _ _
        _ ≤ |rN φ - r φ| * B := mul_le_mul_of_nonneg_left (hbound φ) (abs_nonneg _)
        _ = B * |rN φ - r φ| := by ring
    have hmono := integral_mono hdiffInt hweightedInt (fun φ => hpoint φ)
    have hL1 := trunc_density_L1_bound p L hp hL m hZpos hzN
    calc
      _ = |∫ φ, rN φ * h φ - r φ * h φ ∂gff L| := by
        rw [hIntN, hInt, integral_sub hprodN hprod]
      _ ≤ ∫ φ, |rN φ * h φ - r φ * h φ| ∂gff L := abs_integral_le_integral_abs
      _ ≤ ∫ φ, B * |rN φ - r φ| ∂gff L := hmono
      _ = B * ∫ φ, |rN φ - r φ| ∂gff L :=
        integral_const_mul B (fun φ => |rN φ - r φ|)
      _ ≤ B * (2 * (galZ p L (2 ^ m))⁻¹ * truncExpL1 p L m) :=
        mul_le_mul_of_nonneg_left hL1 hB
      _ = B * ε m := rfl

/-- Lemma 7.4 (stationarity). -/
theorem map_galFlow_truncGibbs (p : ℝ) (hp3 : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N t : ℝ) :
    Continuous (fun φ : C(ℝ, ℂ) ↦
      galFlow p L N t (toGal L N (coeffVec L φ))) ∧
    (truncGibbs p L N).map
      (fun φ ↦ galFlow p L N t (toGal L N (coeffVec L φ))) = galGibbs p L N := by
  have hToGal : Continuous (fun φ : C(ℝ, ℂ) => toGal L N (coeffVec L φ)) :=
    toGal_coeffVec_continuous L N
  have hFlow : Continuous (galFlow p L N t) :=
    (continuous_galFlow p hp3 L hL N).comp (continuous_const.prodMk continuous_id)
  refine ⟨(continuous_galFlow p hp3 L hL N).comp (continuous_const.prodMk hToGal), ?_⟩
  calc
    (truncGibbs p L N).map
        (fun φ => galFlow p L N t (toGal L N (coeffVec L φ))) =
        ((truncGibbs p L N).map (fun φ => toGal L N (coeffVec L φ))).map
          (galFlow p L N t) := by
            change (truncGibbs p L N).map
              (galFlow p L N t ∘ fun φ => toGal L N (coeffVec L φ)) = _
            rw [← Measure.map_map hFlow.measurable hToGal.measurable]
    _ = (galGibbs p L N).map (galFlow p L N t) := by
      rw [map_toGal_truncGibbs p (by linarith) L hL N]
    _ = galGibbs p L N := map_galGibbs_galFlow p hp3 L hL N t

end InfiniteVolume.Periodic

end
