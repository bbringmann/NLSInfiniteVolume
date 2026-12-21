module

public import InfiniteVolume.Stochastic.Markov
public import InfiniteVolume.Stochastic.Galerkin.GalerkinLimit
public import InfiniteVolume.Frozen.Defs.Gibbs
import InfiniteVolume.Periodic.TruncatedGibbs
import InfiniteVolume.Periodic.Measurability
import InfiniteVolume.Probability.FiniteMarginals
import InfiniteVolume.Probability.PathLaws
import InfiniteVolume.Gibbs.Basic
import InfiniteVolume.Stochastic.NoiseWindow
import Mathlib.Probability.Kernel.Invariance
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Invariance of the Gibbs measure under the stochastic heat flow

Theorem S9 and Corollary S9.6, obtained from the finite-dimensional weighted identity,
coefficient convergence in probability, and total variation of the truncated Gibbs measures.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

private theorem tendstoInMeasure_pi {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {P : Measure Ω} {F : ℕ → Ω → I → ℂ} {G : Ω → I → ℂ}
    (h : ∀ i, TendstoInMeasure P (fun n ω => F n ω i) atTop (fun ω => G ω i)) :
    TendstoInMeasure P F atTop G := by
  classical
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have hi (i : I) := tendstoInMeasure_iff_norm.mp (h i) ε hε
  have hs : Tendsto (fun n => ∑ i : I, P {ω | ε ≤ ‖F n ω i - G ω i‖}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => hi i)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun _ => bot_le)
  intro n
  have hsub : {ω | ε ≤ ‖F n ω - G ω‖} ⊆ ⋃ i : I, {ω | ε ≤ ‖F n ω i - G ω i‖} := by
    intro ω hω
    by_contra hn
    have hall : ∀ i, ‖F n ω i - G ω i‖ < ε := by
      intro i
      exact lt_of_not_ge (fun hi => hn (mem_iUnion.mpr ⟨i, hi⟩))
    exact not_lt_of_ge hω ((pi_norm_lt_iff hε).mpr hall)
  exact (measure_mono hsub).trans (measure_iUnion_fintype_le P _)

private theorem tendstoInMeasure_of_le_smul {Ω : Type*} [MeasurableSpace Ω]
    {μ ν : Measure Ω} {C : ℝ≥0∞} (hν : ν ≤ C • μ) (hC : C ≠ ⊤)
    {F : ℕ → Ω → ℂ} {G : Ω → ℂ} (h : TendstoInMeasure μ F atTop G) :
    TendstoInMeasure ν F atTop G := by
  apply tendstoInMeasure_iff_norm.mpr
  intro ε hε
  have he := tendstoInMeasure_iff_norm.mp h ε hε
  have hb : Tendsto (fun n => C * μ {ω | ε ≤ ‖F n ω - G ω‖}) atTop (𝓝 0) := by
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul he (Or.inr hC)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
  intro n
  exact hν _

private theorem integral_prod_tv {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) [IsProbabilityMeasure P] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (ε : ℝ)
    (hTV : ∀ (h : X → ℝ) (B : ℝ), Measurable h → (∀ x, |h x| ≤ B) →
      |∫ x, h x ∂μ - ∫ x, h x ∂ν| ≤ B * ε)
    (f : Ω × X → ℝ) (hf : Measurable f) (B : ℝ) (hB : ∀ q, |f q| ≤ B) :
    |∫ q, f q ∂P.prod μ - ∫ q, f q ∂P.prod ν| ≤ B * ε := by
  have hi (ρ : Measure X) [IsProbabilityMeasure ρ] : Integrable f (P.prod ρ) :=
    Integrable.of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)
  rw [integral_prod_symm f (hi μ), integral_prod_symm f (hi ν)]
  apply hTV
  · exact hf.stronglyMeasurable.integral_prod_left'.measurable
  · intro x
    have hx : Integrable (fun ω => f (ω, x)) P :=
      Integrable.of_bound (hf.comp measurable_prodMk_right).aestronglyMeasurable B
        (Eventually.of_forall fun ω => hB (ω, x))
    calc
      |∫ ω, f (ω, x) ∂P| ≤ ∫ ω, |f (ω, x)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω, B ∂P := integral_mono hx.abs (integrable_const B)
        (fun ω => hB (ω, x))
      _ = B := by simp

private theorem gibbs_product_dom (p L : ℝ) (hp : 1 < p) (hL : 0 < L) :
    noiseP.prod (gibbs p L) ≤ ENNReal.ofReal ((Periodic.gibbsZ p L)⁻¹) •
      (noiseP.prod (gff L)) := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let : IsProbabilityMeasure (gff L) := isProbabilityMeasure_gff L hL
  have hd : gibbs p L ≤ ENNReal.ofReal ((Periodic.gibbsZ p L)⁻¹) • gff L := by
    intro S
    simpa only [Measure.smul_apply, smul_eq_mul] using
      (Periodic.gibbs_le_gff p hp L hL).2.2 S
  exact (Measure.prod_mono le_rfl hd).trans_eq (Measure.prod_smul_right _)

private theorem tendsto_integral_bounded {Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] [MeasurableSpace E] [BorelSpace E] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → E) (Y₀ : Ω → E)
    (hY : ∀ n, Measurable (Y n)) (hY₀ : Measurable Y₀)
    (h : TendstoInMeasure P Y atTop Y₀) (f : E →ᵇ ℝ) :
    Tendsto (fun n => ∫ ω, f (Y n ω) ∂P) atTop (𝓝 (∫ ω, f (Y₀ ω) ∂P)) := by
  have hi {Z : Ω → E} (hZ : Measurable Z) : Integrable (fun ω => f (Z ω)) P :=
    Integrable.of_bound (f.continuous.measurable.comp hZ).aestronglyMeasurable ‖f‖
      (Eventually.of_forall fun ω => f.norm_coe_le_norm _)
  have he := tendsto_integral_abs_sub_of_tendstoInMeasure P Y Y₀ hY hY₀ h f
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ he
  intro n
  rw [Real.dist_eq, ← integral_sub (hi (hY n)) (hi hY₀)]
  exact abs_integral_le_integral_abs

private def galCoeff (L N : ℝ) (a : GalE L N) (k : ℤ) : ℂ :=
  Periodic.galExt L N (galEquiv L N a) k

private theorem continuous_galCoeff (L N : ℝ) (k : ℤ) : Continuous (fun a => galCoeff L N a k) := by
  classical
  by_cases hk : k ∈ Periodic.modes L N
  · simp only [galCoeff, Periodic.galExt, dite_eq_left hk]
    exact (continuous_apply (⟨k, hk⟩ : Periodic.modes L N)).comp (galEquiv L N).continuous
  · simp only [galCoeff, Periodic.galExt, dite_eq_right hk]
    exact continuous_const

private theorem galCoeff_slice (p L N t : ℝ) (hL : 0 < L)
    (q : NoiseSpace × C(ℝ, ℂ)) (k : ℤ) :
    galCoeff L N (galLanSol p L N q t) k = Periodic.coeff L k (galSlice p L N t q) := by
  change _ = Periodic.coeff L k
    (Periodic.synthB L (Periodic.modes L N) (Periodic.galExt L N
      (galEquiv L N (galLanSol p L N q t))))
  rw [Periodic.coeff_synthB L hL]
  by_cases hk : k ∈ Periodic.modes L N
  · rw [ite_eq_left hk]
    rfl
  · simp [galCoeff, Periodic.galExt, hk]

private theorem galCoeff_initial (L N : ℝ) (φ : C(ℝ, ℂ)) (k : ℤ) :
    galCoeff L N (toGalE L N (Periodic.coeffVec L φ)) k =
      if k ∈ Periodic.modes L N then Periodic.coeff L k φ else 0 := by
  classical
  simp only [galCoeff, toGalE, ContinuousLinearEquiv.apply_symm_apply]
  by_cases hk : k ∈ Periodic.modes L N <;>
    simp [Periodic.galExt, Periodic.toGal, Periodic.coeffVec, hk]

private theorem measurable_toGalE_local (L N : ℝ) : Measurable (toGalE L N) := by
  have hT : Measurable (Periodic.toGal L N) :=
    measurable_pi_iff.mpr fun k => measurable_pi_apply k.1
  exact (galEquiv L N).symm.continuous.measurable.comp hT

private theorem measurable_langevin_random {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (U : E → ℝ) (cU CU A m KU : ℝ)
    (hU : IsLangevinPotential U cU CU A m KU) (a : X → E) (B : X → C(ℝ, E))
    (ha : Measurable a) (hB : Measurable B) (t : ℝ) :
    Measurable (fun x => langevinSol U (a x) (Real.sqrt 2 • B x) t) := by
  exact (ContinuousMap.measurable_eval t).comp
    ((continuous_langevinSol U cU CU A m KU hU).measurable.comp
      (ha.prodMk (hB.const_smul (Real.sqrt 2))))

private theorem measurable_galState (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N) :
    Measurable (fun q => galLanSol p L N q t) := by
  exact measurable_langevin_random (galPotE p L N) (1 / 2) 0 (galA p L N) p 0
    (isLangevinPotential_galPotE p L N hp hL hN)
    (fun q : NoiseSpace × C(ℝ, ℂ) => toGalE L N (Periodic.coeffVec L q.2))
    (fun q => galBrown L N stdNoise q.1)
    (((measurable_toGalE_local L N).comp (Periodic.continuous_coeffVec L).measurable).comp
      measurable_snd)
    (((isIsonormalPair_stdNoise.isStdBrownian_galBrown L N hL).1.measurable).comp measurable_fst) t

private theorem measurable_galCoeff (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L) (hN : 0 < N)
    (k : ℤ) : Measurable (fun q => Periodic.coeff L k (galSlice p L N t q)) := by
  have hm := (continuous_galCoeff L N k).measurable.comp
    (measurable_galState p L N t hp hL hN)
  convert hm using 1
  funext q
  exact (galCoeff_slice p L N t hL q k).symm

private theorem continuous_timeSlice_local (t : ℝ) : Continuous (timeSlice t) :=
  ContinuousMap.continuous_precomp ⟨fun x : ℝ => (t, x), by fun_prop⟩

private theorem measurable_contSlice (p L t : ℝ) (hp : 1 < p) (hL : 0 < L) :
    Measurable (fun q => timeSlice t (contSol p L q)) := by
  have hz : Measurable (linearObject L stdNoise) :=
    (isIsonormalPair_stdNoise.measurable_linearObject L hL).1.mono
      (isIsonormalPair_stdNoise.windowSigma_le (Ioi 0)) le_rfl
  exact (continuous_timeSlice_local t).measurable.comp
    ((measurable_shePsiExt p L hp hL).comp (measurable_snd.prodMk (hz.comp measurable_fst)))

private theorem tendsto_of_integral_error {a b ε : ℕ → ℝ} {c : ℝ}
    (hb : Tendsto b atTop (𝓝 c)) (hε : Tendsto ε atTop (𝓝 0))
    (he : ∀ n, |a n - b n| ≤ ε n) : Tendsto a atTop (𝓝 c) := by
  have hd : Tendsto (fun n => a n - b n) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mpr (by
      simpa only [Real.dist_eq, sub_zero] using
        squeeze_zero (fun _ => abs_nonneg _) he hε)
  simpa only [sub_add_cancel, zero_add] using hd.add hb

private def coeffRestrict (L : ℝ) (J : Finset ℤ) (φ : C(ℝ, ℂ)) : J → ℂ :=
  fun j => Periodic.coeff L j.1 φ

private theorem continuous_coeffRestrict (L : ℝ) (J : Finset ℤ) :
    Continuous (coeffRestrict L J) := continuous_pi fun j => Periodic.continuous_coeff L j.1

private theorem integral_trunc_prod (p L N : ℝ) (hp : 1 < p) (hL : 0 < L)
    (f : NoiseSpace × C(ℝ, ℂ) → ℝ) :
    ∫ q, ((Periodic.galZ p L N)⁻¹ * Real.exp (-gibbsPotential p L (Periodic.proj L N q.2))) *
        f q ∂(noiseP.prod (gff L)) = ∫ q, f q ∂noiseP.prod (Periodic.truncGibbs p L N) := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let : IsProbabilityMeasure (gff L) := isProbabilityMeasure_gff L hL
  let d : C(ℝ, ℂ) → ℝ := fun φ =>
    (Periodic.galZ p L N)⁻¹ * Real.exp (-gibbsPotential p L (Periodic.proj L N φ))
  have hd : Measurable d := measurable_const.mul (Real.measurable_exp.comp
    (((continuous_gibbsPotential p L hp).measurable.comp
      (Periodic.continuous_proj L N).measurable).neg))
  have hd0 (φ : C(ℝ, ℂ)) : 0 ≤ d φ :=
    mul_nonneg (inv_nonneg.mpr (Periodic.galZ_pos p hp L hL N).1.le) (Real.exp_pos _).le
  have hQ : noiseP.prod (Periodic.truncGibbs p L N) =
      (noiseP.prod (gff L)).withDensity (fun q => ENNReal.ofReal (d q.2)) :=
    prod_withDensity_right (ENNReal.measurable_ofReal.comp hd)
  have hh := integral_withDensity_eq_integral_toReal_smul
    (μ := noiseP.prod (gff L)) (f := fun q => ENNReal.ofReal (d q.2))
    (ENNReal.measurable_ofReal.comp (hd.comp measurable_snd))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
  rw [hQ, hh]
  apply integral_congr_ae
  exact ae_of_all _ fun q => by
    change d q.2 * f q = (ENNReal.ofReal (d q.2)).toReal • f q
    rw [ENNReal.toReal_ofReal (hd0 q.2), smul_eq_mul]

private theorem galCoeff_initial_proj (L N : ℝ) (hL : 0 < L) (φ : C(ℝ, ℂ)) (k : ℤ) :
    galCoeff L N (toGalE L N (Periodic.coeffVec L φ)) k =
      Periodic.coeff L k (Periodic.proj L N φ) := by
  change _ = Periodic.coeff L k (Periodic.synthB L (Periodic.modes L N)
    (fun j => Periodic.coeff L j φ))
  rw [Periodic.coeff_synthB L hL]
  exact galCoeff_initial L N φ k

private theorem finite_galerkin_identity (p L N t : ℝ) (hp : 1 < p) (hL : 0 < L)
    (hN : 0 < N) (ht : 0 ≤ t) (J : Finset ℤ) (f : (J → ℂ) →ᵇ ℝ) :
    ∫ q, f (coeffRestrict L J (galSlice p L N t q))
        ∂noiseP.prod (Periodic.truncGibbs p L N) =
      ∫ q, f (coeffRestrict L J (Periodic.proj L N q.2))
        ∂noiseP.prod (Periodic.truncGibbs p L N) := by
  let υ : GalE L N → ℝ := fun a => f (fun j => galCoeff L N a j.1)
  have hm : Measurable υ := f.continuous.measurable.comp
    (measurable_pi_iff.mpr fun j => (continuous_galCoeff L N j.1).measurable)
  have hb : ∀ a, |υ a| ≤ ‖f‖ := fun a => f.norm_coe_le_norm _
  have h := galerkin_weighted_identity p L N t hp hL hN ht υ hm ‖f‖ hb
  have he := h.1.trans h.2.symm
  have hY : (fun q => υ (galLanSol p L N q t)) =
      (fun q => f (coeffRestrict L J (galSlice p L N t q))) := by
    funext q
    change f (fun j => galCoeff L N (galLanSol p L N q t) j.1) = _
    apply congrArg f
    funext j
    exact galCoeff_slice p L N t hL q j.1
  have hX : (fun q : NoiseSpace × C(ℝ, ℂ) => υ (toGalE L N (Periodic.coeffVec L q.2))) =
      (fun q => f (coeffRestrict L J (Periodic.proj L N q.2))) := by
    funext q
    change f (fun j => galCoeff L N (toGalE L N (Periodic.coeffVec L q.2)) j.1) = _
    apply congrArg f
    funext j
    exact galCoeff_initial_proj L N hL q.2 j.1
  rw [← integral_trunc_prod p L N hp hL, ← integral_trunc_prod p L N hp hL]
  simpa only [congrFun hY, congrFun hX] using he

private theorem coeff_project_eventually (L : ℝ) (hL : 0 < L) (J : Finset ℤ) :
    ∀ᶠ n : ℕ in atTop, ∀ φ : C(ℝ, ℂ),
      coeffRestrict L J (Periodic.proj L (2 ^ n) φ) = coeffRestrict L J φ := by
  classical
  have hj (j : J) : ∀ᶠ n : ℕ in atTop, j.1 ∈ Periodic.modes L (2 ^ n) := by
    have hn : ∀ᶠ n : ℕ in atTop, |(j.1 : ℝ) / L| < (2 : ℝ) ^ n :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop _
    exact hn.mono fun n hn => (Periodic.mem_modes L (2 ^ n) hL j.1).mpr hn
  filter_upwards [eventually_all.mpr hj] with n hn
  intro φ
  funext j
  change Periodic.coeff L j.1 (Periodic.synthB L (Periodic.modes L (2 ^ n))
    (fun k => Periodic.coeff L k φ)) = _
  rw [Periodic.coeff_synthB L hL, ite_eq_left (hn j)]
  rfl

private theorem product_cylinder_identity (p L t : ℝ) (hp : 1 < p) (hL : 0 < L)
    (ht : 0 ≤ t) (J : Finset ℤ) (f : (J → ℂ) →ᵇ ℝ) :
    ∫ q, f (coeffRestrict L J (timeSlice t (contSol p L q))) ∂noiseP.prod (gibbs p L) =
      ∫ φ, f (coeffRestrict L J φ) ∂gibbs p L := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let : IsProbabilityMeasure (gff L) := isProbabilityMeasure_gff L hL
  let : IsProbabilityMeasure (gibbs p L) := (gibbs_characterization p L hp hL).1
  let : ∀ n : ℕ, IsProbabilityMeasure (Periodic.truncGibbs p L (2 ^ n)) :=
    fun n => (Periodic.truncGibbs_tendsto_gibbs p hp L hL).1 (2 ^ n)
  let P := noiseP.prod (gibbs p L)
  let μ := fun n : ℕ => noiseP.prod (Periodic.truncGibbs p L (2 ^ n))
  let Y : ℕ → NoiseSpace × C(ℝ, ℂ) → J → ℂ :=
    fun n q => coeffRestrict L J (galSlice p L (2 ^ n) t q)
  let Y₀ : NoiseSpace × C(ℝ, ℂ) → J → ℂ :=
    fun q => coeffRestrict L J (timeSlice t (contSol p L q))
  let X : ℕ → NoiseSpace × C(ℝ, ℂ) → J → ℂ :=
    fun n q => coeffRestrict L J (Periodic.proj L (2 ^ n) q.2)
  let X₀ : NoiseSpace × C(ℝ, ℂ) → J → ℂ := fun q => coeffRestrict L J q.2
  have hYm (n : ℕ) : Measurable (Y n) := measurable_pi_iff.mpr fun j =>
    measurable_galCoeff p L (2 ^ n) t hp hL (by positivity) j.1
  have hY₀m : Measurable Y₀ := (continuous_coeffRestrict L J).measurable.comp
    (measurable_contSlice p L t hp hL)
  have hXm (n : ℕ) : Measurable (X n) := (continuous_coeffRestrict L J).measurable.comp
    ((Periodic.continuous_proj L (2 ^ n)).measurable.comp measurable_snd)
  have hY : TendstoInMeasure P Y atTop Y₀ := by
    apply tendstoInMeasure_pi
    intro j
    exact tendstoInMeasure_of_le_smul (gibbs_product_dom p L hp hL) ENNReal.ofReal_ne_top
      (tendstoInMeasure_galSlice_coeff p L t hp hL ht j.1)
  obtain ⟨ε, hε, hTV⟩ := (Periodic.truncGibbs_tendsto_gibbs p hp L hL).2.2.2
  have heps : Tendsto (fun n => ‖f‖ * ε n) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hε
  have hYe (n : ℕ) : |∫ q, f (Y n q) ∂μ n - ∫ q, f (Y n q) ∂P| ≤ ‖f‖ * ε n :=
    integral_prod_tv noiseP (Periodic.truncGibbs p L (2 ^ n)) (gibbs p L) (ε n) (hTV n)
      (fun q => f (Y n q)) (f.continuous.measurable.comp (hYm n)) ‖f‖
      (fun q => f.norm_coe_le_norm _)
  have hYL : Tendsto (fun n => ∫ q, f (Y n q) ∂μ n) atTop
      (𝓝 (∫ q, f (Y₀ q) ∂P)) :=
    tendsto_of_integral_error (tendsto_integral_bounded P Y Y₀ hYm hY₀m hY f) heps hYe
  have hXe (n : ℕ) : |∫ q, f (X n q) ∂μ n - ∫ q, f (X n q) ∂P| ≤ ‖f‖ * ε n :=
    integral_prod_tv noiseP (Periodic.truncGibbs p L (2 ^ n)) (gibbs p L) (ε n) (hTV n)
      (fun q => f (X n q)) (f.continuous.measurable.comp (hXm n)) ‖f‖
      (fun q => f.norm_coe_le_norm _)
  have hXL₀ : Tendsto (fun n => ∫ q, f (X n q) ∂P) atTop (𝓝 (∫ q, f (X₀ q) ∂P)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [coeff_project_eventually L hL J] with n hn
    apply integral_congr_ae
    exact Eventually.of_forall fun q => (congrArg f (hn q.2)).symm
  have hXL := tendsto_of_integral_error hXL₀ heps hXe
  have hseq : (fun n => ∫ q, f (Y n q) ∂μ n) = (fun n => ∫ q, f (X n q) ∂μ n) := by
    funext n
    exact finite_galerkin_identity p L (2 ^ n) t hp hL (by positivity) ht J f
  rw [hseq] at hYL
  have heq := tendsto_nhds_unique hYL hXL
  have hI : (∫ q, f (X₀ q) ∂P) = ∫ φ, f (coeffRestrict L J φ) ∂gibbs p L := by
    simpa only [probReal_univ, one_smul] using
      (integral_fun_snd (μ := noiseP) (ν := gibbs p L) (fun φ => f (coeffRestrict L J φ)))
  exact heq.trans hI

private theorem measurableSet_perSet_local (L : ℝ) : MeasurableSet (perSet L) := by
  have hc : IsClosed (perSet L) := by
    change IsClosed {φ : C(ℝ, ℂ) | ∀ x, φ (x + 2 * Real.pi * L) = φ x}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_eval_const _) (continuous_eval_const _)
  exact hc.measurableSet

private theorem periodic_contSlice (p L t : ℝ) (hp : 1 < p) (hL : 0 < L)
    (q : NoiseSpace × C(ℝ, ℂ)) (hφ : q.2 ∈ perSet L) :
    timeSlice t (contSol p L q) ∈ perSet L := by
  have hz := linearObject_mem_linSpace L stdNoise q.1
  have hs := (shePsi_spec p L hp hL q.2 hφ (linearObject L stdNoise q.1) hz).1
  intro x
  change contSol p L q (t, x + 2 * Real.pi * L) = contSol p L q (t, x)
  simp only [contSol, shePsiExt, ite_eq_left (And.intro hφ hz)]
  exact hs.2 t x

private theorem map_contSlice_gibbs (p L t : ℝ) (hp : 1 < p) (hL : 0 < L) (ht : 0 ≤ t) :
    (noiseP.prod (gibbs p L)).map (fun q => timeSlice t (contSol p L q)) = gibbs p L := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let : IsProbabilityMeasure (gibbs p L) := (gibbs_characterization p L hp hL).1
  let P := noiseP.prod (gibbs p L)
  let ρ := P.map (fun q => timeSlice t (contSol p L q))
  have hS := measurable_contSlice p L t hp hL
  let : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable).mpr inferInstance
  have hc := (Periodic.continuous_coeffVec L).measurable
  apply Periodic.eq_of_map_coeffVec_eq L hL ρ (gibbs p L)
  · apply (ae_map_iff hS.aemeasurable (measurableSet_perSet_local L)).mpr
    have hφ := (measurePreserving_snd (μ := noiseP) (ν := gibbs p L)).quasiMeasurePreserving.ae
      (ae_periodic_gibbs p L hp hL)
    exact hφ.mono fun q hq => periodic_contSlice p L t hp hL q hq
  · exact ae_periodic_gibbs p L hp hL
  · let : IsProbabilityMeasure (ρ.map (Periodic.coeffVec L)) :=
      (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
    let : IsProbabilityMeasure ((gibbs p L).map (Periodic.coeffVec L)) :=
      (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).mpr inferInstance
    apply measure_eq_of_integral_cylinder_eq
    intro J f
    have hm : Measurable (fun a : ℤ → ℂ => f (fun j : J => a j.1)) :=
      f.continuous.measurable.comp (measurable_pi_iff.mpr fun j => measurable_pi_apply j.1)
    rw [integral_map hc.aemeasurable hm.aestronglyMeasurable,
      integral_map hc.aemeasurable hm.aestronglyMeasurable]
    have hmc : Measurable (fun φ : C(ℝ, ℂ) => f (coeffRestrict L J φ)) :=
      f.continuous.measurable.comp (continuous_coeffRestrict L J).measurable
    change (∫ φ, f (coeffRestrict L J φ) ∂ρ) = _
    rw [integral_map hS.aemeasurable hmc.aestronglyMeasurable]
    exact product_cylinder_identity p L t hp hL ht J f

private theorem product_contSlice_law (p L t : ℝ) (hp : 1 < p) (hL : 0 < L)
    (ρ : Measure C(ℝ, ℂ)) [IsProbabilityMeasure ρ] :
    (noiseP.prod ρ).map (fun q => timeSlice t (contSol p L q)) =
      (shePathLaw p L ρ).map (timeSlice t) := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  have hz : Measurable (linearObject L stdNoise) :=
    (isIsonormalPair_stdNoise.measurable_linearObject L hL).1.mono
      (isIsonormalPair_stdNoise.windowSigma_le (Ioi 0)) le_rfl
  have hpair : (noiseP.prod ρ).map (fun q => (q.2, linearObject L stdNoise q.1)) =
      ρ.prod (linLaw L) := by
    calc
      _ = ((noiseP.prod ρ).map Prod.swap).map (Prod.map id (linearObject L stdNoise)) := by
        rw [Measure.map_map (by fun_prop) measurable_swap]
        rfl
      _ = _ := by
        rw [Measure.prod_swap, ← Measure.map_prod_map ρ noiseP measurable_id hz,
          Measure.map_id, isIsonormalPair_stdNoise.map_linearObject L hL]
  have hm : Measurable (fun q : C(ℝ, ℂ) × C(ℝ × ℝ, ℂ) =>
      timeSlice t (shePsiExt p L q.1 q.2)) :=
    (continuous_timeSlice_local t).measurable.comp (measurable_shePsiExt p L hp hL)
  rw [shePathLaw, Measure.map_map (continuous_timeSlice_local t).measurable
    (measurable_shePsiExt p L hp hL), ← hpair]
  change (noiseP.prod ρ).map (fun q => timeSlice t (contSol p L q)) =
    ((noiseP.prod ρ).map (fun q => (q.2, linearObject L stdNoise q.1))).map
      (fun q => timeSlice t (shePsiExt p L q.1 q.2))
  have hpairm : Measurable (fun q : NoiseSpace × C(ℝ, ℂ) =>
      (q.2, linearObject L stdNoise q.1)) := measurable_snd.prodMk (hz.comp measurable_fst)
  rw [Measure.map_map hm hpairm]
  rfl

/-- **Theorem S9**: `μ_L P^L_t = μ_L` for all `t ≥ 0`, every real `p > 1` and `L > 0`. -/
theorem gibbs_invariant_she (p L t : ℝ) (hp : 1 < p) (hL : 0 < L) (ht : 0 ≤ t) :
    (sheKernel p L t).Invariant (gibbs p L) := by
  let : IsProbabilityMeasure (gibbs p L) := (gibbs_characterization p L hp hL).1
  change (gibbs p L).bind (sheKernel p L t) = gibbs p L
  rw [← map_timeSlice_shePathLaw p L t hp hL ht,
    ← product_contSlice_law p L t hp hL]
  exact map_contSlice_gibbs p L t hp hL ht

/-- Cor. S9.6 (the form used by the paper, L981, L1072–1073): a datum with law `μ_L` independent of
the noise gives `Law ψ(t) = μ_L`. -/
theorem IsIsonormalPair.map_timeSlice_sheSol_gibbs {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (p L t : ℝ)
    (hp : 1 < p) (hL : 0 < L) (ht : 0 ≤ t) (Φ : Ω → C(ℝ, ℂ)) (hΦ : Measurable Φ)
    (hlaw : P.map Φ = gibbs p L)
    (hind : Indep (MeasurableSpace.comap Φ inferInstance) (windowSigma P W (Set.Ioi 0)) P) :
    P.map (fun ω ↦ timeSlice t (sheSol p L W Φ ω)) = gibbs p L := by
  let : IsProbabilityMeasure (gibbs p L) := (gibbs_characterization p L hp hL).1
  calc
    _ = (P.map (sheSol p L W Φ)).map (timeSlice t) :=
      (Measure.map_map (continuous_timeSlice_local t).measurable
        (hW.measurable_sheSol p L hp hL Φ hΦ)).symm
    _ = _ := by
      rw [hW.map_sheSol p L hp hL Φ hΦ hind, hlaw,
        map_timeSlice_shePathLaw p L t hp hL ht, (gibbs_invariant_she p L t hp hL ht).def]

end InfiniteVolume.Stochastic

