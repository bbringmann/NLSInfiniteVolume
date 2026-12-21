module

public import InfiniteVolume.Stochastic.Stationarity
public import InfiniteVolume.Probability.Coupling

import InfiniteVolume.Stochastic.KatoDuhamel
import InfiniteVolume.Stochastic.Duhamel
import InfiniteVolume.Stochastic.Nonlinearity
import InfiniteVolume.Gibbs.Characterization
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Topology.UniformSpace.HeineCantor
import InfiniteVolume.Stochastic.NoiseWindow

/-!
# Synchronous coupling of stochastic heat solutions

Marginals, Gaussian differences, and the Kato–Duhamel inequality of Proposition S6.6
and Lemma S6.7 of `docs/notes/stochastic-heat-langevin.md` (Deviation 20 in
`docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

private theorem continuous_timeSlice (t : ℝ) : Continuous (timeSlice t) :=
  ContinuousMap.continuous_precomp ⟨fun x : ℝ => (t, x), by fun_prop⟩

private theorem measurable_linearObject_ambient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M : ℝ) (hM : 0 < M) : Measurable (linearObject M W) :=
  (hW.measurable_linearObject M hM).1.mono (hW.windowSigma_le _) le_rfl

private theorem map_product_sample {Y : Type*} [MeasurableSpace Y] (p M : ℝ) (hp : 1 < p)
    (hM : 0 < M) (γ : Measure Y) [IsProbabilityMeasure γ] (f : Y → C(ℝ, ℂ)) (hf : Measurable f) :
    (noiseP.prod γ).map (fun q : NoiseSpace × Y =>
      shePsiExt p M (f q.2) (linearObject M stdNoise q.1)) = shePathLaw p M (γ.map f) := by
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  have hz := measurable_linearObject_ambient isIsonormalPair_stdNoise M hM
  have hi := (indepFun_prod (μ := noiseP) (ν := γ) hz hf).symm
  have hX : Measurable (fun q : NoiseSpace × Y => f q.2) := hf.comp measurable_snd
  have hZ : Measurable (fun q : NoiseSpace × Y => linearObject M stdNoise q.1) :=
    hz.comp measurable_fst
  have hprod := hi.map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable
  have hXmap : (noiseP.prod γ).map (fun q : NoiseSpace × Y => f q.2) = γ.map f := by
    rw [show (fun q : NoiseSpace × Y => f q.2) = f ∘ Prod.snd from rfl,
      ← Measure.map_map hf measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  have hZmap : (noiseP.prod γ).map (fun q : NoiseSpace × Y => linearObject M stdNoise q.1) =
      linLaw M := by
    rw [show (fun q : NoiseSpace × Y => linearObject M stdNoise q.1) =
      linearObject M stdNoise ∘ Prod.fst from rfl, ← Measure.map_map hz measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul]
    rfl
  rw [hXmap, hZmap] at hprod
  rw [shePathLaw, ← hprod, Measure.map_map (measurable_shePsiExt p M hp hM) (hX.prodMk hZ)]
  rfl

/-- Prop. S6.6(a),(d): on `(NoiseSpace × C(ℝ, ℂ)², noiseP ⊗ γ)` each marginal solution has the
path law of its volume. -/
theorem map_sync_fst (p K : ℝ) (hp : 1 < p) (hK : 0 < K) (γ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ)))
    [IsProbabilityMeasure γ] :
    (noiseP.prod γ).map (fun q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ)) ↦
      shePsiExt p K q.2.1 (linearObject K stdNoise q.1)) = shePathLaw p K (γ.map Prod.fst) := by
  exact map_product_sample p K hp hK γ Prod.fst measurable_fst

theorem map_sync_snd (p L : ℝ) (hp : 1 < p) (hL : 0 < L) (γ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ)))
    [IsProbabilityMeasure γ] :
    (noiseP.prod γ).map (fun q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ)) ↦
      shePsiExt p L q.2.2 (linearObject L stdNoise q.1)) = shePathLaw p L (γ.map Prod.snd) := by
  exact map_product_sample p L hp hL γ Prod.snd measurable_snd

/-- Prop. S6.6(a) (`measure:lem-Wasserstein#coupled-Langevin-flow`, given invariance in both
volumes): `Law(ψ_K(t), ψ_L(t)) ∈ Γ(μ_K, μ_L)`. -/
theorem isCoupling_sync_of_invariant (p K L t : ℝ) (hp : 1 < p) (hK : 0 < K) (hL : 0 < L)
    (hinvK : ∀ t, 0 ≤ t → (sheKernel p K t).Invariant (gibbs p K))
    (hinvL : ∀ t, 0 ≤ t → (sheKernel p L t).Invariant (gibbs p L)) (ht : 0 ≤ t)
    (γ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ))) (hγ : IsCoupling (gibbs p K) (gibbs p L) γ) :
    IsCoupling (gibbs p K) (gibbs p L) ((noiseP.prod γ).map
      (fun q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ)) ↦
        (timeSlice t (shePsiExt p K q.2.1 (linearObject K stdNoise q.1)),
          timeSlice t (shePsiExt p L q.2.2 (linearObject L stdNoise q.1))))) := by
  let : IsProbabilityMeasure (gibbs p K) :=
    (InfiniteVolume.Gibbs.gibbs_characterization p K hp hK).1
  let : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hzK := measurable_linearObject_ambient isIsonormalPair_stdNoise K hK
  have hzL := measurable_linearObject_ambient isIsonormalPair_stdNoise L hL
  have hFK : Measurable (fun q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ)) =>
      shePsiExt p K q.2.1 (linearObject K stdNoise q.1)) :=
    (measurable_shePsiExt p K hp hK).comp
      ((measurable_fst.comp measurable_snd).prodMk (hzK.comp measurable_fst))
  have hFL : Measurable (fun q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ)) =>
      shePsiExt p L q.2.2 (linearObject L stdNoise q.1)) :=
    (measurable_shePsiExt p L hp hL).comp
      ((measurable_snd.comp measurable_snd).prodMk (hzL.comp measurable_fst))
  have hpair := ((continuous_timeSlice t).measurable.comp hFK).prodMk
    ((continuous_timeSlice t).measurable.comp hFL)
  dsimp only [Function.comp_def] at hpair
  have hmapK := Measure.map_map (continuous_timeSlice t).measurable hFK (μ := noiseP.prod γ)
  have hmapL := Measure.map_map (continuous_timeSlice t).measurable hFL (μ := noiseP.prod γ)
  dsimp only [Function.comp_def] at hmapK hmapL
  constructor
  · rw [Measure.map_map measurable_fst hpair]
    change (noiseP.prod γ).map (fun q => timeSlice t
      (shePsiExt p K q.2.1 (linearObject K stdNoise q.1))) = gibbs p K
    rw [← hmapK, map_sync_fst p K hp hK γ,
      hγ.1, map_timeSlice_shePathLaw_gibbs p K t hp hK hinvK ht]
  · rw [Measure.map_map measurable_snd hpair]
    change (noiseP.prod γ).map (fun q => timeSlice t
      (shePsiExt p L q.2.2 (linearObject L stdNoise q.1))) = gibbs p L
    rw [← hmapL, map_sync_snd p L hp hL γ,
      hγ.2, map_timeSlice_shePathLaw_gibbs p L t hp hL hinvL ht]

/-- Prop. S6.6(c): `Z = z_K - z_L = √2 ζ(k^K - k^L)` almost surely (the kernel form of
L1156–1161). -/
theorem IsIsonormalPair.linearObject_sub_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (K L : ℝ) (hK : 0 < K)
    (hL : 0 < L) (q : ℝ × ℝ) :
    (fun ω ↦ linearObject K W ω q - linearObject L W ω q) =ᵐ[P] fun ω ↦ (Real.sqrt 2 : ℂ) *
      rnoise W (fun z ↦ heatKerM K (max q.1 0) q.2 z - heatKerM L (max q.1 0) q.2 z) ω := by
  have hmK := memLp_heatKerM K (max q.1 0) q.2 hK
  have hmL := memLp_heatKerM L (max q.1 0) q.2 hL
  have hf := hW.linear_ae false 1 (-1) _ _ hmK hmL
  have ht := hW.linear_ae true 1 (-1) _ _ hmK hmL
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at hf ht
  filter_upwards [hW.linearObject_ae_eq K hK q, hW.linearObject_ae_eq L hL q, hf, ht]
    with ω hKq hLq hfalse htrue
  rw [hKq, hLq, ← mul_sub]
  congr 1
  apply Complex.ext
  · exact hfalse.symm
  · exact htrue.symm

private theorem complexGaussian_integrable {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Y : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y) (i : ι) :
    Integrable (Y i) P := by
  apply Integrable.re_im_iff.mp
  constructor
  · simp only [RCLike.re_eq_complex_re]
    simpa only [Bool.false_eq_true, ↓reduceIte] using
      (hY.1.hasGaussianLaw_eval (i, false)).integrable
  · simp only [RCLike.im_eq_complex_im]
    simpa only [↓reduceIte] using (hY.1.hasGaussianLaw_eval (i, true)).integrable

/-- Prop. S6.6(c): `Z = z_K - z_L` is a centred complex Gaussian field. -/
theorem IsIsonormalPair.linearObject_sub_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (K L : ℝ) (hK : 0 < K)
    (hL : 0 < L) :
    IsComplexGaussianFamily P
      (fun (q : ℝ × ℝ) (ω : Ω) ↦ linearObject K W ω q - linearObject L W ω q) := by
  let k : (ℝ × ℝ) → ℝ × ℝ → ℝ := fun q z =>
    heatKerM K (max q.1 0) q.2 z - heatKerM L (max q.1 0) q.2 z
  have hm (q : ℝ × ℝ) : MemLp (k q) 2 stMeasure :=
    (memLp_heatKerM K (max q.1 0) q.2 hK).sub (memLp_heatKerM L (max q.1 0) q.2 hL)
  have hg : IsGaussianProcess (fun qb : (ℝ × ℝ) × Bool =>
      fun ω => Real.sqrt 2 * W qb.2 (k qb.1) ω) P := by
    have hh := (hW.isGaussianProcess.comp_right
      (fun qb : (ℝ × ℝ) × Bool => (qb.2, ⟨k qb.1, hm qb.1⟩))).smul (fun _ => Real.sqrt 2)
    simpa only [Function.comp_def, smul_eq_mul] using hh
  have hGK := (hW.linearObject_gaussian K hK).1
  have hGL := (hW.linearObject_gaussian L hL).1
  refine ⟨hg.congr ?_, fun q => (hGK.2.1 q).sub (hGL.2.1 q), ?_⟩
  · intro qb
    filter_upwards [hW.linearObject_sub_ae_eq K L hK hL qb.1] with ω he
    rw [he]
    cases qb.2 <;>
      simp only [k, Bool.false_eq_true, ↓reduceIte, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, sub_zero, rnoise]
  · intro q
    rw [integral_sub (complexGaussian_integrable hGK q) (complexGaussian_integrable hGL q),
      hGK.2.2 q, hGL.2.2 q, sub_self]

private theorem bucOn_comp {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {T : ℝ} {u : ℝ → ℝ → E} (hu : IsBUCOn T u)
    (g : E → F) (hg : Continuous g) : IsBUCOn T (fun t x => g (u t x)) := by
  obtain ⟨C, hC⟩ := hu.1
  let B := max C 0
  have hmap : MapsTo (fun q : ℝ × ℝ => u q.1 q.2) (Icc 0 T ×ˢ univ)
      (Metric.closedBall 0 B) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC q.1 hq.1 q.2).trans (le_max_left C 0)
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨⟨D, fun t ht x => hD _ (hmap (show (t, x) ∈ _ from ⟨ht, mem_univ x⟩))⟩, ?_⟩
  exact ((isCompact_closedBall (0 : E) B).uniformContinuousOn_of_continuous hg.continuousOn).comp
    hu.2 hmap

private theorem bucOn_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {T : ℝ} {u : ℝ → ℝ → E} {v : ℝ → ℝ → F} (hu : IsBUCOn T u) (hv : IsBUCOn T v) :
    IsBUCOn T (fun t x => (u t x, v t x)) := by
  obtain ⟨C, hC⟩ := hu.1
  obtain ⟨D, hD⟩ := hv.1
  refine ⟨⟨max C D, fun t ht x => max_le_max (hC t ht x) (hD t ht x)⟩, ?_⟩
  rw [uniformContinuousOn_iff_restrict]
  exact (uniformContinuousOn_iff_restrict.mp hu.2).prodMk
    (uniformContinuousOn_iff_restrict.mp hv.2)

private theorem bucOn_add {T : ℝ} {u v : ℝ → ℝ → ℂ}
    (hu : IsBUCOn T u) (hv : IsBUCOn T v) : IsBUCOn T (fun t x => u t x + v t x) :=
  bucOn_comp (bucOn_pair hu hv) (fun q : ℂ × ℂ => q.1 + q.2) (by fun_prop)

private theorem bucOn_neg {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsBUCOn T u) :
    IsBUCOn T (fun t x => -u t x) := bucOn_comp hu (fun z : ℂ => -z) (by fun_prop)

private theorem bucOn_sub {T : ℝ} {u v : ℝ → ℝ → ℂ} (hu : IsBUCOn T u) (hv : IsBUCOn T v) :
    IsBUCOn T (fun t x => u t x - v t x) :=
  bucOn_comp (bucOn_pair hu hv) (fun q : ℂ × ℂ => q.1 - q.2) (by fun_prop)

private theorem bucOn_slice {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsBUCOn T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IsBUC (u t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.1
    exact ⟨C, hC t ht⟩
  · apply uniformContinuousOn_univ.mp
    exact hu.2.comp (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)

private theorem heatSG_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b t : ℝ) (f : ℝ → E) (x : ℝ) :
    heatSG b t (fun y => -f y) x = -heatSG b t f x := by
  unfold heatSG
  split_ifs
  · simp only [smul_neg, integral_neg]
  · rfl

private theorem duhamelD_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : ℝ) (G : ℝ → ℝ → E) (t x : ℝ) :
    duhamelD b (fun s y => -G s y) t x = -duhamelD b G t x := by
  unfold duhamelD
  simp_rw [heatSG_neg]
  exact intervalIntegral.integral_neg

private theorem continuousOn_heatSG_forcing (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G) (x : ℝ) :
    ContinuousOn (fun s => heatSG b (t - s) (G s) x) (Icc 0 t) := by
  intro s₀ hs₀
  have hs₀T : s₀ ∈ Icc 0 T := ⟨hs₀.1, hs₀.2.trans ht.2⟩
  have hfix : ContinuousOn (fun s => heatSG b (t - s) (G s₀) x) (Icc 0 t) := by
    exact ((bucOn_slice hG hs₀T).isBUCOn_heatSG b T).2.continuousOn.comp
      (show ContinuousOn (fun s : ℝ => (t - s, x)) (Icc 0 t) from by fun_prop)
      (fun s hs => ⟨⟨by linarith [hs.2], by linarith [hs.1, ht.2]⟩, mem_univ x⟩)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C := Real.exp (|b| * T)
  have hC : 0 < C := Real.exp_pos _
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp hG.2
    (ε / (2 * C)) (by positivity)
  obtain ⟨η, hη, hfixη⟩ := Metric.continuousWithinAt_iff.mp (hfix s₀ hs₀)
    (ε / 2) (by positivity)
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro s hs hss
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hdiff (y : ℝ) : ‖G s y - G s₀ y‖ ≤ ε / (2 * C) := by
    have hdist := hUC (s, y) ⟨hsT, mem_univ y⟩ (s₀, y) ⟨hs₀T, mem_univ y⟩
      (by simpa only [dist_prod_same_right] using hss.trans_le (min_le_left δ η))
    rw [dist_eq_norm] at hdist
    exact hdist.le
  have hslice := bucOn_slice hG hsT
  have hslice₀ := bucOn_slice hG hs₀T
  have hcontinuous : Continuous (G s - G s₀) := hslice.2.continuous.sub hslice₀.2.continuous
  have hτ : 0 ≤ t - s := sub_nonneg.mpr hs.2
  have hτT : t - s ≤ T := by linarith [hs.1, ht.2]
  have hExp : Real.exp (-b * (t - s)) ≤ C := by
    apply Real.exp_le_exp.mpr
    calc
      -b * (t - s) ≤ |b| * (t - s) :=
        mul_le_mul_of_nonneg_right (neg_le_abs b) hτ
      _ ≤ |b| * T := mul_le_mul_of_nonneg_left hτT (abs_nonneg b)
  have hNorm := norm_heatSG_le b (t - s) hτ (G s - G s₀) hcontinuous
    (ε / (2 * C)) hdiff x
  have hSub := congrFun (heatSG_sub b (t - s) (G s) (G s₀)
    hslice.2.continuous hslice₀.2.continuous hslice.1 hslice₀.1) x
  simp only [Pi.sub_apply] at hSub
  have hNorm' : dist (heatSG b (t - s) (G s) x) (heatSG b (t - s) (G s₀) x) ≤ ε / 2 := by
    rw [dist_eq_norm, ← hSub]
    calc
      ‖heatSG b (t - s) (G s - G s₀) x‖ ≤ Real.exp (-b * (t - s)) * (ε / (2 * C)) := hNorm
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_right hExp (by positivity)
      _ = ε / 2 := by field_simp
  calc
    _ ≤ dist (heatSG b (t - s) (G s) x) (heatSG b (t - s) (G s₀) x) +
        dist (heatSG b (t - s) (G s₀) x) (heatSG b (t - s₀) (G s₀) x) := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add_of_le_of_lt hNorm' (hfixη hs (hss.trans_le (min_le_right δ η)))
    _ = ε := by ring

private theorem duhamelD_sub (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (F G : ℝ → ℝ → ℂ) (hF : IsBUCOn T F) (hG : IsBUCOn T G) (x : ℝ) :
    duhamelD b (fun s y => F s y - G s y) t x = duhamelD b F t x - duhamelD b G t x := by
  have hi (H : ℝ → ℝ → ℂ) (hH : IsBUCOn T H) :
      IntervalIntegrable (fun s => heatSG b (t - s) (H s) x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_heatSG_forcing b T t ht H hH x
  unfold duhamelD
  rw [← intervalIntegral.integral_sub (hi F hF) (hi G hG)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hFs := bucOn_slice hF hsT
  have hGs := bucOn_slice hG hsT
  have he := congrFun (heatSG_sub b (t - s) (F s) (G s)
    hFs.2.continuous hGs.2.continuous hFs.1 hGs.1) x
  simpa only [Pi.sub_def] using he

private theorem periodic_bucOn (P T : ℝ) (hP : 0 < P) (u : ℝ → ℝ → ℂ)
    (hu : Continuous (fun q : ℝ × ℝ => u q.1 q.2))
    (hper : ∀ t, Function.Periodic (u t) P) : IsBUCOn T u := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod (isCompact_Icc (a := (0 : ℝ)) (b := P))
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
  refine ⟨⟨C, ?_⟩, ?_⟩
  · intro t ht x
    obtain ⟨y, hy, heq⟩ := (hper t).exists_mem_Ico₀ hP x
    rw [heq]
    exact hC (t, y) ⟨ht, hy.1, hy.2.le⟩
  · have hcompact := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := P + 1))
    have huc := hcompact.uniformContinuousOn_of_continuous hu.continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc ⊢
    intro ε hε
    obtain ⟨δ, hδ, hd⟩ := huc ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
    intro q hq r hr hqr
    obtain ⟨n, hn⟩ := existsUnique_sub_zsmul_mem_Ico hP q.2 0
    let d : ℝ := n • P
    have hq0 : q.2 - d ∈ Ico 0 P := by simpa only [zero_add] using hn.1
    have hdist : dist (q.1, q.2 - d) (r.1, r.2 - d) = dist q r := by
      simp only [Prod.dist_eq, dist_sub_right]
    have hxy : |q.2 - r.2| < 1 := by
      exact (le_max_right (dist q.1 r.1) (dist q.2 r.2)).trans_lt
        (hqr.trans_le (min_le_right _ _))
    have hr0 : r.2 - d ∈ Icc (-1) (P + 1) := by
      rw [abs_lt] at hxy
      constructor <;> linarith [hq0.1, hq0.2]
    have he := hd (q.1, q.2 - d) ⟨hq.1, by constructor <;> linarith [hq0.1, hq0.2]⟩
      (r.1, r.2 - d) ⟨hr.1, hr0⟩ (hdist ▸ hqr.trans_le (min_le_left _ _))
    simpa only [d, (hper q.1).sub_zsmul_eq n, (hper r.1).sub_zsmul_eq n] using he

private theorem periodic_buc (P : ℝ) (hP : 0 < P) (φ : C(ℝ, ℂ))
    (hφ : Function.Periodic φ P) : IsBUC ⇑φ :=
  bucOn_slice (periodic_bucOn P 0 hP (fun _ x => φ x)
    (φ.continuous.comp continuous_snd) (fun _ => hφ)) ⟨le_rfl, le_rfl⟩

private theorem linSpace_forcing (M : ℝ) (hM : 0 < M) (z : C(ℝ × ℝ, ℂ))
    (hz : z ∈ linSpace M) : IsForcing z := by
  intro T _
  exact periodic_bucOn (2 * Real.pi * M) T (by positivity) (fun t x => z (t, x))
    z.continuous (fun t x => hz.2.1 t x)

private theorem sync_energy (p : ℝ) (hp : 1 < p) (a b z : ℂ) :
    2 * (starRingEnd ℂ (a - b - z) * (-(nlsNonlin p a - nlsNonlin p b))).re ≤
      2 * (‖a‖ + ‖b‖) ^ p * ‖z‖ := by
  have hm := (nlsNonlin_monotone p hp a b).2.trans (nlsNonlin_monotone p hp a b).1
  have hn := norm_nlsNonlin_sub_le_add_rpow p hp a b
  have hr := Complex.re_le_norm (starRingEnd ℂ z * (nlsNonlin p a - nlsNonlin p b))
  rw [norm_mul, Complex.norm_conj] at hr
  have hb := mul_le_mul_of_nonneg_left hn (norm_nonneg z)
  have he : 2 * (starRingEnd ℂ (a - b - z) * (-(nlsNonlin p a - nlsNonlin p b))).re =
      -2 * ((nlsNonlin p a - nlsNonlin p b) * starRingEnd ℂ (a - b)).re +
        2 * (starRingEnd ℂ z * (nlsNonlin p a - nlsNonlin p b)).re := by
    rw [map_sub, mul_neg, sub_mul, Complex.neg_re, Complex.sub_re,
      mul_comm (starRingEnd ℂ (a - b)) (nlsNonlin p a - nlsNonlin p b)]
    ring
  rw [he]
  nlinarith

private theorem heatSG_real_mul (b t C : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    heatSG b t (fun y => C * f y) x = C * heatSG b t f x := by
  unfold heatSG
  split_ifs
  · simp only [smul_eq_mul]
    simp_rw [mul_left_comm _ C]
    exact integral_const_mul C _
  · rfl

private theorem duhamelD_real_mul (b C : ℝ) (G : ℝ → ℝ → ℝ) (t x : ℝ) :
    duhamelD b (fun s y => C * G s y) t x = C * duhamelD b G t x := by
  unfold duhamelD
  simp_rw [heatSG_real_mul]
  exact intervalIntegral.integral_const_mul C _

private theorem duhamelD_congr_slab {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {b T t : ℝ} (ht : t ∈ Icc 0 T) {F G : ℝ → ℝ → E}
    (h : ∀ s ∈ Icc 0 T, ∀ x, F s x = G s x) (x : ℝ) :
    duhamelD b F t x = duhamelD b G t x := by
  unfold duhamelD
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  dsimp only
  rw [show F s = G s from funext (h s ⟨hs.1, hs.2.trans ht.2⟩)]

/-- Lemma S6.7 (mild-form route, Deviation 20; replaces (3.45), (3.46)): for every forcing pair and
datum pair, `|r|² ≤ S_2(t)|Φ_K - Φ_L|² + 2𝒟_2((|ψ_K| + |ψ_L|)^p |Z|)`,
`r = ψ_K - ψ_L - Z`, `Z = z_K - z_L`. -/
theorem sync_duhamel_ineq (p K L : ℝ) (hp : 1 < p) (hK : 0 < K) (hL : 0 < L) (φK φL : C(ℝ, ℂ))
    (hφK : φK ∈ perSet K) (hφL : φL ∈ perSet L) (zK zL : C(ℝ × ℝ, ℂ)) (hzK : zK ∈ linSpace K)
    (hzL : zL ∈ linSpace L) (t x : ℝ) (ht : 0 ≤ t) :
    ‖shePsi p φK zK (t, x) - shePsi p φL zL (t, x) - (zK (t, x) - zL (t, x))‖ ^ 2 ≤
      heatSG 2 t (fun y ↦ ‖φK y - φL y‖ ^ 2) x +
        2 * duhamelD 2 (fun s y ↦ (‖shePsi p φK zK (s, y)‖ + ‖shePsi p φL zL (s, y)‖) ^ p *
          ‖zK (s, y) - zL (s, y)‖) t x := by
  let T := t + 1
  have hT : 0 < T := by dsimp only [T]; linarith
  have htT : t ∈ Icc 0 T := ⟨ht, by dsimp only [T]; linarith⟩
  have hφKb := periodic_buc (2 * Real.pi * K) (by positivity) φK hφK
  have hφLb := periodic_buc (2 * Real.pi * L) (by positivity) φL hφL
  have hzKf := linSpace_forcing K hK zK hzK
  have hzLf := linSpace_forcing L hL zL hzL
  have hvK := (isRemSol_remSol p hp φK hφKb zK hzKf).2 T hT
  have hvL := (isRemSol_remSol p hp φL hφLb zL hzLf).2 T hT
  let u : ℝ → ℝ → ℂ := fun s y => shePsi p φK zK (s, y)
  let v : ℝ → ℝ → ℂ := fun s y => shePsi p φL zL (s, y)
  let r : ℝ → ℝ → ℂ := fun s y => remSol p φK zK (s, y) - remSol p φL zL (s, y)
  let Z : ℝ → ℝ → ℂ := fun s y => zK (s, y) - zL (s, y)
  let F : ℝ → ℝ → ℂ := fun s y => nlsNonlin p (u s y) - nlsNonlin p (v s y)
  have hu : IsBUCOn T u := bucOn_add hvK.1 (hzKf T hT)
  have hv : IsBUCOn T v := bucOn_add hvL.1 (hzLf T hT)
  have hr : IsBUCOn T r := bucOn_sub hvK.1 hvL.1
  have hZ : IsBUCOn T Z := bucOn_sub (hzKf T hT) (hzLf T hT)
  have hFK := isBUCOn_nlsNonlin_comp p T hp u hu
  have hFL := isBUCOn_nlsNonlin_comp p T hp v hv
  have hF : IsBUCOn T F := bucOn_sub hFK hFL
  have hΓ := bucOn_neg hF
  have hφd : IsBUC (fun y => φK y - φL y) :=
    ⟨⟨hφKb.1.choose + hφLb.1.choose, fun y => (norm_sub_le _ _).trans
      (add_le_add (hφKb.1.choose_spec y) (hφLb.1.choose_spec y))⟩, hφKb.2.sub hφLb.2⟩
  have heq (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) :
      heatSG 1 s (fun y => φK y - φL y) y + duhamelD 1 (fun s y => -F s y) s y = r s y := by
    have hSG := congrFun (heatSG_sub 1 s φK φL hφKb.2.continuous hφLb.2.continuous
      hφKb.1 hφLb.1) y
    have hD := duhamelD_sub 1 T s hs (fun s y => nlsNonlin p (u s y))
      (fun s y => nlsNonlin p (v s y)) hFK hFL y
    simp only [Pi.sub_def] at hSG
    rw [duhamelD_neg, hSG]
    change _ - _ = r s y
    rw [hD]
    dsimp only [r]
    have heK := hvK.2 s hs y
    have heL := hvL.2 s hs y
    dsimp only at heK heL
    rw [heK, heL]
    change (_ - _) - (_ - _) = (_ - _) - (_ - _)
    dsimp only [u, v, shePsi, ContinuousMap.add_apply]
    ring
  let A : ℝ → ℝ → ℝ := fun s y => 2 * (starRingEnd ℂ (r s y) * (-F s y)).re
  let B : ℝ → ℝ → ℝ := fun s y => (‖u s y‖ + ‖v s y‖) ^ p * ‖Z s y‖
  have hA : IsBUCOn T A := bucOn_comp (bucOn_pair hr hΓ)
    (fun q : ℂ × ℂ => 2 * (starRingEnd ℂ q.1 * q.2).re) (by fun_prop)
  have hB : IsBUCOn T B := bucOn_comp (bucOn_pair (bucOn_pair hu hv) hZ)
    (fun q : (ℂ × ℂ) × ℂ => (‖q.1.1‖ + ‖q.1.2‖) ^ p * ‖q.2‖)
    (((Real.continuous_rpow_const (show 0 ≤ p by linarith)).comp (by fun_prop)).mul (by fun_prop))
  have h2B : IsBUCOn T (fun s y => 2 * B s y) := bucOn_comp hB (fun q : ℝ => 2 * q) (by fun_prop)
  have hpoint (s : ℝ) (_hs : s ∈ Icc 0 T) (y : ℝ) : A s y ≤ 2 * B s y := by
    have hrel : r s y = u s y - v s y - Z s y := by
      dsimp only [r, u, v, Z, shePsi, ContinuousMap.add_apply]
      ring
    dsimp only [A, B, F]
    rw [hrel]
    simpa only [mul_assoc] using sync_energy p hp (u s y) (v s y) (Z s y)
  have hk := kato_duhamel 1 T hT (fun y => φK y - φL y) (fun s y => -F s y) hφd hΓ t htT x
  rw [heq t htT x] at hk
  have hDcongr : duhamelD 2 (fun s y => 2 * (starRingEnd ℂ
      (heatSG 1 s (fun y => φK y - φL y) y + duhamelD 1 (fun s y => -F s y) s y) *
        (-F s y)).re) t x =
      duhamelD 2 A t x := by
    apply duhamelD_congr_slab htT
    intro s hs y
    rw [heq s hs y]
  simp only [mul_one] at hk
  rw [hDcongr] at hk
  have hcomp := duhamelD_mono 2 T A (fun s y => 2 * B s y) hA h2B hpoint t htT x
  rw [duhamelD_real_mul 2 2 B t x] at hcomp
  have hrel : shePsi p φK zK (t, x) - shePsi p φL zL (t, x) -
      (zK (t, x) - zL (t, x)) = r t x := by
    dsimp only [r, shePsi, ContinuousMap.add_apply]
    ring
  rw [hrel]
  exact hk.trans (add_le_add_right hcomp _)

end InfiniteVolume.Stochastic
