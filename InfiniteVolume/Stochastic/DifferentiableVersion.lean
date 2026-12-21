module

public import InfiniteVolume.Stochastic.Noise
import InfiniteVolume.Stochastic.Chaining
import InfiniteVolume.Stochastic.WienerFubini
import Mathlib.Topology.ExtendFrom
import Mathlib.Topology.UniformSpace.UniformEmbedding
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiable versions of Gaussian fields

The differentiable version used in the proof of Lemma 3.14 (lines 1162–1171). Lipschitz
Hilbert-space kernels have continuous Gaussian modifications; the noise isometry and Bochner
integration transfer the fundamental theorem of calculus to simultaneous pathwise integral
identities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

section

private abbrev VersionBox : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

private abbrev VersionGrid := parabolicGrid 0 0

private theorem versionGrid_countable : VersionGrid.Countable := by
  apply (Set.countable_range fun n : ℕ × ℕ × ℕ =>
    ((n.2.1 : ℝ) / (4 : ℝ) ^ n.1, (n.2.2 : ℝ) / (2 : ℝ) ^ n.1)).mono
  intro d hd
  obtain ⟨m, i, j, _, _, rfl⟩ := hd
  exact ⟨(m, i, j), by simp⟩

private theorem versionGrid_subset_box : VersionGrid ⊆ VersionBox := by
  intro d hd
  obtain ⟨m, i, j, hi, hj, rfl⟩ := hd
  have hi' : (i : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hi
  have hj' : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj
  simp only [VersionBox, Set.mem_prod, Set.mem_Icc, zero_add]
  exact ⟨⟨by positivity, (div_le_one (by positivity)).2 hi'⟩,
    ⟨by positivity, (div_le_one (by positivity)).2 hj'⟩⟩

private def versionUnitClamp (x : ℝ) : ℝ := max 0 (min 1 x)

private def versionClamp (q : ℝ × ℝ) : VersionBox :=
  ⟨(versionUnitClamp q.1, versionUnitClamp q.2), by
    simp only [VersionBox, Set.mem_prod, Set.mem_Icc]
    constructor
    · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    · exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩⟩

private theorem versionClamp_eq_of_mem (q : ℝ × ℝ) (hq : q ∈ VersionGrid) :
    (versionClamp q : ℝ × ℝ) = q := by
  have hb := versionGrid_subset_box hq
  simp only [VersionBox, Set.mem_prod, Set.mem_Icc] at hb
  apply Prod.ext
  · simp [versionClamp, versionUnitClamp, min_eq_right hb.1.2, max_eq_right hb.1.1]
  · simp [versionClamp, versionUnitClamp, min_eq_right hb.2.2, max_eq_right hb.2.1]

private theorem versionClamp_eq_of_box (q : VersionBox) : versionClamp q.1 = q := by
  have h := q.2
  simp only [VersionBox, Set.mem_prod, Set.mem_Icc] at h
  apply Subtype.ext
  apply Prod.ext
  · simp [versionClamp, versionUnitClamp, min_eq_right h.1.2, max_eq_right h.1.1]
  · simp [versionClamp, versionUnitClamp, min_eq_right h.2.2, max_eq_right h.2.1]

private def versionGridInBox : Set VersionBox :=
  {q | (q : ℝ × ℝ) ∈ VersionGrid}

private def versionRoundRaw (n : ℕ) (q : VersionBox) : ℝ × ℝ :=
  ((Nat.floor (q.1.1 * (4 : ℝ) ^ n) : ℝ) / (4 : ℝ) ^ n,
    (Nat.floor (q.1.2 * (2 : ℝ) ^ n) : ℝ) / (2 : ℝ) ^ n)

private theorem versionRoundRaw_mem (n : ℕ) (q : VersionBox) :
    versionRoundRaw n q ∈ VersionGrid := by
  have hi : Nat.floor (q.1.1 * (4 : ℝ) ^ n) ≤ 4 ^ n := by
    apply Nat.floor_le_of_le
    have hq := q.2.1.2
    have hp : 0 ≤ (4 : ℝ) ^ n := by positivity
    have hprod : q.1.1 * (4 : ℝ) ^ n ≤ (4 : ℝ) ^ n := by
      calc
        _ ≤ 1 * (4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hq hp
        _ = _ := one_mul _
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hprod
  have hj : Nat.floor (q.1.2 * (2 : ℝ) ^ n) ≤ 2 ^ n := by
    apply Nat.floor_le_of_le
    have hq := q.2.2.2
    have hp : 0 ≤ (2 : ℝ) ^ n := by positivity
    have hprod : q.1.2 * (2 : ℝ) ^ n ≤ (2 : ℝ) ^ n := by
      calc
        _ ≤ 1 * (2 : ℝ) ^ n := mul_le_mul_of_nonneg_right hq hp
        _ = _ := one_mul _
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using hprod
  refine ⟨n, Nat.floor (q.1.1 * (4 : ℝ) ^ n), Nat.floor (q.1.2 * (2 : ℝ) ^ n),
    hi, hj, ?_⟩
  simp [versionRoundRaw]

private def versionRound (n : ℕ) (q : VersionBox) : VersionBox :=
  ⟨versionRoundRaw n q, versionGrid_subset_box (versionRoundRaw_mem n q)⟩

private theorem versionRound_error (n : ℕ) (q : VersionBox) :
    |q.1.1 - (versionRound n q).1.1| ≤ 1 / (4 : ℝ) ^ n ∧
      |q.1.2 - (versionRound n q).1.2| ≤ 1 / (2 : ℝ) ^ n := by
  have hcoord (a u : ℝ) (b : ℕ) (hb : 0 < b) (hau : a ≤ u) :
      |u - (a + (Nat.floor ((u - a) * (b : ℝ) ^ n) : ℝ) / (b : ℝ) ^ n)| ≤
        1 / (b : ℝ) ^ n := by
    have hnon : 0 ≤ (u - a) * (b : ℝ) ^ n := by positivity
    have hlo := Nat.floor_le hnon
    have hhi := Nat.lt_floor_add_one ((u - a) * (b : ℝ) ^ n)
    have hp : 0 < (b : ℝ) ^ n := by positivity
    have hFlo : (Nat.floor ((u - a) * (b : ℝ) ^ n) : ℝ) / (b : ℝ) ^ n ≤ u - a :=
      (div_le_iff₀ hp).mpr hlo
    have hFhi : u - a < ((Nat.floor ((u - a) * (b : ℝ) ^ n) : ℝ) + 1) /
        (b : ℝ) ^ n := (lt_div_iff₀ hp).mpr hhi
    rw [add_div] at hFhi
    rw [abs_of_nonneg (by linarith)]
    linarith
  constructor
  · simpa [versionRound, versionRoundRaw] using hcoord 0 q.1.1 4 (by norm_num) q.2.1.1
  · simpa [versionRound, versionRoundRaw] using hcoord 0 q.1.2 2 (by norm_num) q.2.2.1

private theorem versionGrid_dense : Dense versionGridInBox := by
  apply Metric.dense_iff.mpr
  intro q r hr
  have hpow4 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmax : Tendsto (fun n : ℕ => max ((1 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n))
      atTop (𝓝 0) := by simpa using hpow4.max hpow2
  have hdist : Tendsto (fun n : ℕ => dist (versionRound n q) q) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hmax
    have he := versionRound_error n q
    have he₁ : |(versionRound n q).1.1 - q.1.1| ≤ (1 / 4 : ℝ) ^ n := by
      simpa [abs_sub_comm, one_div] using he.1
    have he₂ : |(versionRound n q).1.2 - q.1.2| ≤ (1 / 2 : ℝ) ^ n := by
      simpa [abs_sub_comm, one_div] using he.2
    simpa only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, one_div] using
      max_le_max he₁ he₂
  have hball := hdist.eventually (Iio_mem_nhds hr)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 hball
  exact ⟨versionRound n q, hn n le_rfl, versionRoundRaw_mem n q⟩

private theorem scaledRnoise_isComplexGaussianFamily {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (k : ℝ × ℝ → Lp ℝ 2 stMeasure) :
    IsComplexGaussianFamily P
      (fun d : VersionGrid => fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k d) ω) := by
  let hMem (d : VersionGrid) : MemLp (⇑(k d) : ℝ × ℝ → ℝ) 2 stMeasure := Lp.memLp _
  have hG : IsGaussianProcess
      (fun q : VersionGrid × Bool => fun ω => W q.2 (⇑(k q.1)) ω) P :=
    hW.isGaussianProcess.comp_right fun q : VersionGrid × Bool =>
      (q.2, ⟨⇑(k q.1), hMem q.1⟩)
  refine ⟨?_, ?_, ?_⟩
  · have hscaled := hG.comp_left fun _ ↦
      (Real.sqrt 2) • (ContinuousLinearMap.id ℝ ℝ)
    convert hscaled using 1
    ext q ω
    cases q.2 <;> simp [rnoise, Complex.mul_re, Complex.mul_im]
  · intro d
    have hm0 := hW.measurable false (⇑(k d)) (hMem d)
    have hm1 := hW.measurable true (⇑(k d)) (hMem d)
    change Measurable (fun ω ↦ (Real.sqrt 2 : ℂ) *
      ⟨W false (⇑(k d)) ω, W true (⇑(k d)) ω⟩)
    have hmPair : Measurable (fun ω ↦
        (W false (⇑(k d)) ω, W true (⇑(k d)) ω)) := hm0.prodMk hm1
    have hmNoise : Measurable (fun ω ↦
        (⟨W false (⇑(k d)) ω, W true (⇑(k d)) ω⟩ : ℂ)) :=
      (MeasurableEquiv.measurable Complex.measurableEquivRealProd.symm).comp hmPair
    exact (continuous_const.mul continuous_id).measurable.comp hmNoise
  · intro d
    have hI0 : ∫ ω, W false (⇑(k d)) ω ∂P = 0 := hW.integral_eq_zero false _ (hMem d)
    have hI1 : ∫ ω, W true (⇑(k d)) ω ∂P = 0 := hW.integral_eq_zero true _ (hMem d)
    have hInt0 : Integrable (fun ω ↦ W false (⇑(k d)) ω) P :=
      (hW.isGaussianProcess.hasGaussianLaw_eval
        (false, ⟨⇑(k d), hMem d⟩)).integrable
    have hInt1 : Integrable (fun ω ↦ W true (⇑(k d)) ω) P :=
      (hW.isGaussianProcess.hasGaussianLaw_eval
        (true, ⟨⇑(k d), hMem d⟩)).integrable
    have hIntNoise : Integrable (fun ω ↦ rnoise W (⇑(k d)) ω) P :=
      Integrable.re_im_iff.mp ⟨by simpa [rnoise] using hInt0,
        by simpa [rnoise] using hInt1⟩
    have hmean : ∫ ω, rnoise W (⇑(k d)) ω ∂P = 0 := by
      apply Complex.ext
      · change RCLike.re (∫ ω, rnoise W (⇑(k d)) ω ∂P) = 0
        rw [← integral_re hIntNoise]
        simpa [rnoise] using hI0
      · change RCLike.im (∫ ω, rnoise W (⇑(k d)) ω ∂P) = 0
        rw [← integral_im hIntNoise]
        simpa [rnoise] using hI1
    rw [integral_const_mul, hmean]
    simp

private theorem realNoise_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 stMeasure) : MemLp (W j f) 2 P := by
  exact (hW.isGaussianProcess.hasGaussianLaw_eval (j, ⟨f, hf⟩)).memLp_two

private theorem scaledRnoise_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 stMeasure) :
    MemLp (fun ω => (Real.sqrt 2 : ℂ) * rnoise W f ω) 2 P := by
  apply memLp_re_im_iff.mp
  constructor
  · have h := (realNoise_memLp hW false f hf).const_mul (Real.sqrt 2)
    simpa [rnoise, Complex.mul_re] using h
  · have h := (realNoise_memLp hW true f hf).const_mul (Real.sqrt 2)
    simpa [rnoise, Complex.mul_im] using h

private theorem kernel_integral_sq_eq_norm_sq (f : Lp ℝ 2 stMeasure) :
    ∫ z, f z * f z ∂stMeasure = ‖f‖ ^ 2 := by
  calc
    ∫ z, f z * f z ∂stMeasure = ⟪f, f⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      congr 1
    _ = ‖f‖ ^ 2 := real_inner_self_eq_norm_sq f

private theorem scaledRnoise_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (f : ℝ × ℝ → ℝ) (hf : MemLp f 2 stMeasure) :
    ∫ ω, ‖(Real.sqrt 2 : ℂ) * rnoise W f ω‖ ^ 2 ∂P = 4 * ‖hf.toLp f‖ ^ 2 := by
  have h0 := realNoise_memLp hW false f hf
  have h1 := realNoise_memLp hW true f hf
  have hi0 : Integrable (fun ω => W false f ω * W false f ω) P := h0.integrable_mul h0
  have hi1 : Integrable (fun ω => W true f ω * W true f ω) P := h1.integrable_mul h1
  calc
    ∫ ω, ‖(Real.sqrt 2 : ℂ) * rnoise W f ω‖ ^ 2 ∂P =
        ∫ ω, 2 * (W false f ω ^ 2 + W true f ω ^ 2) ∂P := by
      apply integral_congr_ae
      filter_upwards with ω
      calc
        ‖(Real.sqrt 2 : ℂ) * rnoise W f ω‖ ^ 2 =
            ‖(Real.sqrt 2 : ℂ)‖ ^ 2 * ‖rnoise W f ω‖ ^ 2 := by
          rw [norm_mul]
          ring
        _ = 2 * (W false f ω ^ 2 + W true f ω ^ 2) := by
          have hsqrt : ‖(Real.sqrt 2 : ℂ)‖ ^ 2 = 2 := by
            rw [Complex.norm_def, Complex.normSq_ofReal,
              Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num),
              Real.sq_sqrt (by norm_num)]
          rw [hsqrt, Complex.sq_norm, Complex.normSq_apply]
          simp [rnoise]
          ring
    _ = 2 * (∫ ω, W false f ω * W false f ω ∂P +
        ∫ ω, W true f ω * W true f ω ∂P) := by
      simp_rw [pow_two]
      rw [integral_const_mul, integral_add hi0 hi1]
    _ = 4 * ∫ z, f z * f z ∂stMeasure := by
      rw [hW.integral_mul false false f f hf hf,
        hW.integral_mul true true f f hf hf]
      simp only [ite_true]
      ring
    _ = 4 * ‖hf.toLp f‖ ^ 2 := by
      have heq : ∫ z, f z * f z ∂stMeasure =
          ∫ z, (hf.toLp f) z * (hf.toLp f) z ∂stMeasure := by
        apply integral_congr_ae
        filter_upwards [hf.coeFn_toLp] with z hz
        simp [hz]
      rw [heq, kernel_integral_sq_eq_norm_sq]

private theorem scaledRnoise_increment_integral_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (f g : ℝ × ℝ → ℝ)
    (hf : MemLp f 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    ∫ ω, ‖(Real.sqrt 2 : ℂ) * rnoise W f ω -
      (Real.sqrt 2 : ℂ) * rnoise W g ω‖ ^ 2 ∂P =
        4 * dist (hf.toLp f) (hg.toLp g) ^ 2 := by
  have h0 := hW.linear_ae false 1 (-1) f g hf hg
  have h1 := hW.linear_ae true 1 (-1) f g hf hg
  have h0' : W false (f - g) =ᵐ[P] fun ω => W false f ω - W false g ω := by
    filter_upwards [h0] with ω hω
    have hfun : (fun z => 1 * f z + -1 * g z) = f - g := by
      funext z
      change 1 * f z + -1 * g z = f z - g z
      ring
    rw [hfun] at hω
    simpa [sub_eq_add_neg] using hω
  have h1' : W true (f - g) =ᵐ[P] fun ω => W true f ω - W true g ω := by
    filter_upwards [h1] with ω hω
    have hfun : (fun z => 1 * f z + -1 * g z) = f - g := by
      funext z
      change 1 * f z + -1 * g z = f z - g z
      ring
    rw [hfun] at hω
    simpa [sub_eq_add_neg] using hω
  have hEq : (fun ω => (Real.sqrt 2 : ℂ) * rnoise W (f - g) ω) =ᵐ[P]
      fun ω => (Real.sqrt 2 : ℂ) * rnoise W f ω -
        (Real.sqrt 2 : ℂ) * rnoise W g ω := by
    filter_upwards [h0', h1'] with ω h0ω h1ω
    apply Complex.ext <;> simp [rnoise, h0ω, h1ω] <;> ring_nf
  have hIntEq : ∫ ω, ‖(Real.sqrt 2 : ℂ) * rnoise W f ω -
      (Real.sqrt 2 : ℂ) * rnoise W g ω‖ ^ 2 ∂P =
        ∫ ω, ‖(Real.sqrt 2 : ℂ) * rnoise W (f - g) ω‖ ^ 2 ∂P := by
    apply integral_congr_ae
    filter_upwards [hEq] with ω hω
    rw [← hω]
  have hfg : MemLp (f - g) 2 stMeasure := hf.sub hg
  rw [hIntEq, scaledRnoise_integral_norm_sq hW (f - g) hfg]
  have hLp : hfg.toLp (f - g) = hf.toLp f - hg.toLp g := hf.toLp_sub hg
  rw [hLp, dist_eq_norm]

private theorem versionKernel_ae_uniformContinuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (k : VersionBox → Lp ℝ 2 stMeasure)
    (K : ℝ≥0) (hK : LipschitzOnWith K k Set.univ) :
    ∀ᵐ ω ∂P, UniformContinuousOn
      (fun d : ℝ × ℝ => (Real.sqrt 2 : ℂ) *
        rnoise W ⇑(k (versionClamp d)) ω) VersionGrid := by
  let X (d : ℝ × ℝ) (ω : Ω) : ℂ :=
    (Real.sqrt 2 : ℂ) * rnoise W ⇑(k (versionClamp d)) ω
  let q0 : VersionBox := ⟨(0, 0), by norm_num [VersionBox]⟩
  let A : ℝ := 1 + 4 * (K : ℝ) ^ 2 + 4 * ‖k q0‖ ^ 2
  have hA : 0 < A := by
    dsimp [A]
    positivity
  have hX : IsComplexGaussianFamily P
      (fun d : VersionGrid => X d.1) := by
    exact scaledRnoise_isComplexGaussianFamily hW (fun q => k (versionClamp q))
  have hzero : versionClamp (0, 0) = q0 := by
    apply Subtype.ext
    simp [versionClamp, versionUnitClamp, q0]
  have h0 : ∫ ω, ‖X (0, 0) ω‖ ^ 2 ∂P ≤ A := by
    have hvar := scaledRnoise_integral_norm_sq hW ⇑(k q0) (Lp.memLp _)
    calc
      _ = 4 * ‖k q0‖ ^ 2 := by
        simpa [X, hzero] using hvar
      _ ≤ A := by dsimp [A]; nlinarith [sq_nonneg (K : ℝ)]
  have hinc : ∀ d ∈ VersionGrid, ∀ e ∈ VersionGrid,
      ∫ ω, ‖X d ω - X e ω‖ ^ 2 ∂P ≤
        A * (|d.1 - e.1| ^ (1 / 2 : ℝ) + |d.2 - e.2|) := by
    intro d hd e he
    have hkvar := scaledRnoise_increment_integral_norm_sq hW
      ⇑(k (versionClamp d)) ⇑(k (versionClamp e)) (Lp.memLp _) (Lp.memLp _)
    have hdist := hK.dist_le_mul (versionClamp d) (Set.mem_univ _)
      (versionClamp e) (Set.mem_univ _)
    have hdc : (versionClamp d : ℝ × ℝ) = d := versionClamp_eq_of_mem d hd
    have hec : (versionClamp e : ℝ × ℝ) = e := versionClamp_eq_of_mem e he
    have hdist' : dist (k (versionClamp d)) (k (versionClamp e)) ≤
        (K : ℝ) * dist d e := by
      simpa only [Subtype.dist_eq, hdc, hec] using hdist
    have hde : 0 ≤ dist d e := dist_nonneg
    have hK0 : 0 ≤ (K : ℝ) := K.2
    have hsq : dist (k (versionClamp d)) (k (versionClamp e)) ^ 2 ≤
        (K : ℝ) ^ 2 * dist d e ^ 2 := by
      have hsq' := (sq_le_sq₀ (dist_nonneg) (mul_nonneg hK0 hde)).mpr hdist'
      nlinarith [hsq']
    have hdBox := versionGrid_subset_box hd
    have heBox := versionGrid_subset_box he
    simp only [VersionBox, Set.mem_prod, Set.mem_Icc] at hdBox heBox
    let a : ℝ := |d.1 - e.1|
    let b : ℝ := |d.2 - e.2|
    have ha0 : 0 ≤ a := abs_nonneg _
    have hb0 : 0 ≤ b := abs_nonneg _
    have ha1 : a ≤ 1 := by
      dsimp [a]
      rw [abs_le]
      constructor <;> linarith
    have hb1 : b ≤ 1 := by
      dsimp [b]
      rw [abs_le]
      constructor <;> linarith
    have hgeom : max a b ^ 2 ≤ a ^ (1 / 2 : ℝ) + b := by
      rw [← Real.sqrt_eq_rpow]
      by_cases hab : a ≤ b
      · rw [max_eq_right hab]
        have hbSq : b ^ 2 ≤ b := by
          nlinarith [mul_nonneg hb0 (sub_nonneg.mpr hb1)]
        nlinarith [Real.sqrt_nonneg a]
      · have hba : b ≤ a := le_of_not_ge hab
        rw [max_eq_left hba]
        have haSq : a ^ 2 ≤ a := by
          nlinarith [mul_nonneg ha0 (sub_nonneg.mpr ha1)]
        have haroot : a ≤ Real.sqrt a := (Real.le_sqrt ha0 ha0).2 haSq
        nlinarith
    calc
      _ = 4 * dist (k (versionClamp d)) (k (versionClamp e)) ^ 2 := by
        simpa [X] using hkvar
      _ ≤ 4 * (K : ℝ) ^ 2 * dist d e ^ 2 := by nlinarith [hsq]
      _ ≤ 4 * (K : ℝ) ^ 2 * (a ^ (1 / 2 : ℝ) + b) := by
        have hdistEq : dist d e = max a b := by
          simp [a, b, Prod.dist_eq, Real.dist_eq]
        rw [hdistEq]
        gcongr
      _ ≤ A * (a ^ (1 / 2 : ℝ) + b) := by
        have hA' : 4 * (K : ℝ) ^ 2 ≤ A := by dsimp [A]; nlinarith
        gcongr
  have hchain := @gaussian_chaining Ω _ P hW.isProbabilityMeasure
    0 0 A (by norm_num) hA X hX h0 hinc
  exact hchain.2.2

private theorem versionKernel_eLpNorm_diff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (k : VersionBox → Lp ℝ 2 stMeasure)
    (q r : VersionBox) :
    eLpNorm (fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k q) ω -
      (Real.sqrt 2 : ℂ) * rnoise W ⇑(k r) ω) 2 P =
        ENNReal.ofReal (2 * dist (k q) (k r)) := by
  change eLpNorm ((fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k q) ω) -
    (fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k r) ω)) 2 P = _
  have hq := scaledRnoise_memLp hW ⇑(k q) (Lp.memLp _)
  have hr := scaledRnoise_memLp hW ⇑(k r) (Lp.memLp _)
  have hqr := hq.sub hr
  rw [hqr.eLpNorm_eq_integral_rpow_norm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ∞)]
  simp only [Pi.sub_apply, ENNReal.toReal_ofNat]
  have henergy := scaledRnoise_increment_integral_norm_sq hW
    ⇑(k q) ⇑(k r) (Lp.memLp _) (Lp.memLp _)
  have henergyR : ∫ ω : Ω,
      ‖(Real.sqrt 2 : ℂ) * rnoise W ⇑(k q) ω -
        (Real.sqrt 2 : ℂ) * rnoise W ⇑(k r) ω‖ ^ (2 : ℝ) ∂P =
      4 * dist (k q) (k r) ^ 2 := by
    convert henergy using 1 <;> simp
  rw [henergyR]
  have hd : 0 ≤ dist (k q) (k r) := dist_nonneg
  have hpow : (4 * dist (k q) (k r) ^ 2) ^ (2 : ℝ)⁻¹ =
      Real.sqrt (4 * dist (k q) (k r) ^ 2) := by
    rw [show (2 : ℝ)⁻¹ = 1 / (2 : ℝ) by norm_num, ← Real.sqrt_eq_rpow]
  rw [hpow, show 4 * dist (k q) (k r) ^ 2 =
    (2 * dist (k q) (k r)) ^ 2 by ring, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hd)]

private noncomputable def versionGoodSet {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℂ) : Set Ω :=
  {ω | ∀ m : ℕ, ∃ n : ℕ, ∀ d e : VersionGrid,
    dist d.1 e.1 < 1 / (n + 1 : ℝ) →
      dist (X d.1 ω) (X e.1 ω) < 1 / (m + 1 : ℝ)}

private theorem versionGoodSet_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℂ) (hX : ∀ d : VersionGrid, Measurable (X d.1)) :
    MeasurableSet (versionGoodSet X) := by
  classical
  let _ : Countable VersionGrid := versionGrid_countable.to_subtype
  have hEq : versionGoodSet X =
      ⋂ m : ℕ, ⋃ n : ℕ, ⋂ d : VersionGrid, ⋂ e : VersionGrid,
        {ω | dist d.1 e.1 < 1 / (n + 1 : ℝ) →
          dist (X d.1 ω) (X e.1 ω) < 1 / (m + 1 : ℝ)} := by
    ext ω
    simp only [versionGoodSet, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion,
      Set.mem_ofPred_eq]
  rw [hEq]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    MeasurableSet.iInter fun d => MeasurableSet.iInter fun e => by
      by_cases hde : dist d.1 e.1 < 1 / (n + 1 : ℝ)
      · simpa only [hde, true_implies] using
          measurableSet_lt ((hX d).dist (hX e)) measurable_const
      · simp only [hde, false_implies]
        exact MeasurableSet.univ

private theorem versionGoodSet_iff_uniformContinuous {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℂ) (ω : Ω) :
    ω ∈ versionGoodSet X ↔ UniformContinuousOn (fun d : ℝ × ℝ => X d ω) VersionGrid := by
  constructor
  · intro h
    apply Metric.uniformContinuousOn_iff.mpr
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hmeps : 1 / (m + 1 : ℝ) < ε := by
      have hm' : 1 / ε < (m : ℝ) + 1 := by
        exact lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
      have h := one_div_lt_one_div_of_lt (by positivity : 0 < 1 / ε) hm'
      simpa using h
    obtain ⟨n, hn⟩ := h m
    refine ⟨1 / (n + 1 : ℝ), by positivity, ?_⟩
    intro d hd e he hde
    exact (hn ⟨d, hd⟩ ⟨e, he⟩ hde).trans hmeps
  · intro h m
    have hε : 0 < (1 / (m + 1 : ℝ)) := by positivity
    obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp h _ hε
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    have hδn : 1 / (n + 1 : ℝ) ≤ δ := by
      have hn' : 1 / δ < (n : ℝ) + 1 :=
        lt_trans hn (by exact_mod_cast Nat.lt_succ_self n)
      have h := one_div_lt_one_div_of_lt (by positivity : 0 < 1 / δ) hn'
      simpa using h.le
    refine ⟨n, ?_⟩
    intro d e hde
    exact hmod d d.2 e e.2 (hde.trans_le hδn)

private theorem versionGoodSet_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (X : ℝ × ℝ → Ω → ℂ)
    (hUC : ∀ᵐ ω ∂P, UniformContinuousOn (fun d => X d ω) VersionGrid) :
    ∀ᵐ ω ∂P, ω ∈ versionGoodSet X := by
  filter_upwards [hUC] with ω hω
  exact (versionGoodSet_iff_uniformContinuous X ω).2 hω

private theorem versionRound_tendsto (q : VersionBox) :
    Tendsto (versionRound · q) atTop (𝓝 q) := by
  rw [tendsto_subtype_rng]
  rw [tendsto_iff_dist_tendsto_zero]
  have hpow4 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hpow2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hmax : Tendsto (fun n : ℕ => max ((1 / 4 : ℝ) ^ n) ((1 / 2 : ℝ) ^ n))
      atTop (𝓝 0) := by simpa using hpow4.max hpow2
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hmax
  have he := versionRound_error n q
  have he₁ : |(versionRound n q).1.1 - q.1.1| ≤ (1 / 4 : ℝ) ^ n := by
    simpa [abs_sub_comm, one_div] using he.1
  have he₂ : |(versionRound n q).1.2 - q.1.2| ≤ (1 / 2 : ℝ) ^ n := by
    simpa [abs_sub_comm, one_div] using he.2
  simpa only [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, one_div] using
    max_le_max he₁ he₂

private theorem versionKernel_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (k : VersionBox → Lp ℝ 2 stMeasure)
    (K : ℝ≥0) (hK : LipschitzOnWith K k Set.univ) (q : VersionBox) :
    TendstoInMeasure P
      (fun n ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k (versionRound n q)) ω)
      atTop (fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k q) ω) := by
  have hk : LipschitzWith K k := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact hK.dist_le_mul a (Set.mem_univ _) b (Set.mem_univ _)
  have hconv : Tendsto (fun n => k (versionRound n q)) atTop (𝓝 (k q)) :=
    hk.continuous.continuousAt.tendsto.comp (versionRound_tendsto q)
  have hdist : Tendsto (fun n => dist (k (versionRound n q)) (k q)) atTop (𝓝 0) :=
    (tendsto_iff_dist_tendsto_zero).mp hconv
  have hnorm : Tendsto
      (fun n => ENNReal.ofReal (2 * dist (k (versionRound n q)) (k q)))
      atTop (𝓝 0) := by
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hdist.const_mul 2)
    simpa only [Function.comp_def, mul_zero, ENNReal.ofReal_zero] using h
  have hnorm' : Tendsto
      (fun n => eLpNorm
        ((fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k (versionRound n q)) ω) -
          (fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k q) ω)) 2 P)
      atTop (𝓝 0) := by
    apply hnorm.congr
    intro n
    exact (versionKernel_eLpNorm_diff hW k (versionRound n q) q).symm
  exact tendstoInMeasure_of_tendsto_eLpNorm
    (by norm_num : (2 : ℝ≥0∞) ≠ 0) hnorm'

private theorem versionUniformContinuous_subtype {Ω : Type*}
    (X : ℝ × ℝ → Ω → ℂ) (ω : Ω)
    (hX : UniformContinuousOn (fun d => X d ω) VersionGrid) :
    UniformContinuous (fun d : versionGridInBox => X d.1.1 ω) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hX ε hε
  refine ⟨δ, hδ, ?_⟩
  intro d e hde
  apply hmod d.1.1 d.2 e.1.1 e.2
  simpa only [Subtype.dist_eq] using hde

private noncomputable def versionField {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℂ) (ω : Ω) (q : VersionBox) : ℂ :=
  by
    classical
    exact if ω ∈ versionGoodSet X then
      versionGrid_dense.extend (fun d : versionGridInBox => X d.1.1 ω) q else 0

private theorem versionField_tendsto_round {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℂ) (ω : Ω) (q : VersionBox)
    (hgood : ω ∈ versionGoodSet X) :
    Tendsto (fun n => X (versionRound n q).1 ω) atTop
      (𝓝 (versionField X ω q)) := by
  classical
  let E : VersionBox → ℂ :=
    versionGrid_dense.extend (fun d : versionGridInBox => X d.1.1 ω)
  have hcont : Continuous E := by
    dsimp [E]
    exact (versionGrid_dense.uniformContinuous_extend
      (versionUniformContinuous_subtype X ω
        ((versionGoodSet_iff_uniformContinuous X ω).mp hgood))).continuous
  have hround (n : ℕ) : E (versionRound n q) = X (versionRound n q).1 ω := by
    dsimp [E]
    let d : versionGridInBox := ⟨versionRound n q, versionRoundRaw_mem n q⟩
    have heq := versionGrid_dense.extend_of_ind
      (versionUniformContinuous_subtype X ω
        ((versionGoodSet_iff_uniformContinuous X ω).mp hgood)) d
    simpa [d] using heq
  have htend := hcont.continuousAt.tendsto.comp (versionRound_tendsto q)
  have hseq : (fun n => X (versionRound n q).1 ω) = fun n => E (versionRound n q) := by
    funext n
    exact (hround n).symm
  have hval : E q = versionField X ω q := by
    dsimp [versionField, E]
    simp [hgood]
  rw [hseq, ← hval]
  exact htend

private theorem versionField_continuous {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℂ) (ω : Ω) : Continuous (versionField X ω) := by
  classical
  change Continuous (fun q : VersionBox => if ω ∈ versionGoodSet X then
    versionGrid_dense.extend (fun d : versionGridInBox => X d.1.1 ω) q else 0)
  split_ifs with h
  · exact (versionGrid_dense.uniformContinuous_extend
      (versionUniformContinuous_subtype X ω
        ((versionGoodSet_iff_uniformContinuous X ω).mp h))).continuous
  · exact continuous_const

private theorem versionField_measurable {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ × ℝ → Ω → ℂ) (hX : ∀ d : VersionGrid, Measurable (X d.1))
    (q : VersionBox) : Measurable (fun ω => versionField X ω q) := by
  classical
  let f (n : ℕ) (ω : Ω) : ℂ := X (versionRound n q).1 ω
  let g (n : ℕ) (ω : Ω) : ℂ := if ω ∈ versionGoodSet X then f n ω else 0
  have hg (n : ℕ) : Measurable (g n) := by
    apply Measurable.ite (versionGoodSet_measurable X hX)
    · exact hX ⟨(versionRound n q).1, versionRoundRaw_mem n q⟩
    · exact measurable_const
  have hlim : Tendsto g atTop (𝓝 fun ω => versionField X ω q) := by
    apply tendsto_pi_nhds.mpr
    intro ω
    by_cases hgood : ω ∈ versionGoodSet X
    · simpa [g, f, hgood] using versionField_tendsto_round X ω q hgood
    · simp [g, versionField, hgood]
  exact measurable_of_tendsto_metrizable hg hlim

private theorem versionField_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (X Z : ℝ × ℝ → Ω → ℂ)
    (hX : ∀ d : VersionGrid, Measurable (X d.1))
    (hgood : ∀ᵐ ω ∂P, ω ∈ versionGoodSet X)
    (hgrid : ∀ d : VersionGrid, X d.1 =ᵐ[P] Z d.1)
    (hlim : ∀ q : VersionBox,
      TendstoInMeasure P (fun n => Z (versionRound n q).1) atTop (Z q.1))
    (q : VersionBox) : (fun ω => versionField X ω q) =ᵐ[P] Z q.1 := by
  have hpath : ∀ᵐ ω ∂P,
      Tendsto (fun n => X (versionRound n q).1 ω) atTop
        (𝓝 (versionField X ω q)) := by
    filter_upwards [hgood] with ω hω
    exact versionField_tendsto_round X ω q hω
  have hXmeasure : TendstoInMeasure P
      (fun n ω => X (versionRound n q).1 ω) atTop (fun ω => versionField X ω q) :=
    tendstoInMeasure_of_tendsto_ae
      (fun n => (hX ⟨_, versionRoundRaw_mem n q⟩).aestronglyMeasurable) hpath
  have hgrid' : ∀ n : ℕ,
      (fun ω => X (versionRound n q).1 ω) =ᵐ[P]
        (fun ω => Z (versionRound n q).1 ω) := by
    intro n
    exact hgrid ⟨_, versionRoundRaw_mem n q⟩
  have hZmeasure : TendstoInMeasure P
      (fun n ω => X (versionRound n q).1 ω) atTop (Z q.1) :=
    (hlim q).congr_left fun n => (hgrid' n).symm
  exact tendstoInMeasure_ae_unique hXmeasure hZmeasure

private theorem versionKernel_modification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (k : VersionBox → Lp ℝ 2 stMeasure)
    (K : ℝ≥0) (hK : LipschitzOnWith K k Set.univ) :
    ∃ X : Ω → VersionBox → ℂ,
      (∀ q, Measurable (fun ω => X ω q)) ∧
      (∀ ω, Continuous (X ω)) ∧
      ∀ q, (fun ω => X ω q) =ᵐ[P]
        (fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k q) ω) := by
  let raw (d : ℝ × ℝ) (ω : Ω) :=
    (Real.sqrt 2 : ℂ) * rnoise W ⇑(k (versionClamp d)) ω
  let X (ω : Ω) (q : VersionBox) := versionField raw ω q
  have hfinite : IsFiniteMeasure P := by
    refine ⟨?_⟩
    rw [hW.isProbabilityMeasure.measure_univ]
    simp
  have hG := scaledRnoise_isComplexGaussianFamily hW (fun q => k (versionClamp q))
  have hRawMeas : ∀ d : VersionGrid, Measurable (raw d.1) := by
    intro d
    exact hG.2.1 d
  have hUC := versionKernel_ae_uniformContinuous hW k K hK
  have hGood : ∀ᵐ ω ∂P, ω ∈ versionGoodSet raw := versionGoodSet_ae raw hUC
  have hlim (q : VersionBox) :
      TendstoInMeasure P (fun n => raw (versionRound n q).1) atTop (raw q.1) := by
    simpa only [raw, versionClamp_eq_of_box] using
      versionKernel_tendstoInMeasure hW k K hK q
  have hEq (q : VersionBox) : (fun ω => X ω q) =ᵐ[P] raw q.1 := by
    exact @versionField_ae_eq Ω _ P hfinite raw raw hRawMeas hGood
      (fun _ => Filter.EventuallyEq.rfl) hlim q
  refine ⟨X, ?_, ?_, ?_⟩
  · intro q
    exact versionField_measurable raw hRawMeas q
  · intro ω
    exact versionField_continuous raw ω
  · intro q
    simpa only [X, raw, versionClamp_eq_of_box] using hEq q

private def versionRectPoint (t₁ t₂ x₁ x₂ : ℝ) (q : VersionBox) : ℝ × ℝ :=
  (t₁ + (t₂ - t₁) * q.1.1, x₁ + (x₂ - x₁) * q.1.2)

private def versionRectCoord (t₁ t₂ x₁ x₂ : ℝ) (q : ℝ × ℝ) : VersionBox :=
  versionClamp ((q.1 - t₁) / (t₂ - t₁), (q.2 - x₁) / (x₂ - x₁))

private theorem versionRectPoint_mem (t₁ t₂ x₁ x₂ : ℝ) (ht : t₁ < t₂)
    (hx : x₁ < x₂) (q : VersionBox) :
    versionRectPoint t₁ t₂ x₁ x₂ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ := by
  have hq := q.2
  simp only [VersionBox, Set.mem_prod, Set.mem_Icc] at hq
  simp only [versionRectPoint, Set.mem_prod, Set.mem_Icc]
  constructor
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) hq.1.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr hq.1.2)]
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) hq.2.1]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hq.2.2)]

private theorem versionRectCoord_bounds (t₁ t₂ x₁ x₂ : ℝ) (ht : t₁ < t₂)
    (hx : x₁ < x₂) {q : ℝ × ℝ}
    (hq : q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :
    0 ≤ (q.1 - t₁) / (t₂ - t₁) ∧ (q.1 - t₁) / (t₂ - t₁) ≤ 1 ∧
      0 ≤ (q.2 - x₁) / (x₂ - x₁) ∧ (q.2 - x₁) / (x₂ - x₁) ≤ 1 := by
  simp only [Set.mem_prod, Set.mem_Icc] at hq
  have hdt : 0 < t₂ - t₁ := sub_pos.mpr ht
  have hdx : 0 < x₂ - x₁ := sub_pos.mpr hx
  refine ⟨div_nonneg (sub_nonneg.mpr hq.1.1) hdt.le, ?_,
    div_nonneg (sub_nonneg.mpr hq.2.1) hdx.le, ?_⟩
  · exact (div_le_iff₀ hdt).2 (by linarith)
  · exact (div_le_iff₀ hdx).2 (by linarith)

private theorem versionRectCoord_raw (t₁ t₂ x₁ x₂ : ℝ) (ht : t₁ < t₂)
    (hx : x₁ < x₂) {q : ℝ × ℝ}
    (hq : q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :
    (versionRectCoord t₁ t₂ x₁ x₂ q : ℝ × ℝ) =
      ((q.1 - t₁) / (t₂ - t₁), (q.2 - x₁) / (x₂ - x₁)) := by
  have hb := versionRectCoord_bounds t₁ t₂ x₁ x₂ ht hx hq
  apply Prod.ext
  · simp [versionRectCoord, versionClamp, versionUnitClamp, max_eq_right hb.1,
      min_eq_right hb.2.1]
  · simp [versionRectCoord, versionClamp, versionUnitClamp, max_eq_right hb.2.2.1,
      min_eq_right hb.2.2.2]

private theorem versionRectPoint_coord (t₁ t₂ x₁ x₂ : ℝ) (ht : t₁ < t₂)
    (hx : x₁ < x₂) {q : ℝ × ℝ}
    (hq : q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :
    versionRectPoint t₁ t₂ x₁ x₂ (versionRectCoord t₁ t₂ x₁ x₂ q) = q := by
  have hcoord := versionRectCoord_raw t₁ t₂ x₁ x₂ ht hx hq
  have hu := congrArg Prod.fst hcoord
  have hv := congrArg Prod.snd hcoord
  apply Prod.ext
  · dsimp [versionRectPoint]
    rw [hu]
    field_simp [ne_of_gt (sub_pos.mpr ht)]
    ring
  · dsimp [versionRectPoint]
    rw [hv]
    field_simp [ne_of_gt (sub_pos.mpr hx)]
    ring

private theorem continuous_versionClamp : Continuous versionClamp := by
  apply Continuous.subtype_mk
  · fun_prop [versionClamp, versionUnitClamp]

private theorem continuous_versionRectCoord (t₁ t₂ x₁ x₂ : ℝ) :
    Continuous (versionRectCoord t₁ t₂ x₁ x₂) := by
  apply continuous_versionClamp.comp
  fun_prop [versionRectCoord]

private theorem versionRectPoint_lipschitz (t₁ t₂ x₁ x₂ : ℝ)
    (ht : t₁ < t₂) (hx : x₁ < x₂) (q r : VersionBox) :
    dist (versionRectPoint t₁ t₂ x₁ x₂ q) (versionRectPoint t₁ t₂ x₁ x₂ r) ≤
      max (t₂ - t₁) (x₂ - x₁) * dist q r := by
  have hdt : 0 ≤ t₂ - t₁ := sub_nonneg.mpr ht.le
  have hdx : 0 ≤ x₂ - x₁ := sub_nonneg.mpr hx.le
  have hC : 0 ≤ max (t₂ - t₁) (x₂ - x₁) := le_max_of_le_left hdt
  have htcoord :
      |(versionRectPoint t₁ t₂ x₁ x₂ q).1 -
        (versionRectPoint t₁ t₂ x₁ x₂ r).1| =
      (t₂ - t₁) * |q.1.1 - r.1.1| := by
    rw [versionRectPoint, versionRectPoint]
    rw [show t₁ + (t₂ - t₁) * q.1.1 - (t₁ + (t₂ - t₁) * r.1.1) =
      (t₂ - t₁) * (q.1.1 - r.1.1) by ring, abs_mul, abs_of_nonneg hdt]
  have hxcoord :
      |(versionRectPoint t₁ t₂ x₁ x₂ q).2 -
        (versionRectPoint t₁ t₂ x₁ x₂ r).2| =
      (x₂ - x₁) * |q.1.2 - r.1.2| := by
    rw [versionRectPoint, versionRectPoint]
    rw [show x₁ + (x₂ - x₁) * q.1.2 - (x₁ + (x₂ - x₁) * r.1.2) =
      (x₂ - x₁) * (q.1.2 - r.1.2) by ring, abs_mul, abs_of_nonneg hdx]
  have hdistq : dist q r = max |q.1.1 - r.1.1| |q.1.2 - r.1.2| := by
    simp [Subtype.dist_eq, Prod.dist_eq, Real.dist_eq]
  have hdistp :
      dist (versionRectPoint t₁ t₂ x₁ x₂ q) (versionRectPoint t₁ t₂ x₁ x₂ r) =
        max |(versionRectPoint t₁ t₂ x₁ x₂ q).1 -
          (versionRectPoint t₁ t₂ x₁ x₂ r).1|
          |(versionRectPoint t₁ t₂ x₁ x₂ q).2 -
            (versionRectPoint t₁ t₂ x₁ x₂ r).2| := by
    simp [Prod.dist_eq, Real.dist_eq]
  rw [hdistp, htcoord, hxcoord, hdistq]
  apply max_le
  · exact (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _)
        hC)
  · exact (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _)
        hC)

private theorem versionKernel_rect_modification {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (t₁ t₂ x₁ x₂ : ℝ) (ht : t₁ < t₂)
    (hx : x₁ < x₂) (k : ℝ × ℝ → Lp ℝ 2 stMeasure) (K : ℝ≥0)
    (hK : LipschitzOnWith K k (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂)) :
    ∃ Y : Ω → ℝ × ℝ → ℂ,
      (∀ q, Measurable (fun ω => Y ω q)) ∧
      (∀ ω, Continuous (Y ω)) ∧
      ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
        (fun ω => Y ω q) =ᵐ[P]
          (fun ω => (Real.sqrt 2 : ℂ) * rnoise W ⇑(k q) ω) := by
  have hC : 0 ≤ max (t₂ - t₁) (x₂ - x₁) :=
    le_max_of_le_left (sub_nonneg.mpr ht.le)
  let C : ℝ≥0 := ⟨max (t₂ - t₁) (x₂ - x₁), hC⟩
  let K' : ℝ≥0 := K * C
  let kbox (q : VersionBox) := k (versionRectPoint t₁ t₂ x₁ x₂ q)
  have hKbox : LipschitzOnWith K' kbox Set.univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro q hq r hr
    have hval := hK.dist_le_mul (versionRectPoint t₁ t₂ x₁ x₂ q)
      (versionRectPoint_mem t₁ t₂ x₁ x₂ ht hx q)
      (versionRectPoint t₁ t₂ x₁ x₂ r)
      (versionRectPoint_mem t₁ t₂ x₁ x₂ ht hx r)
    have hdist := versionRectPoint_lipschitz t₁ t₂ x₁ x₂ ht hx q r
    calc
      dist (kbox q) (kbox r) ≤ (K : ℝ) *
          dist (versionRectPoint t₁ t₂ x₁ x₂ q) (versionRectPoint t₁ t₂ x₁ x₂ r) :=
        hval
      _ ≤ (K : ℝ) * (max (t₂ - t₁) (x₂ - x₁) * dist q r) :=
        mul_le_mul_of_nonneg_left hdist K.2
      _ = (K' : ℝ) * dist q r := by
        change (K : ℝ) * (max (t₂ - t₁) (x₂ - x₁) * dist q r) =
          ((K : ℝ) * max (t₂ - t₁) (x₂ - x₁)) * dist q r
        ring
  obtain ⟨X, hXm, hXc, hXeq⟩ := versionKernel_modification hW kbox K' hKbox
  let Y (ω : Ω) (q : ℝ × ℝ) := X ω (versionRectCoord t₁ t₂ x₁ x₂ q)
  refine ⟨Y, ?_, ?_, ?_⟩
  · intro q
    exact hXm (versionRectCoord t₁ t₂ x₁ x₂ q)
  · intro ω
    exact (hXc ω).comp (continuous_versionRectCoord t₁ t₂ x₁ x₂)
  · intro q hq
    have hEq := hXeq (versionRectCoord t₁ t₂ x₁ x₂ q)
    simpa only [Y, kbox, versionRectPoint_coord t₁ t₂ x₁ x₂ ht hx hq] using hEq

private theorem version_intervalIntegral_eq_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b) (f f' : ℝ → E)
    (hf : ContinuousOn f (Set.Icc a b))
    (hderiv : ∀ x ∈ Set.Icc a b,
      HasDerivWithinAt f (f' x) (Set.Icc a b) x)
    (hf' : ContinuousOn f' (Set.Icc a b)) :
    ∫ x in a..b, f' x = f b - f a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hf
  · intro x hx
    exact (hderiv x ⟨hx.1.le, hx.2.le⟩).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  · exact hf'.intervalIntegrable_of_Icc hab

private theorem versionKernel_time_integral {t₁ t₂ x₁ x₂ : ℝ}
    (κ κt : ℝ × ℝ → Lp ℝ 2 stMeasure) (K : ℝ≥0)
    (hκt : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun t => κ (t, q.2)) (κt q) (Set.Icc t₁ t₂) q.1)
    (hLip : LipschitzOnWith K κ (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂))
    (hLipt : LipschitzOnWith K κt (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂))
    {t : ℝ} (htmem : t ∈ Set.Icc t₁ t₂) {x : ℝ}
    (hxmem : x ∈ Set.Icc x₁ x₂) :
    ∫ s in t₁..t, κt (s, x) = κ (t, x) - κ (t₁, x) := by
  have hmap : Continuous fun s : ℝ => (s, x) := by fun_prop
  have hmaps : Set.MapsTo (fun s : ℝ => (s, x)) (Set.Icc t₁ t)
      (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) := by
    intro s hs
    exact ⟨⟨hs.1, hs.2.trans htmem.2⟩, hxmem⟩
  have hcont : ContinuousOn (fun s : ℝ => κ (s, x)) (Set.Icc t₁ t) := by
    exact hLip.continuousOn.comp hmap.continuousOn hmaps
  have hcont' : ContinuousOn (fun s : ℝ => κt (s, x)) (Set.Icc t₁ t) := by
    exact hLipt.continuousOn.comp hmap.continuousOn hmaps
  have hderiv : ∀ s ∈ Set.Icc t₁ t,
      HasDerivWithinAt (fun r => κ (r, x)) (κt (s, x)) (Set.Icc t₁ t) s := by
    intro s hs
    have hglobal : (s, x) ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ :=
      ⟨⟨hs.1, hs.2.trans htmem.2⟩, hxmem⟩
    exact (hκt (s, x) hglobal).mono (Set.Icc_subset_Icc le_rfl htmem.2)
  exact version_intervalIntegral_eq_sub htmem.1 (fun s => κ (s, x))
    (fun s => κt (s, x)) hcont hderiv hcont'

private theorem versionKernel_space_integral {t₁ t₂ x₁ x₂ : ℝ}
    (κ κx : ℝ × ℝ → Lp ℝ 2 stMeasure) (K : ℝ≥0)
    (hκx : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun x => κ (q.1, x)) (κx q) (Set.Icc x₁ x₂) q.2)
    (hLip : LipschitzOnWith K κ (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂))
    (hLipx : LipschitzOnWith K κx (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂))
    {t : ℝ} (htmem : t ∈ Set.Icc t₁ t₂) {x : ℝ}
    (hxmem : x ∈ Set.Icc x₁ x₂) :
    ∫ y in x₁..x, κx (t, y) = κ (t, x) - κ (t, x₁) := by
  have hmap : Continuous fun y : ℝ => (t, y) := by fun_prop
  have hmaps : Set.MapsTo (fun y : ℝ => (t, y)) (Set.Icc x₁ x)
      (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) := by
    intro y hy
    exact ⟨htmem, ⟨hy.1, hy.2.trans hxmem.2⟩⟩
  have hcont : ContinuousOn (fun y : ℝ => κ (t, y)) (Set.Icc x₁ x) := by
    exact hLip.continuousOn.comp hmap.continuousOn hmaps
  have hcont' : ContinuousOn (fun y : ℝ => κx (t, y)) (Set.Icc x₁ x) := by
    exact hLipx.continuousOn.comp hmap.continuousOn hmaps
  have hderiv : ∀ y ∈ Set.Icc x₁ x,
      HasDerivWithinAt (fun z => κ (t, z)) (κx (t, y)) (Set.Icc x₁ x) y := by
    intro y hy
    have hglobal : (t, y) ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂ :=
      ⟨htmem, ⟨hy.1, hy.2.trans hxmem.2⟩⟩
    exact (hκx (t, y) hglobal).mono (Set.Icc_subset_Icc le_rfl hxmem.2)
  exact version_intervalIntegral_eq_sub hxmem.1 (fun y => κ (t, y))
    (fun y => κx (t, y)) hcont hderiv hcont'

private theorem version_l2_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ) (hf : MemLp f 2 μ) :
    ∫ x, f x ^ 2 ∂μ = ‖hf.toLp f‖ ^ 2 := by
  calc
    ∫ x, f x ^ 2 ∂μ = ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      simp only [hx, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    _ = inner ℝ (hf.toLp f) (hf.toLp f) := (L2.inner_def _ _).symm
    _ = ‖hf.toLp f‖ ^ 2 := by simp only [real_inner_self_eq_norm_sq]

private theorem version_l2_setIntegral_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : Lp ℝ 2 μ) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    ∫ x in s, ‖f x‖ ∂μ ≤ ‖indicatorConstLp 2 hs hμs (1 : ℝ)‖ * ‖f‖ := by
  let g := (Lp.memLp f).norm.toLp (fun x => ‖f x‖)
  have hg : ‖g‖ = ‖f‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable f), Lp.norm_def]
  calc
    ∫ x in s, ‖f x‖ ∂μ = ∫ x in s, g x ∂μ := by
      apply integral_congr_ae
      exact ae_restrict_of_ae (Lp.memLp f).norm.coeFn_toLp.symm
    _ = inner ℝ (indicatorConstLp 2 hs hμs (1 : ℝ)) g :=
      (L2.inner_indicatorConstLp_one hs hμs g).symm
    _ ≤ ‖indicatorConstLp 2 hs hμs (1 : ℝ)‖ * ‖g‖ := real_inner_le_norm _ _
    _ = _ := by rw [hg]

private theorem version_l2_rep_integrable_prod {E α : Type*} [MeasurableSpace E]
    [MeasurableSpace α] {m : Measure E} {μ : Measure α} [SFinite m] [SFinite μ]
    (F : E → Lp ℝ 2 μ) (hF : Integrable F m) (f : E → α → ℝ)
    (hf : Measurable (Function.uncurry f)) (hrep : ∀ᵐ e ∂m, F e =ᵐ[μ] f e)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) :
    Integrable (Function.uncurry f) (m.prod (μ.restrict s)) := by
  apply (integrable_prod_iff hf.aestronglyMeasurable).2
  constructor
  · filter_upwards [hrep] with e he
    exact (integrableOn_Lp_of_measure_ne_top (F e) (by norm_num) hμs).congr
      (ae_restrict_of_ae he)
  · apply (hF.norm.const_mul ‖indicatorConstLp 2 hs hμs (1 : ℝ)‖).mono'
      hf.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
    filter_upwards [hrep] with e he
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    calc
      ∫ x in s, ‖f e x‖ ∂μ = ∫ x in s, ‖F e x‖ ∂μ :=
        integral_congr_ae (ae_restrict_of_ae (he.symm.fun_comp norm))
      _ ≤ _ := version_l2_setIntegral_norm_le (F e) hs hμs

private theorem version_l2_integral_rep {E α : Type*} [MeasurableSpace E] [MeasurableSpace α]
    {m : Measure E} {μ : Measure α} [SFinite m] [SigmaFinite μ]
    (F : E → Lp ℝ 2 μ) (hF : Integrable F m) (f : E → α → ℝ)
    (hf : Measurable (Function.uncurry f)) (hrep : ∀ᵐ e ∂m, F e =ᵐ[μ] f e) :
    (fun x => ∫ e, f e x ∂m) =ᵐ[μ] ⇑(∫ e, F e ∂m) := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hμs
    exact (version_l2_rep_integrable_prod F hF f hf hrep hs hμs.ne).integral_prod_right
  · intro s _ hμs
    exact integrableOn_Lp_of_measure_ne_top (∫ e, F e ∂m) (by norm_num) hμs.ne
  · intro s hs hμs
    calc
      ∫ x in s, ∫ e, f e x ∂m ∂μ = ∫ e, ∫ x in s, f e x ∂μ ∂m :=
        (integral_integral_swap
          (version_l2_rep_integrable_prod F hF f hf hrep hs hμs.ne)).symm
      _ = ∫ e, inner ℝ (indicatorConstLp 2 hs hμs.ne (1 : ℝ)) (F e) ∂m := by
        apply integral_congr_ae
        filter_upwards [hrep] with e he
        rw [L2.inner_indicatorConstLp_one hs hμs.ne]
        exact integral_congr_ae (ae_restrict_of_ae he.symm)
      _ = inner ℝ (indicatorConstLp 2 hs hμs.ne (1 : ℝ)) (∫ e, F e ∂m) :=
        integral_inner hF _
      _ = ∫ x in s, (∫ e, F e ∂m) x ∂μ :=
        L2.inner_indicatorConstLp_one hs hμs.ne _

private def version_noiseL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (f : Lp ℝ 2 stMeasure) : Lp ℝ 2 P :=
  ((hW.isGaussianProcess.hasGaussianLaw_eval (j, ⟨⇑f, Lp.memLp f⟩)).memLp_two).toLp (W j f)

private theorem version_noiseL2_rep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (f : Lp ℝ 2 stMeasure) : version_noiseL2 hW j f =ᵐ[P] W j f :=
  MemLp.coeFn_toLp _

private theorem version_noiseL2_norm {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (f : Lp ℝ 2 stMeasure) : ‖version_noiseL2 hW j f‖ = ‖f‖ := by
  have hsq : ‖version_noiseL2 hW j f‖ ^ 2 = ‖f‖ ^ 2 := by
    calc
      ‖version_noiseL2 hW j f‖ ^ 2 = ∫ ω, W j f ω ^ 2 ∂P :=
        (version_l2_integral_sq _ _).symm
      _ = ∫ z, f z ^ 2 ∂stMeasure := by
        simpa only [pow_two, ite_true] using
          hW.integral_mul j j f f (Lp.memLp f) (Lp.memLp f)
      _ = ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq f, L2.inner_def]
        apply integral_congr_ae
        filter_upwards [] with z
        simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  nlinarith [norm_nonneg (version_noiseL2 hW j f), norm_nonneg f]

private def version_noiseL2L {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) : Lp ℝ 2 stMeasure →L[ℝ] Lp ℝ 2 P := by
  let A : Lp ℝ 2 stMeasure →ₗ[ℝ] Lp ℝ 2 P :=
    { toFun := version_noiseL2 hW j
      map_add' := by
        intro f g
        apply Lp.ext
        have hc := hW.congr_ae j ⇑(f + g) (fun z => f z + g z)
          (Lp.memLp (f + g)) ((Lp.memLp f).add (Lp.memLp g)) (Lp.coeFn_add f g)
        have hl := hW.linear_ae j 1 1 f g (Lp.memLp f) (Lp.memLp g)
        filter_upwards [version_noiseL2_rep hW j (f + g), version_noiseL2_rep hW j f,
          version_noiseL2_rep hW j g,
          Lp.coeFn_add (version_noiseL2 hW j f) (version_noiseL2 hW j g),
          hc, hl] with ω hfg hf hg ha hc hl
        change (version_noiseL2 hW j (f + g)) ω =
          (version_noiseL2 hW j f + version_noiseL2 hW j g) ω
        change (version_noiseL2 hW j f + version_noiseL2 hW j g) ω =
          version_noiseL2 hW j f ω + version_noiseL2 hW j g ω at ha
        rw [hfg, ha, hf, hg, hc]
        simpa only [one_mul] using hl
      map_smul' := by
        intro c f
        apply Lp.ext
        have hc := hW.congr_ae j ⇑(c • f) (fun z => c * f z)
          (Lp.memLp (c • f)) ((Lp.memLp f).const_mul c) (Lp.coeFn_smul c f)
        have hl := hW.linear_ae j c 0 f f (Lp.memLp f) (Lp.memLp f)
        filter_upwards [version_noiseL2_rep hW j (c • f), version_noiseL2_rep hW j f,
          Lp.coeFn_smul c (version_noiseL2 hW j f), hc, hl] with ω hcf hf hs hc hl
        change version_noiseL2 hW j (c • f) ω = (c • version_noiseL2 hW j f) ω
        change (c • version_noiseL2 hW j f) ω = c * version_noiseL2 hW j f ω at hs
        rw [hcf, hs, hf, hc]
        simpa only [zero_mul, add_zero, RingHom.id_apply, smul_eq_mul] using hl }
  exact A.mkContinuous 1 (fun f => by
    change ‖version_noiseL2 hW j f‖ ≤ 1 * ‖f‖
    rw [version_noiseL2_norm hW j f, one_mul])

private def version_scaledL2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) : Lp ℝ 2 stMeasure →L[ℝ] Lp ℝ 2 P :=
  Real.sqrt 2 • version_noiseL2L hW j

private theorem version_scaledL2_rep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (j : Bool) (f : Lp ℝ 2 stMeasure) :
    (version_scaledL2 hW j f : Ω → ℝ) =ᵐ[P] fun ω => Real.sqrt 2 * W j f ω := by
  filter_upwards [Lp.coeFn_smul (Real.sqrt 2) (version_noiseL2L hW j f),
    version_noiseL2_rep hW j f] with ω hs hn
  change (Real.sqrt 2 • version_noiseL2L hW j f) ω = _
  rw [hs]
  exact congrArg (Real.sqrt 2 * ·) hn

private theorem version_real_integral_identity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SigmaFinite P] (A : Lp ℝ 2 stMeasure →L[ℝ] Lp ℝ 2 P)
    (a b : ℝ) (hab : a ≤ b) (k k' : ℝ → Lp ℝ 2 stMeasure)
    (hk' : ContinuousOn k' (Set.Icc a b))
    (hdet : ∫ u in a..b, k' u = k b - k a)
    (F F' : ℝ → Ω → ℝ) (hf' : Measurable (Function.uncurry F'))
    (hr : ∀ u ∈ Set.Icc a b, (A (k u) : Ω → ℝ) =ᵐ[P] F u)
    (hr' : ∀ u ∈ Set.Icc a b, (A (k' u) : Ω → ℝ) =ᵐ[P] F' u) :
    (fun ω => ∫ u in a..b, F' u ω) =ᵐ[P] fun ω => F b ω - F a ω := by
  have hi : Integrable k' (volume.restrict (Set.Icc a b)) := hk'.integrableOn_Icc
  have he := version_l2_integral_rep (fun u => A (k' u)) (A.integrable_comp hi) F' hf'
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu; exact hr' u hu)
  have hd : (∫ u in Set.Icc a b, A (k' u)) = A (k b) - A (k a) := by
    rw [A.integral_comp_comm hi, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, hdet, map_sub]
  filter_upwards [he, hr b ⟨hab, le_rfl⟩, hr a ⟨le_rfl, hab⟩,
    Lp.coeFn_sub (A (k b)) (A (k a))] with ω he hb ha hs
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
    he, hd, hs, Pi.sub_apply, hb, ha]

private theorem version_complex_integral_identity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (a b : ℝ) (hab : a ≤ b) (k k' : ℝ → Lp ℝ 2 stMeasure)
    (hk' : ContinuousOn k' (Set.Icc a b))
    (hdet : ∫ u in a..b, k' u = k b - k a)
    (Y Y' : Ω → ℝ → ℂ) (hc : ∀ ω, Continuous (Y' ω))
    (hm : ∀ u, Measurable (fun ω => Y' ω u))
    (hr : ∀ u ∈ Set.Icc a b, (fun ω => Y ω u) =ᵐ[P]
      fun ω => (Real.sqrt 2 : ℂ) * rnoise W (k u) ω)
    (hr' : ∀ u ∈ Set.Icc a b, (fun ω => Y' ω u) =ᵐ[P]
      fun ω => (Real.sqrt 2 : ℂ) * rnoise W (k' u) ω) :
    (fun ω => ∫ u in a..b, Y' ω u) =ᵐ[P] fun ω => Y ω b - Y ω a := by
  let _ := hW.isProbabilityMeasure
  have hj := measurable_uncurry_of_continuous_of_measurable hc hm
  have hcomp (j : Bool) :
      (fun ω => ∫ u in a..b, (if j then (Y' ω u).im else (Y' ω u).re)) =ᵐ[P]
      fun ω => (if j then (Y ω b).im else (Y ω b).re) -
        (if j then (Y ω a).im else (Y ω a).re) := by
    apply version_real_integral_identity (version_scaledL2 hW j) a b hab k k' hk' hdet
    · cases j
      · exact Complex.measurable_re.comp hj
      · exact Complex.measurable_im.comp hj
    · intro u hu
      filter_upwards [version_scaledL2_rep hW j (k u), hr u hu] with ω hA hY
      rw [hA, hY]
      cases j <;> simp only [Bool.false_eq_true, reduceIte, rnoise, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    · intro u hu
      filter_upwards [version_scaledL2_rep hW j (k' u), hr' u hu] with ω hA hY
      rw [hA, hY]
      cases j <;> simp only [Bool.false_eq_true, reduceIte, rnoise, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  filter_upwards [hcomp false, hcomp true] with ω hre him
  have hi := (hc ω).integrableOn_Icc (μ := volume) (a := a) (b := b)
  simp only [Bool.false_eq_true, reduceIte, intervalIntegral.integral_of_le hab,
    ← integral_Icc_eq_integral_Ioc] at hre him ⊢
  apply Complex.ext
  · have hh := integral_re hi
    simp only [RCLike.re_eq_complex_re] at hh
    rw [← hh]
    exact hre
  · have hh := integral_im hi
    simp only [RCLike.im_eq_complex_im] at hh
    rw [← hh]
    exact him

private theorem version_ae_eq_box {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (a b c d : ℝ) (F G : Ω → ℝ × ℝ → ℂ)
    (hF : ∀ ω, Continuous (F ω)) (hG : ∀ ω, Continuous (G ω))
    (he : ∀ q ∈ Set.Icc a b ×ˢ Set.Icc c d,
      (fun ω => F ω q) =ᵐ[P] fun ω => G ω q) :
    ∀ᵐ ω ∂P, Set.EqOn (F ω) (G ω) (Set.Icc a b ×ˢ Set.Icc c d) := by
  have hc : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D, hDQ, hD, hQD⟩ := hc.exists_countable_dense_subset
  have h := (ae_ball_iff hD).mpr (fun q hq => he q (hDQ hq))
  filter_upwards [h] with ω hω
  exact Set.EqOn.of_subset_closure hω (hF ω).continuousOn (hG ω).continuousOn hDQ hQD

private theorem version_derivative_of_integral (a b : ℝ) (F G : ℝ → ℂ)
    (hG : Continuous G) (he : ∀ u ∈ Set.Icc a b, ∫ v in a..u, G v = F u - F a)
    (u : ℝ) (hu : u ∈ Set.Icc a b) : HasDerivWithinAt F (G u) (Set.Icc a b) u := by
  have hd := (intervalIntegral.integral_hasDerivAt_right
    (hG.intervalIntegrable a u) hG.stronglyMeasurable.stronglyMeasurableAtFilter
      hG.continuousAt).add_const (F a)
  apply hd.hasDerivWithinAt.congr_of_mem _ hu
  intro v hv
  rw [he v hv]
  abel

private theorem version_noise_time_derivative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (t₁ t₂ x₁ x₂ : ℝ) (κ κt : ℝ × ℝ → Lp ℝ 2 stMeasure) (K : ℝ≥0)
    (hκt : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun t => κ (t, q.2)) (κt q) (Set.Icc t₁ t₂) q.1)
    (hκ : LipschitzOnWith K κ (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂))
    (hκ' : LipschitzOnWith K κt (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂))
    (Y Yt : Ω → ℝ × ℝ → ℂ) (hY : ∀ ω, Continuous (Y ω))
    (hYt : ∀ ω, Continuous (Yt ω)) (hm : ∀ q, Measurable (fun ω => Yt ω q))
    (hr : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      (fun ω => Y ω q) =ᵐ[P] fun ω => (Real.sqrt 2 : ℂ) * rnoise W (κ q) ω)
    (hr' : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      (fun ω => Yt ω q) =ᵐ[P] fun ω => (Real.sqrt 2 : ℂ) * rnoise W (κt q) ω) :
    ∀ᵐ ω ∂P, ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun t => Y ω (t, q.2)) (Yt ω q) (Set.Icc t₁ t₂) q.1 := by
  have hpoint (q : ℝ × ℝ) (hq : q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :
      (fun ω => ∫ s in t₁..q.1, Yt ω (s, q.2)) =ᵐ[P]
        fun ω => Y ω q - Y ω (t₁, q.2) := by
    apply version_complex_integral_identity hW t₁ q.1 hq.1.1
      (fun s => κ (s, q.2)) (fun s => κt (s, q.2))
      (Y := fun ω s => Y ω (s, q.2)) (Y' := fun ω s => Yt ω (s, q.2))
    · apply hκ'.continuousOn.comp (by fun_prop)
      intro s hs
      exact ⟨⟨hs.1, hs.2.trans hq.1.2⟩, hq.2⟩
    · exact versionKernel_time_integral κ κt K hκt hκ hκ' hq.1 hq.2
    · intro ω
      exact (hYt ω).comp (by fun_prop)
    · intro s
      exact hm (s, q.2)
    · intro s hs
      exact hr (s, q.2) ⟨⟨hs.1, hs.2.trans hq.1.2⟩, hq.2⟩
    · intro s hs
      exact hr' (s, q.2) ⟨⟨hs.1, hs.2.trans hq.1.2⟩, hq.2⟩
  have hall := version_ae_eq_box P t₁ t₂ x₁ x₂ _ _
    (fun ω => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) continuous_fst)
    (fun ω => (hY ω).sub ((hY ω).comp (by fun_prop))) hpoint
  filter_upwards [hall] with ω hω
  intro q hq
  apply version_derivative_of_integral t₁ t₂ (fun s => Y ω (s, q.2))
    (fun s => Yt ω (s, q.2)) ((hYt ω).comp (by fun_prop)) _ q.1 hq.1
  intro s hs
  exact @hω (s, q.2) ⟨hs, hq.2⟩

private theorem version_noise_space_derivative {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (t₁ t₂ x₁ x₂ : ℝ) (κ κx : ℝ × ℝ → Lp ℝ 2 stMeasure) (K : ℝ≥0)
    (hκx : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun x => κ (q.1, x)) (κx q) (Set.Icc x₁ x₂) q.2)
    (hκ : LipschitzOnWith K κ (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂))
    (hκ' : LipschitzOnWith K κx (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂))
    (Y Yx : Ω → ℝ × ℝ → ℂ) (hY : ∀ ω, Continuous (Y ω))
    (hYx : ∀ ω, Continuous (Yx ω)) (hm : ∀ q, Measurable (fun ω => Yx ω q))
    (hr : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      (fun ω => Y ω q) =ᵐ[P] fun ω => (Real.sqrt 2 : ℂ) * rnoise W (κ q) ω)
    (hr' : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      (fun ω => Yx ω q) =ᵐ[P] fun ω => (Real.sqrt 2 : ℂ) * rnoise W (κx q) ω) :
    ∀ᵐ ω ∂P, ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun x => Y ω (q.1, x)) (Yx ω q) (Set.Icc x₁ x₂) q.2 := by
  have hpoint (q : ℝ × ℝ) (hq : q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) :
      (fun ω => ∫ s in x₁..q.2, Yx ω (q.1, s)) =ᵐ[P]
        fun ω => Y ω q - Y ω (q.1, x₁) := by
    apply version_complex_integral_identity hW x₁ q.2 hq.2.1
      (fun s => κ (q.1, s)) (fun s => κx (q.1, s))
      (Y := fun ω s => Y ω (q.1, s)) (Y' := fun ω s => Yx ω (q.1, s))
    · apply hκ'.continuousOn.comp (by fun_prop)
      intro s hs
      exact ⟨hq.1, ⟨hs.1, hs.2.trans hq.2.2⟩⟩
    · exact versionKernel_space_integral κ κx K hκx hκ hκ' hq.1 hq.2
    · intro ω
      exact (hYx ω).comp (by fun_prop)
    · intro s
      exact hm (q.1, s)
    · intro s hs
      exact hr (q.1, s) ⟨hq.1, ⟨hs.1, hs.2.trans hq.2.2⟩⟩
    · intro s hs
      exact hr' (q.1, s) ⟨hq.1, ⟨hs.1, hs.2.trans hq.2.2⟩⟩
  have hall := version_ae_eq_box P t₁ t₂ x₁ x₂ _ _
    (fun ω => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) continuous_snd)
    (fun ω => (hY ω).sub ((hY ω).comp (by fun_prop))) hpoint
  filter_upwards [hall] with ω hω
  intro q hq
  apply version_derivative_of_integral x₁ x₂ (fun s => Y ω (q.1, s))
    (fun s => Yx ω (q.1, s)) ((hYx ω).comp (by fun_prop)) _ q.2 hq.2
  intro s hs
  exact @hω (q.1, s) ⟨hq.1, hs⟩

end

/-- Lemma S3.10: Wiener integrals of an `H`-valued `C¹`-kernel with Lipschitz derivatives have a
version that is almost surely `C¹` with continuous mixed derivative, whose derivatives are the
Wiener integrals of the differentiated kernels. -/
theorem IsIsonormalPair.exists_differentiable_version {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (t₁ t₂ x₁ x₂ : ℝ) (ht : t₁ < t₂) (hx : x₁ < x₂)
    (κ κt κx κtx : ℝ × ℝ → Lp ℝ 2 stMeasure)
    (hκt : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun t ↦ κ (t, q.2)) (κt q) (Set.Icc t₁ t₂) q.1)
    (hκx : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun x ↦ κ (q.1, x)) (κx q) (Set.Icc x₁ x₂) q.2)
    (hκtx : ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
      HasDerivWithinAt (fun x ↦ κt (q.1, x)) (κtx q) (Set.Icc x₁ x₂) q.2)
    (hlip : ∃ K : ℝ≥0, LipschitzOnWith K κ (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) ∧
      LipschitzOnWith K κt (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) ∧
      LipschitzOnWith K κx (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) ∧
      LipschitzOnWith K κtx (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂)) :
    ∃ Y Yt Yx Ytx : Ω → ℝ × ℝ → ℂ,
      (∀ q, Measurable (fun ω ↦ Y ω q) ∧ Measurable (fun ω ↦ Yt ω q) ∧
        Measurable (fun ω ↦ Yx ω q) ∧ Measurable (fun ω ↦ Ytx ω q)) ∧
      (∀ ω, ContinuousOn (Y ω) (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) ∧
        ContinuousOn (Yt ω) (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) ∧
        ContinuousOn (Yx ω) (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂) ∧
        ContinuousOn (Ytx ω) (Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂)) ∧
      (∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
        (fun ω ↦ Y ω q) =ᵐ[P] (fun ω ↦ (Real.sqrt 2 : ℂ) * rnoise W ⇑(κ q) ω) ∧
        (fun ω ↦ Yt ω q) =ᵐ[P] (fun ω ↦ (Real.sqrt 2 : ℂ) * rnoise W ⇑(κt q) ω) ∧
        (fun ω ↦ Yx ω q) =ᵐ[P] (fun ω ↦ (Real.sqrt 2 : ℂ) * rnoise W ⇑(κx q) ω) ∧
        (fun ω ↦ Ytx ω q) =ᵐ[P] (fun ω ↦ (Real.sqrt 2 : ℂ) * rnoise W ⇑(κtx q) ω)) ∧
      ∀ᵐ ω ∂P, ∀ q ∈ Set.Icc t₁ t₂ ×ˢ Set.Icc x₁ x₂,
        HasDerivWithinAt (fun t ↦ Y ω (t, q.2)) (Yt ω q) (Set.Icc t₁ t₂) q.1 ∧
        HasDerivWithinAt (fun x ↦ Y ω (q.1, x)) (Yx ω q) (Set.Icc x₁ x₂) q.2 ∧
        HasDerivWithinAt (fun x ↦ Yt ω (q.1, x)) (Ytx ω q) (Set.Icc x₁ x₂) q.2 := by
  obtain ⟨K, h₀, ht', hx', htx'⟩ := hlip
  obtain ⟨Y, hYm, hYc, hYr⟩ :=
    versionKernel_rect_modification hW t₁ t₂ x₁ x₂ ht hx κ K h₀
  obtain ⟨Yt, hYtm, hYtc, hYtr⟩ :=
    versionKernel_rect_modification hW t₁ t₂ x₁ x₂ ht hx κt K ht'
  obtain ⟨Yx, hYxm, hYxc, hYxr⟩ :=
    versionKernel_rect_modification hW t₁ t₂ x₁ x₂ ht hx κx K hx'
  obtain ⟨Ytx, hYtxm, hYtxc, hYtxr⟩ :=
    versionKernel_rect_modification hW t₁ t₂ x₁ x₂ ht hx κtx K htx'
  refine ⟨Y, Yt, Yx, Ytx, ?_, ?_, ?_, ?_⟩
  · intro q
    exact ⟨hYm q, hYtm q, hYxm q, hYtxm q⟩
  · intro ω
    exact ⟨(hYc ω).continuousOn, (hYtc ω).continuousOn,
      (hYxc ω).continuousOn, (hYtxc ω).continuousOn⟩
  · intro q hq
    exact ⟨hYr q hq, hYtr q hq, hYxr q hq, hYtxr q hq⟩
  · have htime := version_noise_time_derivative hW t₁ t₂ x₁ x₂ κ κt K hκt h₀ ht'
      Y Yt hYc hYtc hYtm hYr hYtr
    have hspace := version_noise_space_derivative hW t₁ t₂ x₁ x₂ κ κx K hκx h₀ hx'
      Y Yx hYc hYxc hYxm hYr hYxr
    have hmixed := version_noise_space_derivative hW t₁ t₂ x₁ x₂ κt κtx K hκtx ht' htx'
      Yt Ytx hYtc hYtxc hYtxm hYtr hYtxr
    filter_upwards [htime, hspace, hmixed] with ω htω hxω htxω
    intro q hq
    exact ⟨htω q hq, hxω q hq, htxω q hq⟩

end InfiniteVolume.Stochastic
