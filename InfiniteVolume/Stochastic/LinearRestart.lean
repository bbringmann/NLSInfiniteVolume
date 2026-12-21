module

public import InfiniteVolume.Stochastic.LinearObject
public import InfiniteVolume.Stochastic.HeatSemigroup
import InfiniteVolume.Probability.PathLaws
import InfiniteVolume.Stochastic.NoiseWindow
import InfiniteVolume.Stochastic.WienerFubini

/-!
# The restart of the linear object

Lemma S3.7 of `docs/notes/stochastic-heat-langevin.md`: continuity of the restart map, the restart
identity `z(s + ·) = S_1(·) z(s) + z[θ_s W]` (Chapman–Kolmogorov and Wiener–Fubini), independence of
the past and the shifted future, and the shifted law.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- `z^{(s)}(t) = z(s + t) - S(t) z(s)` (Thm. S4.5(f), (4.2)), clamped in time; junk `0` when the
formula is not continuous (never for `z ∈ 𝒵_M`, `zRestart_spec`). -/
def zRestart (s : ℝ) (z : C(ℝ × ℝ, ℂ)) : C(ℝ × ℝ, ℂ) := by
  classical
  exact if h : Continuous (fun q : ℝ × ℝ ↦
      z (s + max q.1 0, q.2) - heatSG 1 (max q.1 0) (fun y ↦ z (s, y)) q.2) then ⟨_, h⟩ else 0

private theorem periodic_uniform {f : ℝ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : Continuous f) (hper : Function.Periodic f p) : UniformContinuous f := by
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous
    (s := Icc (-1 : ℝ) (p + 1)) hf.continuousOn
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
  refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
  intro x y hxy
  let n : ℤ := ⌊x / p⌋
  have hlo : (n : ℝ) * p ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le (x / p))
  have hhi : x < ((n : ℝ) + 1) * p :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))
  have hdist : |x - y| < 1 := (show |x - y| < min δ 1 from hxy).trans_le (min_le_right _ _)
  have hx : x - n * p ∈ Icc (-1 : ℝ) (p + 1) := by constructor <;> linarith
  have hy : y - n * p ∈ Icc (-1 : ℝ) (p + 1) := by
    rcases abs_lt.mp hdist with ⟨h1, h2⟩
    constructor <;> linarith
  have he := hU (x - n * p) hx (y - n * p) hy
    (by simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using
      hxy.trans_le (min_le_left δ 1))
  simpa only [hper.sub_int_mul_eq] using he

private theorem periodic_isBUC {f : ℝ → ℂ} {p : ℝ} (hp : 0 < p)
    (hf : Continuous f) (hper : Function.Periodic f p) : IsBUC f := by
  have hb : Bornology.IsBounded (Set.range f) := hper.isBounded_of_continuous hp.ne' hf
  obtain ⟨C, hC⟩ := @Bornology.IsBounded.exists_norm_le ℂ _ (Set.range f) hb
  exact ⟨⟨C, fun x => hC (f x) (mem_range_self x)⟩, periodic_uniform hp hf hper⟩

private theorem continuous_heat_clamp {f : ℝ → ℂ} (hf : IsBUC f) :
    Continuous (fun q : ℝ × ℝ => heatSG 1 (max q.1 0) f q.2) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  let T := max q.1 0 + 1
  have hT : max q.1 0 < T := by dsimp [T]; linarith
  have hc := (hf.isBUCOn_heatSG 1 T).2.continuousOn
  have ht : Continuous (fun r : ℝ × ℝ => max r.1 0) :=
    continuous_fst.max continuous_const
  have he : ∀ᶠ r : ℝ × ℝ in 𝓝 q, max r.1 0 < T :=
    ht.continuousAt.eventually (gt_mem_nhds hT)
  have hm : ∀ᶠ r : ℝ × ℝ in 𝓝 q,
      (max r.1 0, r.2) ∈ Icc 0 T ×ˢ (univ : Set ℝ) := by
    filter_upwards [he] with r hr
    exact ⟨⟨le_max_right _ _, hr.le⟩, mem_univ _⟩
  exact (hc _ ⟨⟨le_max_right _ _, hT.le⟩, mem_univ _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(ht.prodMk continuous_snd).tendsto q, hm⟩)

private def compactSlice (M s : ℝ) (z : C(ℝ × ℝ, ℂ)) : C(Icc (0 : ℝ) (2 * Real.pi * M), ℂ) :=
  z.comp ⟨fun y => (s, y.1), continuous_const.prodMk continuous_subtype_val⟩

private theorem continuous_compactSlice (M s : ℝ) : Continuous (compactSlice M s) :=
  ContinuousMap.continuous_precomp _

private theorem periodic_norm_bound {f : ℝ → ℂ} {p C : ℝ} (hp : 0 < p)
    (hf : Function.Periodic f p) (hC : ∀ y ∈ Icc 0 p, ‖f y‖ ≤ C) (x : ℝ) : ‖f x‖ ≤ C := by
  let n : ℤ := ⌊x / p⌋
  have hlo : (n : ℝ) * p ≤ x :=
    (le_div_iff₀ hp).mp (Int.floor_le (x / p))
  have hhi : x < ((n : ℝ) + 1) * p :=
    (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (x / p))
  rw [← hf.sub_int_mul_eq n (x := x)]
  exact hC _ ⟨by linarith, by linarith⟩

private theorem slice_isBUC (M s : ℝ) (hM : 0 < M) (z : linSpace M) :
    IsBUC (fun y => z.1 (s, y)) :=
  periodic_isBUC (by positivity) (z.1.continuous.comp
    (continuous_const.prodMk continuous_id)) (z.2.2.1 s)

private theorem heat_slice_dist (M s t x : ℝ) (hM : 0 < M) (ht : 0 ≤ t)
    (z z₀ : linSpace M) :
    dist (heatSG 1 t (fun y => z.1 (s, y)) x) (heatSG 1 t (fun y => z₀.1 (s, y)) x) ≤
      ‖compactSlice M s z.1 - compactSlice M s z₀.1‖ := by
  let f : ℝ → ℂ := fun y => z.1 (s, y)
  let g : ℝ → ℂ := fun y => z₀.1 (s, y)
  have hf := slice_isBUC M s hM z
  have hg := slice_isBUC M s hM z₀
  have hp : Function.Periodic (f - g) (2 * Real.pi * M) :=
    fun y => by simp only [Pi.sub_apply, f, g, z.2.2.1 s y, z₀.2.2.1 s y]
  have hC (y : ℝ) : ‖(f - g) y‖ ≤ ‖compactSlice M s z.1 - compactSlice M s z₀.1‖ := by
    apply periodic_norm_bound (by positivity) hp _ y
    intro u hu
    exact (compactSlice M s z.1 - compactSlice M s z₀.1).norm_coe_le_norm ⟨u, hu⟩
  rw [dist_eq_norm]
  change ‖heatSG 1 t f x - heatSG 1 t g x‖ ≤ _
  rw [← Pi.sub_apply, ← heatSG_sub 1 t f g hf.2.continuous hg.2.continuous hf.1 hg.1]
  exact (norm_heatSG_le 1 t ht (f - g) (hf.2.continuous.sub hg.2.continuous) _ hC x).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by linarith)))

private theorem continuous_heat_slice (M s : ℝ) (hM : 0 < M) :
    Continuous (fun p : linSpace M × (ℝ × ℝ) =>
      heatSG 1 (max p.2.1 0) (fun y => p.1.1 (s, y)) p.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let G : ℝ × ℝ → ℂ := fun q => heatSG 1 (max q.1 0) (fun y => p.1.1 (s, y)) q.2
  have hG : Continuous G := continuous_heat_clamp (slice_isBUC M s hM p.1)
  have hS : Continuous (fun r : linSpace M × (ℝ × ℝ) => compactSlice M s r.1.1) :=
    (continuous_compactSlice M s).comp (continuous_subtype_val.comp continuous_fst)
  have hR : Tendsto (fun r : linSpace M × (ℝ × ℝ) =>
      ‖compactSlice M s r.1.1 - compactSlice M s p.1.1‖ + dist (G r.2) (G p.2))
      (𝓝 p) (𝓝 0) := by
    have hRC : Continuous (fun r : linSpace M × (ℝ × ℝ) =>
        ‖compactSlice M s r.1.1 - compactSlice M s p.1.1‖ + dist (G r.2) (G p.2)) :=
      ((hS.sub continuous_const).norm).add
        ((hG.comp continuous_snd).dist continuous_const)
    simpa only [sub_self, norm_zero, dist_self, zero_add] using hRC.tendsto p
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ hR
  intro r
  exact (dist_triangle _ (G r.2) _).trans
    (add_le_add (heat_slice_dist M s (max r.2.1 0) r.2.2 hM
      (le_max_right _ _) r.1 p.1) le_rfl)

private theorem restart_formula_continuous (M s : ℝ) (hM : 0 < M) (z : linSpace M) :
    Continuous (fun q : ℝ × ℝ =>
      z.1 (s + max q.1 0, q.2) - heatSG 1 (max q.1 0) (fun y => z.1 (s, y)) q.2) := by
  exact (z.1.continuous.comp (by fun_prop)).sub
    ((continuous_heat_slice M s hM).comp (continuous_const.prodMk continuous_id))

private theorem restart_eval (M s : ℝ) (hM : 0 < M) (z : linSpace M) (q : ℝ × ℝ) :
    zRestart s z.1 q =
      z.1 (s + max q.1 0, q.2) - heatSG 1 (max q.1 0) (fun y => z.1 (s, y)) q.2 := by
  rw [zRestart, dite_eq_left (restart_formula_continuous M s hM z)]
  rfl

/-- Thm. S4.5(f): `z ↦ z^{(s)}` maps `𝒵_M` continuously into `𝒵_M`. -/
theorem zRestart_spec (M s : ℝ) (hM : 0 < M) (hs : 0 ≤ s) :
    Set.MapsTo (zRestart s) (linSpace M) (linSpace M) ∧ ContinuousOn (zRestart s) (linSpace M) ∧
      ∀ z ∈ linSpace M, ∀ t, 0 ≤ t → ∀ x,
        zRestart s z (t, x) = z (s + t, x) - heatSG 1 t (fun y ↦ z (s, y)) x := by
  have _ := hs
  have hf (z : linSpace M) (q : ℝ × ℝ) := restart_eval M s hM z q
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, ?_, ?_⟩
    · intro t x
      simp only [hf ⟨z, hz⟩, max_eq_left (le_max_right t 0)]
    · intro t x
      rw [hf ⟨z, hz⟩ (t, x + 2 * Real.pi * M), hf ⟨z, hz⟩ (t, x)]
      rw [hz.2.1]
      congr 1
      by_cases ht : 0 < max t 0
      · exact (heatSG_periodic 1 (max t 0) M hM ht _
          (z.continuous.comp (continuous_const.prodMk continuous_id)) (hz.2.1 s)).1 x
      · simp only [heatSG, ite_eq_right ht]
        exact hz.2.1 s x
    · intro x
      rw [hf ⟨z, hz⟩ (0, x)]
      simp [heatSG]
  · apply continuousOn_iff_continuous_domRestrict.mpr
    apply ContinuousMap.continuous_of_continuous_uncurry
    have he : Continuous (fun p : linSpace M × (ℝ × ℝ) =>
        p.1.1 (s + max p.2.1 0, p.2.2)) := by
      exact continuous_eval.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (by fun_prop))
    convert he.sub (continuous_heat_slice M s hM) using 1
    funext p
    exact hf p.1 p.2
  · intro z hz t ht x
    simpa only [max_eq_left ht] using hf ⟨z, hz⟩ (t, x)

private theorem window_measurable_of_ae_eq {Ω E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}
    (hW : IsIsonormalPair P W) (I : Set ℝ) {f g : Ω → E}
    (hf : Measurable[windowSigma P W I] f) (hg : Measurable g) (hfg : f =ᵐ[P] g) :
    Measurable[windowSigma P W I] g := by
  have hfa : Measurable f := hf.mono (hW.windowSigma_le I) le_rfl
  have hnull (A : Set Ω) (hA : MeasurableSet A) (hPA : P A = 0) :
      MeasurableSet[windowSigma P W I] A := by
    have hm : MeasurableSet[nullSigma P] A :=
      MeasurableSpace.measurableSet_generateFrom ⟨hA, hPA⟩
    exact (show nullSigma P ≤ windowSigma P W I from le_sup_left) A hm
  intro S hS
  have hfp := hf hS
  have hgpa := hg hS
  have hfpa := hfa hS
  have hpre : (f ⁻¹' S) =ᵐ[P] (g ⁻¹' S) := hfg.preimage S
  have hN1 : MeasurableSet[windowSigma P W I] ((g ⁻¹' S) \ (f ⁻¹' S)) :=
    hnull _ (hgpa.diff hfpa) (ae_le_set.mp hpre.ge)
  have hN2 : MeasurableSet[windowSigma P W I] ((f ⁻¹' S) \ (g ⁻¹' S)) :=
    hnull _ (hfpa.diff hgpa) (ae_le_set.mp hpre.le)
  have heq : (g ⁻¹' S) = ((f ⁻¹' S) \ ((f ⁻¹' S) \ (g ⁻¹' S))) ∪
      ((g ⁻¹' S) \ (f ⁻¹' S)) := by ext ω; simp; tauto
  rw [heq]
  exact (hfp.diff hN2).union hN1

private theorem measurable_window_noise {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (I : Set ℝ) (j : Bool) (h : ℝ × ℝ → ℝ)
    (hh : MemLp h 2 stMeasure) (hs : Function.support h ⊆ I ×ˢ univ) :
    Measurable[windowSigma P W I] (W j h) := by
  apply measurable_iff_comap_le.mpr
  change MeasurableSpace.comap (W j h) inferInstance ≤ nullSigma P ⊔
    ⨆ (j : Bool) (h : ℝ × ℝ → ℝ) (_ : MemLp h 2 stMeasure ∧ Function.support h ⊆ I ×ˢ univ),
      MeasurableSpace.comap (W j h) inferInstance
  exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le h (le_iSup_of_le ⟨hh, hs⟩ le_rfl)))

private theorem shifted_window_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (s : ℝ) (hs : 0 ≤ s) :
    windowSigma P (shiftNoise s W) (Ioi 0) ≤ windowSigma P W (Ioi s) := by
  apply sup_le le_sup_left
  apply iSup_le
  intro j
  apply iSup_le
  intro h
  apply iSup_le
  intro hh
  exact measurable_iff_comap_le.mp ((hW.isIsonormalPair_shiftNoise s hs).2 j h hh.1)

private theorem measurable_shifted_linearObject {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M s : ℝ) (hM : 0 < M) (hs : 0 ≤ s) :
    Measurable[windowSigma P W (Ioi s)] (linearObject M (shiftNoise s W)) :=
  ((hW.isIsonormalPair_shiftNoise s hs).1.measurable_linearObject M hM).1.mono
    (shifted_window_le hW s hs) le_rfl

private theorem complex_gaussian_memLp {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℂ} (hX : IsComplexGaussianFamily P X) (i : ι) : MemLp (X i) 2 P := by
  apply memLp_re_im_iff.mp
  constructor
  · simpa using (hX.1.hasGaussianLaw_eval (i, false)).memLp_two
  · simpa using (hX.1.hasGaussianLaw_eval (i, true)).memLp_two

private theorem integral_parts_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℂ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) (i j : Bool) :
    (∫ ω, (if i then (X ω).im else (X ω).re) *
      (if j then (Y ω).im else (Y ω).re) ∂P) =
      if i then
        if j then ((∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P).re -
          (∫ ω, X ω * Y ω ∂P).re) / 2
        else ((∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P).im +
          (∫ ω, X ω * Y ω ∂P).im) / 2
      else
        if j then ((∫ ω, X ω * Y ω ∂P).im -
          (∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P).im) / 2
        else ((∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P).re +
          (∫ ω, X ω * Y ω ∂P).re) / 2 := by
  have hrr := hX.re.integrable_mul hY.re
  have hii := hX.im.integrable_mul hY.im
  have hri := hX.re.integrable_mul hY.im
  have hir := hX.im.integrable_mul hY.re
  have hRP : (∫ ω, (X ω).re * (Y ω).re ∂P) - (∫ ω, (X ω).im * (Y ω).im ∂P) =
      (∫ ω, X ω * Y ω ∂P).re := by
    have h : (∫ ω, (X ω * Y ω).re ∂P) = (∫ ω, X ω * Y ω ∂P).re :=
      integral_re (hX.integrable_mul hY)
    simp only [Complex.mul_re] at h
    rw [integral_sub (f := fun ω => (X ω).re * (Y ω).re)
      (g := fun ω => (X ω).im * (Y ω).im) hrr hii] at h
    exact h
  have hIP : (∫ ω, (X ω).re * (Y ω).im ∂P) + (∫ ω, (X ω).im * (Y ω).re ∂P) =
      (∫ ω, X ω * Y ω ∂P).im := by
    have h : (∫ ω, (X ω * Y ω).im ∂P) = (∫ ω, X ω * Y ω ∂P).im :=
      integral_im (hX.integrable_mul hY)
    simp only [Complex.mul_im] at h
    rw [integral_add (f := fun ω => (X ω).re * (Y ω).im)
      (g := fun ω => (X ω).im * (Y ω).re) hri hir] at h
    exact h
  have hRC : (∫ ω, (X ω).re * (Y ω).re ∂P) + (∫ ω, (X ω).im * (Y ω).im ∂P) =
      (∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P).re := by
    have h : (∫ ω, (X ω * starRingEnd ℂ (Y ω)).re ∂P) =
        (∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P).re := integral_re (hX.integrable_mul hY.star)
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add] at h
    rw [integral_add (f := fun ω => (X ω).re * (Y ω).re)
      (g := fun ω => (X ω).im * (Y ω).im) hrr hii] at h
    exact h
  have hIC : (∫ ω, (X ω).im * (Y ω).re ∂P) - (∫ ω, (X ω).re * (Y ω).im ∂P) =
      (∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P).im := by
    have h : (∫ ω, (X ω * starRingEnd ℂ (Y ω)).im ∂P) =
        (∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P).im := integral_im (hX.integrable_mul hY.star)
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, mul_neg] at h
    rw [integral_add (f := fun ω => -((X ω).re * (Y ω).im))
      (g := fun ω => (X ω).im * (Y ω).re) hri.neg hir, integral_neg] at h
    linarith
  cases i <;> cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith

private theorem measurable_stShift (s a : ℝ) : Measurable (stShift s a) :=
  (ContinuousMap.continuous_precomp (Z := ℂ)
    ⟨fun q : ℝ × ℝ => (s + max q.1 0, a + q.2), by fun_prop⟩).measurable

private theorem gaussian_comp {Ω ι κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℂ} (hX : IsComplexGaussianFamily P X) (f : κ → ι) :
    IsComplexGaussianFamily P (fun k => X (f k)) :=
  ⟨hX.1.comp_right (fun q : κ × Bool => (f q.1, q.2)),
    fun k => hX.2.1 (f k), fun k => hX.2.2 (f k)⟩

private theorem gaussian_part_mean {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ι → Ω → ℂ} (hX : IsComplexGaussianFamily P X) (i : ι) (b : Bool) :
    ∫ ω, (if b then (X i ω).im else (X i ω).re) ∂P = 0 := by
  have hreal := (hX.1.hasGaussianLaw_eval (i, false)).integrable
  have himag := (hX.1.hasGaussianLaw_eval (i, true)).integrable
  have hi : Integrable (X i) P := Integrable.re_im_iff.mp ⟨hreal, himag⟩
  cases b
  · have h := integral_re hi
    rw [hX.2.2 i] at h
    exact h
  · have h := integral_im hi
    rw [hX.2.2 i] at h
    exact h

private theorem stShift_zero_eval (a : ℝ) (z : C(ℝ × ℝ, ℂ)) (q : ℝ × ℝ) :
    stShift 0 a z q = z (max q.1 0, q.2 + a) := by
  simp only [stShift, ContinuousMap.comp_apply, ContinuousMap.coe_mk, zero_add, add_comm a]

private def pastKernel (M s t x : ℝ) : ℝ × ℝ → ℝ :=
  (Iio s ×ˢ univ).indicator (heatKerM M (s + t) x)
private theorem kernel_spatial_integral (M s t x : ℝ) (hM : 0 < M) (ht : 0 < t)
    (z : ℝ × ℝ) :
    (∫ u in -(Real.pi * M)..Real.pi * M,
      perHeat M t x u * heatKerM M s u z) = pastKernel M s t x z := by
  by_cases hz : z ∈ Ioo 0 s ×ˢ Ico (-(Real.pi * M)) (Real.pi * M)
  · have hn : z ∈ Ioo 0 (s + t) ×ˢ Ico (-(Real.pi * M)) (Real.pi * M) :=
      ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hz.2⟩
    have hlt : z ∈ Iio s ×ˢ (univ : Set ℝ) := ⟨hz.1.2, mem_univ _⟩
    simp only [heatKerM, indicator_of_mem hz, pastKernel, indicator_of_mem hlt,
      indicator_of_mem hn]
    rw [(perHeat_mass_chapman M t (s - z.1) x z.2 hM ht (sub_pos.mpr hz.1.2)).2]
    congr 1; ring
  · have hr : pastKernel M s t x z = 0 := by
      by_cases hlt : z ∈ Iio s ×ˢ (univ : Set ℝ)
      · have hn : z ∉ Ioo 0 (s + t) ×ˢ Ico (-(Real.pi * M)) (Real.pi * M) := by
          intro hn
          exact hz ⟨⟨hn.1.1, hlt.1⟩, hn.2⟩
        simp [pastKernel, indicator_of_mem hlt, heatKerM, indicator_of_notMem hn]
      · exact indicator_of_notMem hlt _
    simp only [heatKerM, indicator_of_notMem hz, mul_zero, intervalIntegral.integral_zero, hr]
private theorem shifted_kernel_indicator (M s t x : ℝ) (hs : 0 ≤ s) :
    timeShift s (heatKerM M t x) =
      (Ioi s ×ˢ univ).indicator (heatKerM M (s + t) x) := by
  funext z
  by_cases hr : s < z.1
  · have hI : z ∈ Ioi s ×ˢ (univ : Set ℝ) := ⟨hr, mem_univ _⟩
    simp only [timeShift, ite_eq_left hr, indicator_of_mem hI]
    have he : (z.1 - s, z.2) ∈ Ioo 0 t ×ˢ Ico (-(Real.pi * M)) (Real.pi * M) ↔
        z ∈ Ioo 0 (s + t) ×ˢ Ico (-(Real.pi * M)) (Real.pi * M) := by
      constructor
      · rintro ⟨⟨_, h⟩, hy⟩
        exact ⟨⟨by linarith, by linarith⟩, hy⟩
      · rintro ⟨⟨_, h⟩, hy⟩
        exact ⟨⟨by linarith, by linarith⟩, hy⟩
    by_cases hn : z ∈ Ioo 0 (s + t) ×ˢ Ico (-(Real.pi * M)) (Real.pi * M)
    · simp only [heatKerM, indicator_of_mem hn, indicator_of_mem (he.mpr hn)]
      congr 1; ring
    · simp [heatKerM, hn, mt he.mp hn]
  · have hI : z ∉ Ioi s ×ˢ (univ : Set ℝ) := fun hz => hr hz.1
    simp only [timeShift, ite_eq_right hr, indicator_of_notMem hI]

private theorem ae_time_ne (s : ℝ) : ∀ᵐ z : ℝ × ℝ ∂stMeasure, z.1 ≠ s := by
  apply ae_restrict_of_ae
  have hn : (volume : Measure (ℝ × ℝ)) ({s} ×ˢ (univ : Set ℝ)) = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have he : {z : ℝ × ℝ | z.1 = s} = {s} ×ˢ (univ : Set ℝ) := by ext z; simp
  simpa only [ae_iff, not_not, he] using hn

private theorem kernel_restart_ae (M s t x : ℝ) (hs : 0 ≤ s) :
    (fun z => heatKerM M (s + t) x z - pastKernel M s t x z) =ᵐ[stMeasure]
      timeShift s (heatKerM M t x) := by
  rw [shifted_kernel_indicator M s t x hs]
  filter_upwards [ae_time_ne s] with z hz
  rcases lt_or_gt_of_ne hz with h | h
  · simp [pastKernel, h, not_lt.mpr h.le]
  · simp [pastKernel, h, not_lt.mpr h.le]

private theorem memLp_pastKernel (M s t x : ℝ) (hM : 0 < M) :
    MemLp (pastKernel M s t x) 2 stMeasure :=
  (memLp_heatKerM M (s + t) x hM).indicator
    (measurableSet_Iio.prod MeasurableSet.univ).nullMeasurableSet

private theorem memLp_shift_kernel (M s t x : ℝ) (hM : 0 < M) (hs : 0 ≤ s) :
    MemLp (timeShift s (heatKerM M t x)) 2 stMeasure := by
  rw [shifted_kernel_indicator M s t x hs]
  exact (memLp_heatKerM M (s + t) x hM).indicator
    (measurableSet_Ioi.prod MeasurableSet.univ).nullMeasurableSet

private theorem kernel_joint_measurable (M s : ℝ) (hM : 0 < M) :
    Measurable (fun p : ℝ × (ℝ × ℝ) => heatKerM M s p.1 p.2) := by
  classical
  let D : Set (ℝ × (ℝ × ℝ)) :=
    {p | p.2 ∈ Ioo 0 s ×ˢ Ico (-(Real.pi * M)) (Real.pi * M)}
  have hD : MeasurableSet D :=
    (measurableSet_Ioo.prod measurableSet_Ico).preimage measurable_snd
  have hc : ContinuousOn (fun p : ℝ × (ℝ × ℝ) =>
      perHeat M (s - p.2.1) p.1 p.2.2) D := by
    apply (perHeat_spec M hM).1.continuousOn.comp
      (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) =>
        (s - p.2.1, p.1, p.2.2))).continuousOn
    intro p hp
    exact ⟨sub_pos.mpr hp.1.2, mem_univ _⟩
  convert hc.measurable_piecewise continuous_zero.continuousOn hD using 1
  funext p
  by_cases hp : p ∈ D
  · rw [Set.piecewise_eq_of_mem D _ _ hp]
    exact indicator_of_mem (show p.2 ∈ Ioo 0 s ×ˢ
      Ico (-(Real.pi * M)) (Real.pi * M) from hp) _
  · rw [Set.piecewise_eq_of_notMem D _ _ hp]
    change heatKerM M s p.1 p.2 = 0
    exact indicator_of_notMem (show p.2 ∉ Ioo 0 s ×ˢ
      Ico (-(Real.pi * M)) (Real.pi * M) from hp) _

private abbrev RestartInterval (M : ℝ) := Icc (-(Real.pi * M)) (Real.pi * M)
private def restartMeasure (M : ℝ) : Measure (RestartInterval M) := volume.comap Subtype.val
private theorem restartMeasure_finite (M : ℝ) : IsFiniteMeasure (restartMeasure M) := by
  let : IsFiniteMeasureOnCompacts (restartMeasure M) :=
    IsFiniteMeasureOnCompacts.comap' volume continuous_subtype_val
      (MeasurableEmbedding.subtype_coe measurableSet_Icc)
  infer_instance
private theorem restartIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (M : ℝ) (hM : 0 < M) (f : ℝ → F) :
    (∫ e : RestartInterval M, f e ∂restartMeasure M) =
      ∫ u in -(Real.pi * M)..Real.pi * M, f u := by
  have hpos : 0 < Real.pi * M := by positivity
  rw [restartMeasure, integral_subtype_comap measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -(Real.pi * M) ≤ Real.pi * M)]
private theorem interval_perHeat_continuous (M t x : ℝ) (hM : 0 < M) (ht : 0 < t) :
    Continuous (fun e : RestartInterval M => perHeat M t x e) := by
  rw [← continuousOn_univ]
  apply (perHeat_spec M hM).1.continuousOn.comp
    (by fun_prop : Continuous (fun e : RestartInterval M => (t, x, (e:ℝ)))).continuousOn
  intro e _
  exact ⟨ht, mem_univ _⟩

private theorem kernel_wiener {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M s t x : ℝ) (hM : 0 < M) (ht : 0 < t)
    (Y : RestartInterval M → Ω → ℂ) (hY : Measurable (Function.uncurry Y))
    (hYe : ∀ e, Y e =ᵐ[P] cnoise W (heatKerM M s e) 0) :
    (fun ω => ∫ e : RestartInterval M, (perHeat M t x e : ℂ) * Y e ω ∂restartMeasure M) =ᵐ[P]
      cnoise W (pastKernel M s t x) 0 := by
  let : IsFiniteMeasure (restartMeasure M) := restartMeasure_finite M
  let h₁ : RestartInterval M → ℝ × ℝ → ℝ := fun e => heatKerM M s e
  let h₂ : RestartInterval M → ℝ × ℝ → ℝ := fun _ => 0
  have hm₁ (e : RestartInterval M) : MemLp (h₁ e) 2 stMeasure := memLp_heatKerM M s e hM
  have hm₂ (e : RestartInterval M) : MemLp (h₂ e) 2 stMeasure := MemLp.zero
  have hc₁ : Continuous (fun e => (hm₁ e).toLp (h₁ e)) :=
    (continuous_heatKerM M hM).comp (continuous_const.prodMk continuous_subtype_val)
  have hc₂ : Continuous (fun e => (hm₂ e).toLp (h₂ e)) := by
    change Continuous (fun _ : RestartInterval M => (0 : Lp ℝ 2 stMeasure))
    exact continuous_const
  have hj₁ : Measurable (Function.uncurry h₁) := by
    have hp : Measurable (fun p : RestartInterval M × (ℝ × ℝ) => ((p.1 : ℝ), p.2)) :=
      (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
    convert (kernel_joint_measurable M s hM).comp hp using 1
    funext p
    rfl
  have hj₂ : Measurable (Function.uncurry h₂) := measurable_const
  have hca := interval_perHeat_continuous M t x hM ht
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hca.continuousOn
  have hab : ∃ C, ∀ e : RestartInterval M, |perHeat M t x e| ≤ C :=
    ⟨C, fun e => hC e (mem_univ _)⟩
  have hF := (hW.wienerFubini (restartMeasure M) h₁ h₂ hm₁ hm₂ hc₁ hc₂ hj₁ hj₂ Y hY hYe
    (fun e => perHeat M t x e) hca.measurable hab).2
  have hI₁ : (fun z => ∫ e, perHeat M t x e * h₁ e z ∂restartMeasure M) =
      pastKernel M s t x := by
    funext z
    rw [restartIntegral M hM (fun u => perHeat M t x u * heatKerM M s u z)]
    exact kernel_spatial_integral M s t x hM ht z
  have hI₂ : (fun z => ∫ e, perHeat M t x e * h₂ e z ∂restartMeasure M) = 0 := by
    funext z
    simp [h₂]
  rw [hI₁, hI₂] at hF
  exact hF

private theorem heat_linearObject_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M s t x : ℝ) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 < t) :
    (fun ω => heatSG 1 t (fun y => linearObject M W ω (s, y)) x) =ᵐ[P]
      fun ω => (Real.sqrt 2 : ℂ) * rnoise W (pastKernel M s t x) ω := by
  let c : ℂ := (Real.sqrt 2 : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne'
  let Y : RestartInterval M → Ω → ℂ := fun e ω => c⁻¹ * linearObject M W ω (s, e)
  have hmZ : Measurable (linearObject M W) :=
    (hW.measurable_linearObject M hM).1.mono (hW.windowSigma_le (Ioi 0)) le_rfl
  have hY : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => continuous_const.mul ((linearObject M W ω).continuous.comp
        (continuous_const.prodMk continuous_subtype_val)))
      (fun e => measurable_const.mul ((ContinuousMap.measurable_eval (s, (e:ℝ))).comp hmZ))
  have hYe (e : RestartInterval M) : Y e =ᵐ[P] cnoise W (heatKerM M s e) 0 := by
    filter_upwards [hW.linearObject_ae_eq M hM (s, e),
      hW.rnoise_ae_eq_cnoise (heatKerM M s e) (memLp_heatKerM M s e hM)] with ω hω hn
    dsimp [Y]
    rw [hω, max_eq_left hs]
    change c⁻¹ * (c * rnoise W (heatKerM M s e) ω) = _
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact hn
  have hF := kernel_wiener hW M s t x hM ht Y hY hYe
  filter_upwards [hF, hW.rnoise_ae_eq_cnoise (pastKernel M s t x)
    (memLp_pastKernel M s t x hM)] with ω hFω hn
  rw [hn, ← hFω]
  have hZ := linearObject_mem_linSpace M W ω
  rw [(heatSG_periodic 1 t M hM ht (fun y => linearObject M W ω (s, y))
    ((linearObject M W ω).continuous.comp (continuous_const.prodMk continuous_id))
    (hZ.2.1 s)).2 x]
  simp only [sub_self, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [← restartIntegral M hM
    (fun u => (perHeat M t x u : ℂ) * linearObject M W ω (s, u)), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with e
  dsimp [Y]
  change _ = c * ((perHeat M t x e : ℂ) * (c⁻¹ * _))
  field_simp

private theorem rnoise_sub_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    rnoise W (h - g) =ᵐ[P] fun ω => rnoise W h ω - rnoise W g ω := by
  have h1 := hW.linear_ae false 1 (-1) h g hh hg
  have h2 := hW.linear_ae true 1 (-1) h g hh hg
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h1 h2
  filter_upwards [h1, h2] with ω h1 h2
  apply Complex.ext <;> assumption

private theorem rnoise_congr_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (h g : ℝ × ℝ → ℝ) (hh : MemLp h 2 stMeasure) (hg : MemLp g 2 stMeasure)
    (he : h =ᵐ[stMeasure] g) : rnoise W h =ᵐ[P] rnoise W g := by
  filter_upwards [hW.congr_ae false h g hh hg he,
    hW.congr_ae true h g hh hg he] with ω h1 h2
  apply Complex.ext <;> assumption

private theorem restart_at_positive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M s t x : ℝ) (hM : 0 < M) (hs : 0 ≤ s) (ht : 0 < t) :
    (fun ω => zRestart s (linearObject M W ω) (t, x)) =ᵐ[P]
      fun ω => linearObject M (shiftNoise s W) ω (t, x) := by
  have hh := memLp_heatKerM M (s + t) x hM
  have hg := memLp_pastKernel M s t x hM
  have hsh := memLp_shift_kernel M s t x hM hs
  have hlin := rnoise_sub_ae hW (heatKerM M (s + t) x) (pastKernel M s t x) hh hg
  have hcon := rnoise_congr_ae hW _ _ (hh.sub hg) hsh (kernel_restart_ae M s t x hs)
  have hWsh := (hW.isIsonormalPair_shiftNoise s hs).1
  filter_upwards [hW.linearObject_ae_eq M hM (s + t, x),
    hWsh.linearObject_ae_eq M hM (t, x), heat_linearObject_ae hW M s t x hM hs ht,
    hlin, hcon] with ω hn hshift hheat hlin hcon
  rw [max_eq_left (by linarith : 0 ≤ s + t)] at hn
  rw [max_eq_left ht.le] at hshift
  rw [(zRestart_spec M s hM hs).2.2 _ (linearObject_mem_linSpace M W ω) t ht.le x]
  rw [hn, hheat]
  calc
    _ = (Real.sqrt 2 : ℂ) *
        (rnoise W (heatKerM M (s + t) x) ω - rnoise W (pastKernel M s t x) ω) := by ring
    _ = (Real.sqrt 2 : ℂ) * rnoise W (timeShift s (heatKerM M t x)) ω := by
      rw [← hlin, hcon]
    _ = linearObject M (shiftNoise s W) ω (t, x) := hshift.symm

private theorem restart_at_point {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M s : ℝ) (hM : 0 < M) (hs : 0 ≤ s) (q : ℝ × ℝ) :
    (fun ω => zRestart s (linearObject M W ω) q) =ᵐ[P]
      fun ω => linearObject M (shiftNoise s W) ω q := by
  have hr (ω : Ω) := (zRestart_spec M s hM hs).1 (linearObject_mem_linSpace M W ω)
  have hz (ω : Ω) := linearObject_mem_linSpace M (shiftNoise s W) ω
  by_cases ht : 0 < q.1
  · exact restart_at_positive hW M s q.1 q.2 hM hs ht
  · apply Eventually.of_forall
    intro ω
    have hq : max q.1 0 = 0 := max_eq_right (le_of_not_gt ht)
    change zRestart s (linearObject M W ω) (q.1, q.2) =
      linearObject M (shiftNoise s W) ω (q.1, q.2)
    rw [(hr ω).1 q.1 q.2, (hz ω).1 q.1 q.2, hq, (hr ω).2.2 q.2, (hz ω).2.2 q.2]

private theorem restart_paths_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    (M s : ℝ) (hM : 0 < M) (hs : 0 ≤ s) :
    (fun ω => zRestart s (linearObject M W ω)) =ᵐ[P] linearObject M (shiftNoise s W) := by
  have hall : ∀ᵐ ω ∂P, ∀ q : ℚ × ℚ,
      zRestart s (linearObject M W ω) ((q.1:ℝ), (q.2:ℝ)) =
        linearObject M (shiftNoise s W) ω ((q.1:ℝ), (q.2:ℝ)) :=
    ae_all_iff.mpr fun q => restart_at_point hW M s hM hs ((q.1:ℝ), (q.2:ℝ))
  filter_upwards [hall] with ω hω
  apply ContinuousMap.coe_injective
  exact (Rat.denseRange_cast.prodMap Rat.denseRange_cast).equalizer
    (zRestart s (linearObject M W ω)).continuous
    (linearObject M (shiftNoise s W) ω).continuous (funext hω)

section LinearRestart

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}

/-- Lemma S3.7(a): spatial invariance of `𝔷_M`. -/
theorem map_stShift_linLaw (M a : ℝ) (hM : 0 < M) : (linLaw M).map (stShift 0 a) = linLaw M := by
  let hW := isIsonormalPair_stdNoise
  let : IsProbabilityMeasure noiseP := hW.isProbabilityMeasure
  have hm : Measurable (linearObject M stdNoise) :=
    (hW.measurable_linearObject M hM).1.mono (hW.windowSigma_le (Ioi 0)) le_rfl
  let F (ω : NoiseSpace) := stShift 0 a (linearObject M stdNoise ω)
  let D : Set (ℝ × ℝ) := Set.range (fun q : ℚ × ℚ => ((q.1 : ℝ), (q.2 : ℝ)))
  have hD : Dense D := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have hDc : D.Countable := Set.countable_range _
  have hbase := hW.linearObject_gaussian M hM
  let T (q : ℝ × ℝ) : ℝ × ℝ := (max q.1 0, q.2 + a)
  let Z (d : D) (ω : NoiseSpace) := linearObject M stdNoise ω (T d)
  let Y (d : D) (ω : NoiseSpace) := linearObject M stdNoise ω d
  have hZG : IsComplexGaussianFamily noiseP Z := gaussian_comp hbase.1 (fun d : D => T d)
  have hYG : IsComplexGaussianFamily noiseP Y := gaussian_comp hbase.1 Subtype.val
  have hcovC (d e : D) :
      (∫ ω, Z d ω * starRingEnd ℂ (Z e ω) ∂noiseP) =
        ∫ ω, Y d ω * starRingEnd ℂ (Y e ω) ∂noiseP := by
    dsimp [Z, Y]
    rw [hbase.2.1 (T d) (T e), hbase.2.1 d e]
    have hi := (heatKerM_periodic M (max d.1.1 0) (max e.1.1 0) d.1.2 e.1.2 a hM).2
    simp only [T, max_self, max_assoc, hi]
  have hcovP (d e : D) : (∫ ω, Z d ω * Z e ω ∂noiseP) =
      ∫ ω, Y d ω * Y e ω ∂noiseP := by
    rw [show (∫ ω, Z d ω * Z e ω ∂noiseP) = 0 from hbase.2.2 (T d) (T e),
      show (∫ ω, Y d ω * Y e ω ∂noiseP) = 0 from hbase.2.2 d e]
  let RZ (i : D × Bool) (ω : NoiseSpace) := if i.2 then (Z i.1 ω).im else (Z i.1 ω).re
  let RY (i : D × Bool) (ω : NoiseSpace) := if i.2 then (Y i.1 ω).im else (Y i.1 ω).re
  have hrLaw : noiseP.map (fun ω i => RZ i ω) = noiseP.map (fun ω i => RY i ω) := by
    apply map_eq_of_isGaussianProcess noiseP noiseP RZ RY hZG.1 hYG.1
      (fun i => by have hm := hZG.2.1 i.1; dsimp [RZ]; split <;> fun_prop)
      (fun i => by have hm := hYG.2.1 i.1; dsimp [RY]; split <;> fun_prop)
      (fun i => gaussian_part_mean hZG i.1 i.2) (fun i => gaussian_part_mean hYG i.1 i.2)
    intro i j
    rw [integral_parts_mul (complex_gaussian_memLp hZG i.1) (complex_gaussian_memLp hZG j.1),
      integral_parts_mul (complex_gaussian_memLp hYG i.1) (complex_gaussian_memLp hYG j.1),
      hcovC i.1 j.1, hcovP i.1 j.1]
  let G (r : D × Bool → ℝ) (d : D) : ℂ := ⟨r (d, false), r (d, true)⟩
  have hG : Measurable G := by
    apply measurable_pi_iff.mpr
    intro d
    have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
      convert (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const) using 1
      · funext p
        exact Complex.mk_eq_add_mul_I p.1 p.2
    have hp : Measurable (fun r : D × Bool → ℝ => (r (d, false), r (d, true))) :=
      (measurable_pi_apply (d, false)).prodMk (measurable_pi_apply (d, true))
    exact hmk.measurable.comp hp
  have hRZ : Measurable (fun ω i => RZ i ω) := measurable_pi_iff.mpr
    (fun i => by have hm := hZG.2.1 i.1; dsimp [RZ]; split <;> fun_prop)
  have hRY : Measurable (fun ω i => RY i ω) := measurable_pi_iff.mpr
    (fun i => by have hm := hYG.2.1 i.1; dsimp [RY]; split <;> fun_prop)
  have hLaw := congrArg (Measure.map G) hrLaw
  rw [Measure.map_map hG hRZ, Measure.map_map hG hRY] at hLaw
  have hEval : Measurable (fun f : C(ℝ × ℝ, ℂ) => fun d : D => f d) :=
    measurable_pi_iff.mpr (fun d => ContinuousMap.measurable_eval (d : ℝ × ℝ))
  have hF : Measurable F := (measurable_stShift 0 a).comp hm
  have hfields : noiseP.map F = noiseP.map (linearObject M stdNoise) := by
    apply measure_eq_of_map_restrict_eq D hD hDc
    rw [Measure.map_map hEval hF, Measure.map_map hEval hm]
    convert hLaw using 1
    · congr 1
      funext ω d
      simp only [F, stShift_zero_eval, G, Function.comp_def, RZ, Bool.false_eq_true, ite_false,
        ite_true, Z, T, Complex.eta]
    · congr 1
  rw [linLaw, Measure.map_map (measurable_stShift 0 a) hm]
  exact hfields

/-- Lemma S3.7(b): adaptedness, `z|_{[0,s] × ℝ}` is `𝒢_{(0,s)}`-measurable. -/
theorem IsIsonormalPair.measurable_timeStop_linearObject (hW : IsIsonormalPair P W) (M s : ℝ)
    (hM : 0 < M) (hs : 0 < s) :
    Measurable[windowSigma P W (Set.Ioo 0 s)] fun ω ↦ timeStop s (linearObject M W ω) := by
  have hambi : Measurable (linearObject M W) :=
    (hW.measurable_linearObject M hM).1.mono (hW.windowSigma_le (Ioi 0)) le_rfl
  apply (@ContinuousMap.measurable_iff_eval (ℝ × ℝ) ℂ _ _ _ _ _ _ _ _ Ω
    (windowSigma P W (Ioo 0 s)) _).mpr
  intro q
  let t := max (min q.1 s) 0
  have ht : t ≤ s := max_le (min_le_right _ _) hs.le
  have hsupport : Function.support (heatKerM M t q.2) ⊆ Ioo (0 : ℝ) s ×ˢ univ := by
    intro z hz
    have hzmem : z ∈ Ioo 0 t ×ˢ Ico (-(Real.pi * M)) (Real.pi * M) := by
      by_contra hnot
      exact hz (by simp [heatKerM, hnot])
    exact ⟨⟨hzmem.1.1, hzmem.1.2.trans_le ht⟩, mem_univ _⟩
  have h1 := measurable_window_noise P W (Ioo 0 s) false (heatKerM M t q.2)
    (memLp_heatKerM M _ _ hM) hsupport
  have h2 := measurable_window_noise P W (Ioo 0 s) true (heatKerM M t q.2)
    (memLp_heatKerM M _ _ hM) hsupport
  have hmk : Continuous (fun p : ℝ × ℝ => (⟨p.1, p.2⟩ : ℂ)) := by
    convert (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const) using 1
    · funext p
      exact Complex.mk_eq_add_mul_I p.1 p.2
  have hnoise : Measurable[windowSigma P W (Ioo 0 s)]
      (fun ω => (Real.sqrt 2 : ℂ) * rnoise W (heatKerM M t q.2) ω) :=
    measurable_const.mul (hmk.measurable.comp (h1.prodMk h2))
  have heq := hW.linearObject_ae_eq M hM (min q.1 s, q.2)
  exact window_measurable_of_ae_eq hW (Ioo 0 s) hnoise
    ((ContinuousMap.measurable_eval (min q.1 s, q.2)).comp hambi) heq.symm

/-- Lemma S3.7(c) (restart): `z(s + ·) - S(·) z(s) = z_M[θ_s W]` almost surely; the right side is
`𝒢_{(s,∞)}`-measurable with law `𝔷_M`. -/
theorem IsIsonormalPair.zRestart_linearObject (hW : IsIsonormalPair P W) (M s : ℝ) (hM : 0 < M)
    (hs : 0 ≤ s) :
    (fun ω ↦ zRestart s (linearObject M W ω)) =ᵐ[P] linearObject M (shiftNoise s W) ∧
      Measurable[windowSigma P W (Set.Ioi s)] (linearObject M (shiftNoise s W)) ∧
      P.map (linearObject M (shiftNoise s W)) = linLaw M := by
  exact ⟨restart_paths_ae hW M s hM hs, measurable_shifted_linearObject hW M s hM hs,
    (hW.isIsonormalPair_shiftNoise s hs).1.map_linearObject M hM⟩

/-- Lemma S3.7(d): `z|_{[0,s] × ℝ}` and `z^{(s)}` are independent. -/
theorem IsIsonormalPair.indepFun_timeStop_shift (hW : IsIsonormalPair P W) (M s : ℝ) (hM : 0 < M)
    (hs : 0 < s) :
    IndepFun (fun ω ↦ timeStop s (linearObject M W ω)) (linearObject M (shiftNoise s W)) P := by
  apply (IndepFun_iff_Indep _ _ P).mpr
  exact indep_of_indep_of_le (hW.indep_windowSigma s)
    (measurable_iff_comap_le.mp (hW.measurable_timeStop_linearObject M s hM hs))
    (measurable_iff_comap_le.mp (measurable_shifted_linearObject hW M s hM hs.le))

end LinearRestart

end InfiniteVolume.Stochastic
