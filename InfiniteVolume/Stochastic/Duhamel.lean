module

public import InfiniteVolume.Stochastic.HeatSemigroup

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# The Duhamel operator

The Duhamel and mollification results of Lemma S2.4 of `docs/notes/stochastic-heat-langevin.md`.
The definitions are in `HeatSemigroup`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace
  BoundedContinuousFunction Convolution

namespace InfiniteVolume.Stochastic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiff_molKer (ε : ℝ) (k : ℕ) : ContDiff ℝ k (molKer ε) := by
  exact contDiff_const.mul ((molBump.contDiff_normed (μ := volume)).comp
    (contDiff_id.div_const ε))

private theorem hasCompactSupport_molKer (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (molKer ε) := by
  have h := (molBump.hasCompactSupport_normed (μ := volume)).comp_homeomorph
    (Homeomorph.mulRight₀ ε⁻¹ (inv_ne_zero (ne_of_gt hε)))
  have h' := h.mul_left (f := fun _ : ℝ => ε⁻¹)
  change HasCompactSupport (fun y => ε⁻¹ * molBump.normed volume (y * ε⁻¹)) at h'
  change HasCompactSupport (fun y => ε⁻¹ * molBump.normed volume (y / ε))
  simpa only [div_eq_mul_inv] using h'

private theorem isBUCOn_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {G : ℝ → ℝ → E} (hG : IsBUCOn T G) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    IsBUC (G s) := by
  obtain ⟨C, hC⟩ := hG.1
  refine ⟨⟨C, hC s hs⟩, ?_⟩
  rw [← uniformContinuousOn_univ]
  exact hG.2.comp (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
    (fun x _ => ⟨hs, Set.mem_univ x⟩)

/-- Lemma S2.4(c): commutation with translations. -/
theorem duhamelD_comp_add_right [CompleteSpace E] (b a : ℝ) (G : ℝ → ℝ → E) (t x : ℝ) :
    duhamelD b (fun s y ↦ G s (y + a)) t x = duhamelD b G t (x + a) := by
  simp only [duhamelD]
  congr 1
  funext s
  exact heatSG_comp_add_right b (t - s) a (G s) x

/-- Lemma S2.4(a): the uniform Duhamel bound on the time slab. -/
theorem norm_duhamelD_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b T : ℝ) (G : ℝ → ℝ → E) (hG : IsBUCOn T G) (C : ℝ)
    (hC : ∀ s ∈ Set.Icc 0 T, ∀ y, ‖G s y‖ ≤ C) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    ‖duhamelD b G t x‖ ≤ t * Real.exp (|b| * t) * C := by
  have hC0 : 0 ≤ C := (norm_nonneg (G 0 x)).trans (hC 0 ⟨le_rfl, ht.1.trans ht.2⟩ x)
  have hb (s : ℝ) (hs : s ∈ Set.uIoc 0 t) :
      ‖heatSG b (t - s) (G s) x‖ ≤ Real.exp (|b| * t) * C := by
    rw [Set.uIoc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    calc
      _ ≤ Real.exp (-b * (t - s)) * C :=
        norm_heatSG_le b (t - s) (by linarith [hs.2]) (G s)
          (isBUCOn_slice hG hsT).2.continuous C (hC s hsT) x
      _ ≤ Real.exp (|b| * t) * C := by
        apply mul_le_mul_of_nonneg_right _ hC0
        apply Real.exp_le_exp.mpr
        calc
          -b * (t - s) ≤ |b| * (t - s) :=
            mul_le_mul_of_nonneg_right (neg_le_abs b) (by linarith [hs.2])
          _ ≤ |b| * t := mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (abs_nonneg b)
  calc
    ‖duhamelD b G t x‖ ≤ (Real.exp (|b| * t) * C) * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const hb
    _ = _ := by rw [sub_zero, abs_of_nonneg ht.1]; ring

private theorem norm_convolution_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ → ℝ) (ha : Integrable a) (f : ℝ → E) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) (x : ℝ) :
    ‖(a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x‖ ≤ (∫ y, |a y|) * C := by
  rw [convolution_lsmul, ← integral_mul_const]
  apply norm_integral_le_of_norm_le (ha.norm.mul_const C)
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hC (x - y)) (abs_nonneg _)

private theorem isBUC_compact_convolution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a : ℝ → ℝ) (ha : ContDiff ℝ 1 a) (hca : HasCompactSupport a)
    (f : ℝ → E) (hf : Continuous f) (hfb : ∃ C, ∀ y, ‖f y‖ ≤ C) :
    IsBUC (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) := by
  obtain ⟨C, hC⟩ := hfb
  have hi : Integrable a := ha.continuous.integrable_of_hasCompactSupport hca
  have hi' : Integrable (deriv a) := (ha.continuous_deriv le_rfl).integrable_of_hasCompactSupport
    hca.deriv
  have hd (x : ℝ) := hca.hasDerivAt_convolution_left (μ := (volume : Measure ℝ))
    (ContinuousLinearMap.lsmul ℝ ℝ)
    ha hf.locallyIntegrable x
  have hder : deriv (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) =
      deriv a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f := funext fun x => (hd x).deriv
  refine ⟨⟨(∫ y, |a y|) * C, norm_convolution_bounded a hi f C hC⟩, ?_⟩
  apply LipschitzWith.uniformContinuous
  apply lipschitzWith_of_nnnorm_deriv_le (C := Real.nnabs ((∫ y, |deriv a y|) * C))
    (fun x => (hd x).differentiableAt)
  intro x
  rw [← NNReal.coe_le_coe]
  simp only [coe_nnnorm, Real.coe_nnabs, hder]
  exact (norm_convolution_bounded (deriv a) hi' f C hC x).trans (le_abs_self _)

theorem contDiff_mollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : IsBUC f) (k : ℕ) :
    ContDiff ℝ k (mollify ε f) ∧ IsBUC (iteratedDeriv k (mollify ε f)) := by
  have hφ : ContDiff ℝ (⊤ : ℕ∞) (molKer ε) := contDiff_infty.mpr (contDiff_molKer ε)
  have hcφ := hasCompactSupport_molKer ε hε
  have hk (j : ℕ) : HasCompactSupport (iteratedDeriv j (molKer ε)) := by
    induction j with
    | zero => simpa only [iteratedDeriv_zero] using hcφ
    | succ j ih => simpa only [iteratedDeriv_succ] using ih.deriv
  have hj (j : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv j (molKer ε)) := by
    rw [iteratedDeriv_eq_iterate]
    exact hφ.iterate_deriv j
  have hder (j : ℕ) : deriv ((iteratedDeriv j (molKer ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) =
      (iteratedDeriv (j + 1) (molKer ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f := by
    funext x
    rw [iteratedDeriv_succ]
    exact ((hk j).hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((hj j).of_le (by simp)) hf.2.continuous.locallyIntegrable x).deriv
  have heq (j : ℕ) : iteratedDeriv j (mollify ε f) =
      (iteratedDeriv j (molKer ε)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f := by
    induction j with
    | zero => simp only [iteratedDeriv_zero]; rfl
    | succ j ih => rw [iteratedDeriv_succ, ih, hder]
  constructor
  · exact hcφ.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      ((contDiff_molKer ε k)) hf.2.continuous.locallyIntegrable
  · rw [heq]
    exact isBUC_compact_convolution _ ((hj k).of_le (by simp)) (hk k) f hf.2.continuous hf.1

private theorem integral_molKer (ε : ℝ) (hε : 0 < ε) : ∫ y, molKer ε y = 1 := by
  calc
    ∫ y, molKer ε y = ε⁻¹ * ∫ y, molBump.normed volume (ε⁻¹ * y) := by
      rw [← integral_const_mul]
      congr 1
      ext y
      dsimp [molKer]
      rw [div_eq_mul_inv, mul_comm y]
    _ = ε⁻¹ * (|ε| * ∫ y, molBump.normed volume y) := by
      rw [Measure.integral_comp_inv_mul_left, smul_eq_mul]
    _ = 1 := by rw [abs_of_pos hε, molBump.integral_normed]; field_simp

private theorem molKer_support_bound (ε y : ℝ) (hε : 0 < ε) (hy : molKer ε y ≠ 0) :
    |y| < ε := by
  have hn : molBump.normed volume (y / ε) ≠ 0 := fun h => hy (by simp only [molKer, h, mul_zero])
  have hs : y / ε ∈ Function.support (molBump.normed volume) := hn
  rw [molBump.support_normed_eq] at hs
  have hdiv : |y / ε| < 1 := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, molBump] using hs
  rwa [abs_div, abs_of_pos hε, div_lt_one hε] at hdiv

private theorem norm_mollify_sub_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : Continuous f) (C : ℝ)
    (hC : ∀ x, ‖f x‖ ≤ C) (x η : ℝ)
    (hd : ∀ y, |y| < ε → ‖f (x - y) - f x‖ ≤ η) : ‖mollify ε f x - f x‖ ≤ η := by
  have hiφ : Integrable (molKer ε) :=
    (contDiff_molKer ε 0).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_molKer ε hε)
  have hpos (y : ℝ) : 0 ≤ molKer ε y :=
    mul_nonneg (inv_nonneg.mpr hε.le) (molBump.nonneg_normed _)
  have hi : Integrable (fun y => molKer ε y • f (x - y)) :=
    hiφ.smul_bdd C (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hC (x - y))
  have hconst : (∫ y, molKer ε y • f x) = f x := by
    rw [integral_smul_const, integral_molKer ε hε, one_smul]
  calc
    ‖mollify ε f x - f x‖ = ‖(∫ y, molKer ε y • f (x - y)) - ∫ y, molKer ε y • f x‖ := by
      rw [hconst]
      rfl
    _ = ‖∫ y, molKer ε y • (f (x - y) - f x)‖ := by
      rw [← integral_sub hi (hiφ.smul_const (f x))]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with y
      rw [smul_sub]
    _ ≤ ∫ y, molKer ε y * η := by
      apply norm_integral_le_of_norm_le (hiφ.mul_const η)
      apply Filter.Eventually.of_forall
      intro y
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hpos y)]
      by_cases hy : molKer ε y = 0
      · rw [hy, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hd y (molKer_support_bound ε y hε hy)) (hpos y)
    _ = η := by rw [integral_mul_const, integral_molKer ε hε, one_mul]

/-- Lemma S2.4(e): mollification converges uniformly on `X` and on `C([0, T]; X)`. -/
theorem tendsto_mollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (T : ℝ) (G : ℝ → ℝ → E) (hG : IsBUCOn T G) :
    Tendsto (fun ε ↦ ⨆ q ∈ Set.Icc 0 T ×ˢ (Set.univ : Set ℝ),
      ‖mollify ε (G q.1) q.2 - G q.1 q.2‖ₑ) (𝓝[>] 0) (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro η hη
  by_cases hηtop : η = ⊤
  · subst η
    exact Filter.Eventually.of_forall fun _ => le_top
  have hηreal : 0 < η.toReal := ENNReal.toReal_pos (ne_of_gt hη) hηtop
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hG.2 η.toReal hηreal
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < δ := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hδ).filter_mono inf_le_left]
      with ε hε hεδ
    exact ⟨hε, hεδ⟩
  filter_upwards [hev] with ε hε
  apply iSup_le
  intro q
  apply iSup_le
  intro hq
  obtain ⟨C, hC⟩ := hG.1
  have hnorm : ‖mollify ε (G q.1) q.2 - G q.1 q.2‖ ≤ η.toReal := by
    apply norm_mollify_sub_le ε hε.1 (G q.1) (isBUCOn_slice hG hq.1).2.continuous C
      (hC q.1 hq.1) q.2 η.toReal
    intro y hy
    have hdist : dist (q.1, q.2 - y) q < δ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq,
        show q.2 - y - q.2 = -y by ring, abs_neg, max_eq_right (abs_nonneg y)]
      exact hy.trans hε.2
    have h := hδ' (q.1, q.2 - y) ⟨hq.1, mem_univ _⟩ q hq hdist
    simpa only [dist_eq_norm] using h.le
  rw [← ENNReal.ofReal_toReal hηtop]
  simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hnorm

private theorem heatSG_eq_convolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b t : ℝ) (ht : 0 < t) (f : ℝ → E) :
    heatSG b t f = (fun y => Real.exp (-b * t) * gaussKer t y) ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ] f := by
  funext x
  rw [heatSG, ite_eq_left ht, convolution_lsmul_swap (μ := (volume : Measure ℝ))]

private theorem gaussKer_scale (t w : ℝ) (ht : 0 < t) :
    Real.sqrt t * gaussKer t (Real.sqrt t * w) = gaussKer 1 w := by
  simp only [gaussKer, ite_eq_left ht, ite_eq_left zero_lt_one, mul_one]
  have hnorm : Real.sqrt t * (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) =
      (4 * Real.pi) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, Real.mul_rpow (by positivity : 0 ≤ 4 * Real.pi) ht.le]
    rw [mul_left_comm, ← Real.rpow_add ht]
    norm_num
  rw [← mul_assoc, hnorm]
  congr 1
  congr 1
  rw [mul_pow, Real.sq_sqrt ht.le]
  field_simp

private theorem heatSG_scaled {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b t : ℝ) (ht : 0 < t) (f : ℝ → E) (x : ℝ) :
    heatSG b t f x = Real.exp (-b * t) •
      ∫ y, gaussKer 1 y • f (x - Real.sqrt t * y) := by
  have hsqrt : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hscale : (∫ y, gaussKer 1 y • f (x - Real.sqrt t * y)) =
      ∫ y, gaussKer t y • f (x - y) := by
    calc
      _ = Real.sqrt t • ∫ y, gaussKer t (Real.sqrt t * y) • f (x - Real.sqrt t * y) := by
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards [] with y
        rw [smul_smul, gaussKer_scale t y ht]
      _ = Real.sqrt t • (|(Real.sqrt t)⁻¹| • ∫ y, gaussKer t y • f (x - y)) := by
        rw [Measure.integral_comp_mul_left (fun y => gaussKer t y • f (x - y)) (Real.sqrt t)]
      _ = _ := by
        rw [smul_smul, abs_of_pos (inv_pos.mpr hsqrt), mul_inv_cancel₀ (ne_of_gt hsqrt),
          one_smul]
  rw [hscale, heatSG_eq_convolution b t ht, convolution_lsmul]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [smul_smul]

private def slabClamp (T s : ℝ) : ℝ := max 0 (min T s)

private theorem slabClamp_mem (T s : ℝ) (hT : 0 ≤ T) : slabClamp T s ∈ Set.Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private theorem slabClamp_eq {T s : ℝ} (hs : s ∈ Set.Icc 0 T) : slabClamp T s = s := by
  rw [slabClamp, min_eq_right hs.2, max_eq_right hs.1]

private def slabTranslate {T : ℝ} (hT : 0 ≤ T) (G : ℝ → ℝ → E) (hG : IsBUCOn T G)
    (p : ℝ × ℝ) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x => G (slabClamp T p.1) (x - p.2))
    ((isBUCOn_slice hG (slabClamp_mem T p.1 hT)).2.continuous.comp
      (continuous_id.sub continuous_const)) hG.1.choose
        (fun x => hG.1.choose_spec _ (slabClamp_mem T p.1 hT) (x - p.2))

private theorem uniformContinuous_slabTranslate {T : ℝ} (hT : 0 ≤ T)
    (G : ℝ → ℝ → E) (hG : IsBUCOn T G) : UniformContinuous (slabTranslate hT G hG) := by
  have hc : UniformContinuous (fun s : ℝ => slabClamp T s) :=
    lipschitzWith_max.uniformContinuous.comp (uniformContinuous_const.prodMk
      (lipschitzWith_min.uniformContinuous.comp
        (uniformContinuous_const.prodMk uniformContinuous_id)))
  have hp : UniformContinuous (fun p : ℝ × ℝ => (slabClamp T p.1, p.2)) :=
    (hc.comp uniformContinuous_fst).prodMk uniformContinuous_snd
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.mp hG.2 (ε / 2) (by positivity)
  obtain ⟨δ', hδpos, hδ''⟩ := Metric.uniformContinuous_iff.mp hp δ hδ
  refine ⟨δ', hδpos, fun a b hab => ?_⟩
  have hbound : dist (slabTranslate hT G hG a) (slabTranslate hT G hG b) ≤ ε / 2 := by
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro x
    have heq : dist (x - a.2) (x - b.2) = dist a.2 b.2 := by
      rw [Real.dist_eq, Real.dist_eq,
        show x - a.2 - (x - b.2) = -(a.2 - b.2) by ring, abs_neg]
    have hdist : dist (slabClamp T a.1, x - a.2) (slabClamp T b.1, x - b.2) < δ := by
      rw [Prod.dist_eq, heq]
      exact hδ'' hab
    exact (hδ' _ ⟨slabClamp_mem T a.1 hT, mem_univ _⟩
      _ ⟨slabClamp_mem T b.1 hT, mem_univ _⟩ hdist).le
  exact hbound.trans_lt (by linarith)

private theorem exists_continuous_heat_family_lift [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    (G : ℝ → ℝ → E) (hG : IsBUCOn T G) (b : ℝ) :
    ∃ H : ℝ × ℝ → ℝ →ᵇ E, Continuous H ∧ ∀ r s, 0 ≤ r → s ∈ Set.Icc 0 T → ∀ x,
      H (r, s) x = heatSG b r (G s) x := by
  let τ := slabTranslate hT G hG
  have hτ : Continuous τ := (uniformContinuous_slabTranslate hT G hG).continuous
  let C := hG.1.choose
  have hC (s : ℝ) (hs : s ∈ Set.Icc 0 T) (x : ℝ) : ‖G s x‖ ≤ C := hG.1.choose_spec s hs x
  have hC0 : 0 ≤ C := (norm_nonneg (G 0 0)).trans (hC 0 ⟨le_rfl, hT⟩ 0)
  have hτbound (p : ℝ × ℝ) : ‖τ p‖ ≤ C := by
    apply (BoundedContinuousFunction.norm_le hC0).mpr
    intro x
    exact hC _ (slabClamp_mem T p.1 hT) _
  have hg : Integrable (gaussKer 1) := by
    by_contra hn
    have hmass := (gaussKer_spec 1 1 zero_lt_one zero_lt_one).2.1
    rw [integral_undef hn] at hmass
    norm_num at hmass
  have hgpos (y : ℝ) : 0 < gaussKer 1 y := (gaussKer_spec 1 1 zero_lt_one zero_lt_one).1 y
  let F : (ℝ × ℝ) → ℝ → ℝ →ᵇ E := fun p y => gaussKer 1 y • τ (p.2, Real.sqrt p.1 * y)
  have hi (p : ℝ × ℝ) : Integrable (F p) := hg.smul_bdd C
    (hτ.comp (continuous_const.prodMk (continuous_const.mul continuous_id))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hτbound (p.2, Real.sqrt p.1 * y))
  have hc : Continuous (fun p => ∫ y, F p y) := by
    refine continuous_of_dominated (fun p => (hi p).aestronglyMeasurable) ?_ (hg.mul_const C) ?_
    · intro p
      apply Filter.Eventually.of_forall
      intro y
      change ‖gaussKer 1 y • τ (p.2, Real.sqrt p.1 * y)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hgpos y)]
      exact mul_le_mul_of_nonneg_left (hτbound _) (hgpos y).le
    · apply Filter.Eventually.of_forall
      intro y
      exact (hτ.comp (continuous_snd.prodMk
        ((Real.continuous_sqrt.comp continuous_fst).mul continuous_const))).const_smul
          (gaussKer 1 y)
  let H : (ℝ × ℝ) → ℝ →ᵇ E := fun p => Real.exp (-b * p.1) • ∫ y, F p y
  refine ⟨H, (by exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-b * p.1)).smul hc), ?_⟩
  intro r s hr hs x
  have heval : H (r, s) x = Real.exp (-b * r) •
      ∫ y, gaussKer 1 y • G s (x - Real.sqrt r * y) := by
    change (Real.exp (-b * r) • ∫ y, F (r, s) y) x = _
    rw [smul_apply]
    have h := (BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm (hi (r, s))
    change (∫ y, (F (r, s) y) x) = (∫ y, F (r, s) y) x at h
    rw [← h]
    change Real.exp (-b * r) • (∫ y, gaussKer 1 y •
      G (slabClamp T s) (x - Real.sqrt r * y)) = _
    rw [slabClamp_eq hs]
  rw [heval]
  by_cases hr0 : r = 0
  · subst r
    simp only [mul_zero, Real.exp_zero, one_smul, Real.sqrt_zero, zero_mul, sub_zero,
      integral_smul_const, (gaussKer_spec 1 1 zero_lt_one zero_lt_one).2.1, one_smul,
      heatSG, lt_self_iff_false, ite_false]
  · exact (heatSG_scaled b r (lt_of_le_of_ne hr (Ne.symm hr0)) (G s) x).symm

private theorem continuousOn_heatSG_backward [CompleteSpace E] {T : ℝ}
    (G : ℝ → ℝ → E) (hG : IsBUCOn T G) (b t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    ContinuousOn (fun s => heatSG b (t - s) (G s) x) (Set.Icc 0 t) := by
  obtain ⟨H, hH, hrep⟩ := exists_continuous_heat_family_lift (ht.1.trans ht.2) G hG b
  have hc : Continuous (fun s => H (t - s, s) x) :=
    (BoundedContinuousFunction.evalCLM ℝ x).continuous.comp
      (hH.comp ((continuous_const.sub continuous_id).prodMk continuous_id))
  apply hc.continuousOn.congr
  intro s hs
  exact (hrep (t - s) s (by linarith [hs.2]) ⟨hs.1, hs.2.trans ht.2⟩ x).symm

omit [NormedSpace ℝ E] in
private theorem isBUCOn_norm {T : ℝ} (G : ℝ → ℝ → E) (hG : IsBUCOn T G) :
    IsBUCOn T (fun s x => ‖G s x‖) := by
  obtain ⟨C, hC⟩ := hG.1
  refine ⟨⟨C, fun s hs x => ?_⟩, uniformContinuous_norm.comp_uniformContinuousOn hG.2⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact hC s hs x

/-- The Duhamel operator satisfies the pointwise norm inequality. -/
theorem norm_duhamelD_le_duhamelD_norm [CompleteSpace E]
    (b T : ℝ) (G : ℝ → ℝ → E) (hG : IsBUCOn T G) (t : ℝ)
    (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    ‖duhamelD b G t x‖ ≤ duhamelD b (fun s y ↦ ‖G s y‖) t x := by
  rw [duhamelD, duhamelD]
  calc
    _ ≤ ∫ s in (0 : ℝ)..t, ‖heatSG b (t - s) (G s) x‖ :=
      intervalIntegral.norm_integral_le_integral_norm ht.1
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on ht.1
        ((continuousOn_heatSG_backward G hG b t ht x).norm.intervalIntegrable_of_Icc ht.1)
        ((continuousOn_heatSG_backward (fun s y => ‖G s y‖) (isBUCOn_norm G hG)
          b t ht x).intervalIntegrable_of_Icc ht.1)
      intro s hs
      have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      exact norm_heatSG_le_heatSG_norm b (t - s) (G s) (isBUCOn_slice hG hsT).2.continuous
        (isBUCOn_slice hG hsT).1 x

/-- Lemma S2.4(b): positivity and monotonicity (real fields). -/
theorem duhamelD_mono (b T : ℝ) (G G' : ℝ → ℝ → ℝ) (hG : IsBUCOn T G) (hG' : IsBUCOn T G')
    (hle : ∀ s ∈ Set.Icc 0 T, ∀ y, G s y ≤ G' s y) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    duhamelD b G t x ≤ duhamelD b G' t x := by
  rw [duhamelD, duhamelD]
  apply intervalIntegral.integral_mono_on ht.1
    ((continuousOn_heatSG_backward G hG b t ht x).intervalIntegrable_of_Icc ht.1)
    ((continuousOn_heatSG_backward G' hG' b t ht x).intervalIntegrable_of_Icc ht.1)
  intro s hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have h0 := isBUCOn_slice hG hsT
  have h1 := isBUCOn_slice hG' hsT
  obtain ⟨C, hC⟩ := h0.1
  obtain ⟨D, hD⟩ := h1.1
  have hc : Continuous (G' s - G s) := h1.2.continuous.sub h0.2.continuous
  have hb : ∃ B, ∀ y, |(G' s - G s) y| ≤ B := by
    refine ⟨D + C, fun y => ?_⟩
    exact (norm_sub_le (G' s y) (G s y)).trans (add_le_add (hD y) (hC y))
  have hp := heatSG_nonneg b (t - s) (G' s - G s) hc hb
    (fun y => sub_nonneg.mpr (hle s hsT y)) x
  rw [heatSG_sub b (t - s) (G' s) (G s) h1.2.continuous h0.2.continuous ⟨D, hD⟩ ⟨C, hC⟩] at hp
  exact sub_nonneg.mp hp

private theorem exists_continuous_duhamel_lift [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T)
    (G : ℝ → ℝ → E) (hG : IsBUCOn T G) (b : ℝ) :
    ∃ D : ℝ → ℝ →ᵇ E, Continuous D ∧ ∀ t ∈ Set.Icc 0 T, ∀ x, D t x = duhamelD b G t x := by
  obtain ⟨H, hH, hrep⟩ := exists_continuous_heat_family_lift hT G hG b
  let D : ℝ → ℝ →ᵇ E := fun t => ∫ s in (0 : ℝ)..t, H (t - s, s)
  have hc : Continuous (fun p : ℝ × ℝ => H (p.1 - p.2, p.2)) :=
    hH.comp ((continuous_fst.sub continuous_snd).prodMk continuous_snd)
  refine ⟨D, intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    hc continuous_id, ?_⟩
  intro t ht x
  have hi : IntervalIntegrable (fun s => H (t - s, s)) volume 0 t :=
    (hH.comp ((continuous_const.sub continuous_id).prodMk continuous_id)).intervalIntegrable _ _
  have h := (BoundedContinuousFunction.evalCLM ℝ x).intervalIntegral_comp_comm hi
  change (∫ s in (0 : ℝ)..t, H (t - s, s) x) = D t x at h
  rw [← h, duhamelD]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht.1] at hs
  exact hrep (t - s) s (by linarith [hs.2]) ⟨hs.1, hs.2.trans ht.2⟩ x

/-- Lemma S2.4(a): `𝒟_b` maps `C([0,T]; X)` to itself, with the bound
`‖𝒟_bG(t)‖ ≤ t e^{|b|t}‖G‖_T`. -/
theorem isBUCOn_duhamelD [CompleteSpace E] {T : ℝ} {G : ℝ → ℝ → E}
    (hG : IsBUCOn T G) (b : ℝ) : IsBUCOn T (duhamelD b G) := by
  by_cases hT : 0 ≤ T
  · obtain ⟨D, hD, hrep⟩ := exists_continuous_duhamel_lift hT G hG b
    obtain ⟨C, hC⟩ := hG.1
    have hC0 : 0 ≤ C := (norm_nonneg (G 0 0)).trans (hC 0 ⟨le_rfl, hT⟩ 0)
    let A := Real.exp (|b| * T)
    have hA : 0 < A := Real.exp_pos _
    refine ⟨⟨T * A * C, fun t ht x => ?_⟩, ?_⟩
    · exact (norm_duhamelD_le b T G hG C hC t ht x).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul ht.2 (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left ht.2 (abs_nonneg b)))
            (Real.exp_pos _).le hT) hC0)
    · apply Metric.uniformContinuousOn_iff.mpr
      intro ε hε
      have hDu : UniformContinuousOn D (Set.Icc 0 T) :=
        isCompact_Icc.uniformContinuousOn_of_continuous hD.continuousOn
      obtain ⟨δt, hδt, htime⟩ := Metric.uniformContinuousOn_iff.mp hDu (ε / 2) (by positivity)
      let η : ℝ := ε / (4 * (T + 1) * A)
      have hη : 0 < η := by dsimp [η]; positivity
      obtain ⟨δx, hδx, hspace⟩ := Metric.uniformContinuousOn_iff.mp hG.2 η hη
      have hsp (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x y : ℝ) (hxy : dist x y < δx) :
          dist (duhamelD b G t x) (duhamelD b G t y) < ε / 2 := by
        have hb (s : ℝ) (hs : s ∈ Set.uIoc 0 t) :
            ‖heatSG b (t - s) (G s) x - heatSG b (t - s) (G s) y‖ ≤ A * η := by
          rw [Set.uIoc_of_le ht.1] at hs
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
          let g : ℝ → E := fun z => G s (z + (x - y)) - G s z
          have hgc : Continuous g :=
            ((isBUCOn_slice hG hsT).2.continuous.comp
              (continuous_id.add continuous_const)).sub (isBUCOn_slice hG hsT).2.continuous
          have hgb (z : ℝ) : ‖g z‖ ≤ η := by
            have heq : dist (s, z + (x - y)) (s, z) = dist x y := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq, Real.dist_eq]
              congr 1
              ring
            have h := hspace (s, z + (x - y)) ⟨hsT, mem_univ _⟩ (s, z)
              ⟨hsT, mem_univ _⟩ (by rw [heq]; exact hxy)
            simpa only [dist_eq_norm, g] using h.le
          have heq : heatSG b (t - s) (G s) x - heatSG b (t - s) (G s) y =
              heatSG b (t - s) g y := by
            have h := congrFun (heatSG_sub b (t - s) (fun z => G s (z + (x - y))) (G s)
              ((isBUCOn_slice hG hsT).2.continuous.comp (continuous_id.add continuous_const))
              (isBUCOn_slice hG hsT).2.continuous
              ⟨C, fun z => hC s hsT (z + (x - y))⟩ ⟨C, hC s hsT⟩) y
            simp only [Pi.sub_apply] at h
            rw [heatSG_comp_add_right, show y + (x - y) = x by ring] at h
            exact h.symm
          rw [heq]
          apply (norm_heatSG_le b (t - s) (by linarith [hs.2]) g hgc η hgb y).trans
          apply mul_le_mul_of_nonneg_right _ hη.le
          apply Real.exp_le_exp.mpr
          calc
            -b * (t - s) ≤ |b| * (t - s) :=
              mul_le_mul_of_nonneg_right (neg_le_abs b) (by linarith [hs.2])
            _ ≤ |b| * T := mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (abs_nonneg b)
        rw [dist_eq_norm, duhamelD, duhamelD,
          ← intervalIntegral.integral_sub
            ((continuousOn_heatSG_backward G hG b t ht x).intervalIntegrable_of_Icc ht.1)
            ((continuousOn_heatSG_backward G hG b t ht y).intervalIntegrable_of_Icc ht.1)]
        calc
          _ ≤ A * η * |t - 0| := intervalIntegral.norm_integral_le_of_norm_le_const hb
          _ ≤ A * η * T := by
            rw [sub_zero, abs_of_nonneg ht.1]
            exact mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ < ε / 2 := by
            dsimp [η]
            field_simp
            nlinarith [mul_pos hε hA]
      refine ⟨min δt δx, lt_min hδt hδx, ?_⟩
      intro p hp q hq hpq
      have hpt : dist p.1 q.1 < δt :=
        (le_max_left _ _).trans_lt (hpq.trans_le (min_le_left δt δx))
      have hpx : dist p.2 q.2 < δx :=
        (le_max_right _ _).trans_lt (hpq.trans_le (min_le_right δt δx))
      have hpoint : dist (duhamelD b G p.1 p.2) (duhamelD b G q.1 p.2) < ε / 2 := by
        rw [← hrep p.1 hp.1 p.2, ← hrep q.1 hq.1 p.2]
        exact (BoundedContinuousFunction.dist_coe_le_dist p.2).trans_lt
          (htime p.1 hp.1 q.1 hq.1 hpt)
      exact (dist_triangle _ (duhamelD b G q.1 p.2) _).trans_lt
        (by linarith [hpoint, hsp q.1 hq.1 p.2 q.2 hpx])
  · have hemp : Set.Icc 0 T = ∅ := Set.Icc_eq_empty_of_lt (lt_of_not_ge hT)
    refine ⟨⟨0, fun t ht => ?_⟩, ?_⟩
    · rw [hemp] at ht
      exact (show False from ht).elim
    · rw [hemp, Set.empty_prod]
      apply Metric.uniformContinuousOn_iff.mpr
      intro ε _
      refine ⟨1, zero_lt_one, ?_⟩
      intro p hp
      exact (show False from hp).elim

/-- Lemma S2.4(d): `∂ₓ𝒟_bG = 𝒟_b(∂ₓG)`. -/
theorem deriv_duhamelD (b T : ℝ) (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G)
    (hd : ∀ s ∈ Set.Icc 0 T, Differentiable ℝ (G s)) (hG' : IsBUCOn T (fun s ↦ deriv (G s)))
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    deriv (duhamelD b G t) = duhamelD b (fun s ↦ deriv (G s)) t := by
  obtain ⟨C, hC⟩ := hG'.1
  have hC0 : 0 ≤ C := (norm_nonneg (deriv (G 0) 0)).trans (hC 0 ⟨le_rfl, ht.1.trans ht.2⟩ 0)
  let F : ℝ → ℝ → ℂ := fun x s => heatSG b (t - s) (G s) x
  let F' : ℝ → ℝ → ℂ := fun x s => heatSG b (t - s) (deriv (G s)) x
  have hi (x : ℝ) : IntervalIntegrable (F x) volume 0 t :=
    (continuousOn_heatSG_backward G hG b t ht x).intervalIntegrable_of_Icc ht.1
  have hi' (x : ℝ) : IntervalIntegrable (F' x) volume 0 t :=
    (continuousOn_heatSG_backward (fun s => deriv (G s)) hG' b t ht x).intervalIntegrable_of_Icc
      ht.1
  have hbound : ∀ᵐ s : ℝ, s ∈ Set.uIoc 0 t → ∀ x ∈ (Set.univ : Set ℝ),
      ‖F' x s‖ ≤ Real.exp (|b| * t) * C := by
    apply Filter.Eventually.of_forall
    intro s hs x _
    rw [Set.uIoc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    apply (norm_heatSG_le b (t - s) (by linarith [hs.2]) (deriv (G s))
      (isBUCOn_slice hG' hsT).2.continuous C (hC s hsT) x).trans
    apply mul_le_mul_of_nonneg_right _ hC0
    apply Real.exp_le_exp.mpr
    calc
      -b * (t - s) ≤ |b| * (t - s) :=
        mul_le_mul_of_nonneg_right (neg_le_abs b) (by linarith [hs.2])
      _ ≤ |b| * t := mul_le_mul_of_nonneg_left (by linarith [hs.1]) (abs_nonneg b)
  have hdiff : ∀ᵐ s : ℝ, s ∈ Set.uIoc 0 t → ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun x => F x s) (F' x s) x := by
    apply Filter.Eventually.of_forall
    intro s hs x _
    rw [Set.uIoc_of_le ht.1] at hs
    have hsT : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hs0 := isBUCOn_slice hG hsT
    have hs1 := isBUCOn_slice hG' hsT
    have h1 : ContDiff ℝ 1 (G s) := contDiff_one_iff_deriv.mpr ⟨hd s hsT, hs1.2.continuous⟩
    have hdf : Differentiable ℝ (heatSG b (t - s) (G s)) := by
      by_cases hr : 0 < t - s
      · obtain ⟨D, hD⟩ := hs0.1
        exact (heatSG_smoothing b (t - s) hr (G s) hs0.2.continuous D hD).1.differentiable
          (by norm_num)
      · have heq : heatSG b (t - s) (G s) = G s := funext fun _ => ite_eq_right hr
        rw [heq]
        exact hd s hsT
    have h := (hdf x).hasDerivAt
    rw [deriv_heatSG b (t - s) (by linarith [hs.2]) (G s) h1 hs0 hs1] at h
    exact h
  funext x
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) Filter.univ_mem
    (Filter.Eventually.of_forall fun x => (intervalIntegrable_iff.mp (hi x)).aestronglyMeasurable)
    (hi x) (intervalIntegrable_iff.mp (hi' x)).aestronglyMeasurable hbound
    intervalIntegrable_const hdiff
  exact h.2.deriv

private theorem convolutionExists_bcf [CompleteSpace E] (a : ℝ → ℝ) (ha : Integrable a)
    (f : ℝ →ᵇ E) (x : ℝ) : ConvolutionExistsAt a f x (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
  ha.smul_bdd ‖f‖ (f.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => f.norm_coe_le_norm (x - y))

private def convolutionBCF [CompleteSpace E] (a : ℝ → ℝ) (ha : Integrable a)
    (f : ℝ →ᵇ E) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (f : ℝ → E))
    ((show BddAbove (Set.range fun x => ‖f x‖) from
      ⟨‖f‖, fun _y ⟨x, hx⟩ => hx ▸ f.norm_coe_le_norm x⟩).continuous_convolution_right_of_integrable
        (ContinuousLinearMap.lsmul ℝ ℝ) ha f.continuous)
    ((∫ y, |a y|) * ‖f‖) (norm_convolution_bounded a ha f ‖f‖ f.norm_coe_le_norm)

private def convolutionBCFCLM [CompleteSpace E] (a : ℝ → ℝ) (ha : Integrable a) :
    (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := convolutionBCF a ha
      map_add' := by
        intro f g
        apply DFunLike.ext
        intro x
        change (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => f y + g y)) x = _
        exact (convolutionExists_bcf a ha f x).distrib_add (convolutionExists_bcf a ha g x)
      map_smul' := by
        intro c f
        apply DFunLike.ext
        intro x
        change (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ] (fun y => c • f y)) x = _
        exact congrFun (convolution_smul (L := ContinuousLinearMap.lsmul ℝ ℝ)
          (μ := (volume : Measure ℝ)) (f := a)
          (g := (f : ℝ → E)) (y := c)) x }
    (∫ y, |a y|) (fun f => (BoundedContinuousFunction.norm_le (by positivity)).mpr
      (norm_convolution_bounded a ha f ‖f‖ f.norm_coe_le_norm))

private theorem integrable_heat_weight (b t : ℝ) (ht : 0 < t) :
    Integrable (fun y => Real.exp (-b * t) * gaussKer t y) := by
  have hg : Integrable (gaussKer t) := by
    by_contra hn
    have hm := (gaussKer_spec t t ht ht).2.1
    rw [integral_undef hn] at hm
    norm_num at hm
  exact hg.const_mul _

private def heatBCFCLM [CompleteSpace E] (b t : ℝ) : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) :=
  if ht : 0 < t then convolutionBCFCLM _ (integrable_heat_weight b t ht)
    else ContinuousLinearMap.id ℝ _

private theorem heatBCFCLM_apply [CompleteSpace E] (b t : ℝ) (f : ℝ →ᵇ E) (x : ℝ) :
    heatBCFCLM b t f x = heatSG b t f x := by
  by_cases ht : 0 < t
  · change (if h : 0 < t then convolutionBCFCLM _ (integrable_heat_weight b t h)
      else ContinuousLinearMap.id ℝ _) f x = _
    rw [dite_eq_left ht, heatSG_eq_convolution b t ht]
    rfl
  · change (if h : 0 < t then convolutionBCFCLM _ (integrable_heat_weight b t h)
      else ContinuousLinearMap.id ℝ _) f x = _
    rw [dite_eq_right ht, heatSG, ite_eq_right ht]
    rfl

/-- Lemma S2.4(a): the splitting identity
`𝒟_bG(s + t) = S_b(t) 𝒟_bG(s) + 𝒟_b[G(s + ·)](t)`. -/
theorem duhamelD_add [CompleteSpace E] (b T : ℝ) (G : ℝ → ℝ → E) (hG : IsBUCOn T G)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t ≤ T) (x : ℝ) :
    duhamelD b G (s + t) x =
      heatSG b t (duhamelD b G s) x + duhamelD b (fun r ↦ G (s + r)) t x := by
  have hsT : s ∈ Set.Icc 0 T := ⟨hs, (le_add_of_nonneg_right ht).trans hst⟩
  have hstT : s + t ∈ Set.Icc 0 T := ⟨add_nonneg hs ht, hst⟩
  obtain ⟨H, hH, hrep⟩ := exists_continuous_heat_family_lift (hstT.1.trans hst) G hG b
  let J : ℝ → ℝ →ᵇ E := fun r => H (s - r, r)
  have hJ : Continuous J := hH.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  let I : ℝ →ᵇ E := ∫ r in (0 : ℝ)..s, J r
  have hIrep (z : ℝ) : I z = duhamelD b G s z := by
    have h := (BoundedContinuousFunction.evalCLM ℝ z).intervalIntegral_comp_comm (μ := volume)
      (hJ.intervalIntegrable 0 s)
    change (∫ r in (0 : ℝ)..s, J r z) = I z at h
    rw [← h, duhamelD]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hs] at hr
    exact hrep (s - r) r (by linarith [hr.2]) ⟨hr.1, hr.2.trans hsT.2⟩ z
  have hcomm : heatSG b t (duhamelD b G s) x =
      ∫ r in (0 : ℝ)..s, heatBCFCLM b t (J r) x := by
    have h := (heatBCFCLM b t).intervalIntegral_comp_comm (μ := volume) (hJ.intervalIntegrable 0 s)
    have he := (BoundedContinuousFunction.evalCLM ℝ x).intervalIntegral_comp_comm (μ := volume)
      (((heatBCFCLM b t).continuous.comp hJ).intervalIntegrable 0 s)
    change (∫ r in (0 : ℝ)..s, heatBCFCLM b t (J r) x) =
      (∫ r in (0 : ℝ)..s, heatBCFCLM b t (J r)) x at he
    rw [h, heatBCFCLM_apply] at he
    have heq : (I : ℝ → E) = duhamelD b G s := funext hIrep
    change (∫ r in (0 : ℝ)..s, heatBCFCLM b t (J r) x) = heatSG b t I x at he
    rw [heq] at he
    exact he.symm
  have hfirst : (∫ r in (0 : ℝ)..s, heatSG b (s + t - r) (G r) x) =
      heatSG b t (duhamelD b G s) x := by
    rw [hcomm]
    apply intervalIntegral.integral_congr
    intro r hr
    rw [Set.uIcc_of_le hs] at hr
    have hrT : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans hsT.2⟩
    change heatSG b (s + t - r) (G r) x = heatBCFCLM b t (J r) x
    rw [heatBCFCLM_apply]
    have heq : (J r : ℝ → E) = heatSG b (s - r) (G r) :=
      funext fun z => hrep (s - r) r (by linarith [hr.2]) hrT z
    rw [heq, ← heatSG_add b (s - r) t (by linarith [hr.2]) ht (G r)
      (isBUCOn_slice hG hrT).2.continuous (isBUCOn_slice hG hrT).1]
    rw [show t + (s - r) = s + t - r by ring]
  have hcont := continuousOn_heatSG_backward G hG b (s + t) hstT x
  have hi0s := (hcont.mono (show Set.Icc 0 s ⊆ Set.Icc 0 (s + t) from
    fun r hr => ⟨hr.1, hr.2.trans (le_add_of_nonneg_right ht)⟩)).intervalIntegrable_of_Icc
      (μ := volume) hs
  have his := (hcont.mono (show Set.Icc s (s + t) ⊆ Set.Icc 0 (s + t) from
    fun r hr => ⟨hs.trans hr.1, hr.2⟩)).intervalIntegrable_of_Icc
      (μ := volume) (le_add_of_nonneg_right ht)
  rw [duhamelD, ← intervalIntegral.integral_add_adjacent_intervals hi0s his, hfirst]
  congr 1
  rw [duhamelD]
  have h := intervalIntegral.integral_comp_add_left
    (fun r => heatSG b (s + t - r) (G r) x) (a := 0) (b := t) s
  rw [add_zero] at h
  rw [← h]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  rw [show s + t - (s + r) = t - r by ring]

/-- Lemma S2.4(c): commutation with mollification and translations; periodicity. -/
theorem mollify_duhamelD [CompleteSpace E] (b T ε : ℝ) (hε : 0 < ε)
    (G : ℝ → ℝ → E) (hG : IsBUCOn T G) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
    mollify ε (duhamelD b G t) = duhamelD b (fun s ↦ mollify ε (G s)) t := by
  obtain ⟨H, hH, hrep⟩ := exists_continuous_heat_family_lift (ht.1.trans ht.2) G hG b
  let J : ℝ → ℝ →ᵇ E := fun s => H (t - s, s)
  have hJ : Continuous J := hH.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  let I : ℝ →ᵇ E := ∫ s in (0 : ℝ)..t, J s
  let L : (ℝ →ᵇ E) →L[ℝ] (ℝ →ᵇ E) := convolutionBCFCLM (molKer ε)
    ((contDiff_molKer ε 0).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_molKer ε hε))
  have hIrep (z : ℝ) : I z = duhamelD b G t z := by
    have h := (BoundedContinuousFunction.evalCLM ℝ z).intervalIntegral_comp_comm (μ := volume)
      (hJ.intervalIntegrable 0 t)
    change (∫ s in (0 : ℝ)..t, J s z) = I z at h
    rw [← h, duhamelD]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact hrep (t - s) s (by linarith [hs.2]) ⟨hs.1, hs.2.trans ht.2⟩ z
  have hc := L.intervalIntegral_comp_comm (μ := volume) (hJ.intervalIntegrable 0 t)
  funext x
  have he := (BoundedContinuousFunction.evalCLM ℝ x).intervalIntegral_comp_comm (μ := volume)
    ((L.continuous.comp hJ).intervalIntegrable 0 t)
  change (∫ s in (0 : ℝ)..t, L (J s) x) = (∫ s in (0 : ℝ)..t, L (J s)) x at he
  rw [hc] at he
  change (∫ s in (0 : ℝ)..t, L (J s) x) = L I x at he
  have hIeq : (I : ℝ → E) = duhamelD b G t := funext hIrep
  change (∫ s in (0 : ℝ)..t, L (J s) x) = mollify ε I x at he
  rw [hIeq] at he
  rw [← he, duhamelD]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have heq : (J s : ℝ → E) = heatSG b (t - s) (G s) :=
    funext fun z => hrep (t - s) s (by linarith [hs.2]) hsT z
  change mollify ε (J s) x = _
  rw [heq, heatSG_mollify b (t - s) ε hε (G s)
    (isBUCOn_slice hG hsT).2.continuous (isBUCOn_slice hG hsT).1]

private theorem norm_coeff_bcf_le (M : ℝ) (k : ℤ) (f : ℝ →ᵇ ℂ) :
    ‖Periodic.coeff M k f‖ ≤ (‖Periodic.modeB M k‖ * |2 * Real.pi * M|) * ‖f‖ := by
  unfold Periodic.coeff
  calc
    ‖∫ x in (0 : ℝ)..2 * Real.pi * M, f x * starRingEnd ℂ (Periodic.mode M k x)‖ ≤
        (‖f‖ * ‖Periodic.modeB M k‖) * |2 * Real.pi * M - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro x _
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul (f.norm_coe_le_norm x)
        ((Periodic.modeB M k).norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by rw [sub_zero]; ring

private def coeffBCFCLM (M : ℝ) (k : ℤ) : (ℝ →ᵇ ℂ) →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => Periodic.coeff M k f
      map_add' := by
        intro f g
        exact Periodic.coeff_add M k f g f.continuous g.continuous
      map_smul' := by
        intro c f
        have heq : c • (f : ℝ → ℂ) = (c : ℂ) • (f : ℝ → ℂ) := by
          funext x
          simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
        change Periodic.coeff M k (c • f) = c • Periodic.coeff M k f
        rw [heq, Periodic.coeff_const_smul, Complex.real_smul] }
    (‖Periodic.modeB M k‖ * |2 * Real.pi * M|) (norm_coeff_bcf_le M k)

/-- Lemma S2.4 with Lemma S2.3(b) ([R5](ii), write-up S9.2(b)): the Fourier coefficients of the
Duhamel term, `𝒟₁G(t)^(n) = ∫_0^t e^{-λ_n(t-s)} G(s)^(n) ds` for periodic slices. -/
theorem coeff_duhamelD (M T t : ℝ) (hM : 0 < M) (ht : t ∈ Set.Icc 0 T) (G : ℝ → ℝ → ℂ)
    (hG : IsBUCOn T G) (hGp : ∀ s ∈ Set.Icc 0 T, Function.Periodic (G s) (2 * Real.pi * M))
    (k : ℤ) :
    Periodic.coeff M k (duhamelD 1 G t) =
      ∫ s in (0 : ℝ)..t, (Real.exp (-(t - s) * jp (k / M) ^ 2) : ℂ) *
        Periodic.coeff M k (G s) := by
  obtain ⟨H, hH, hrep⟩ := exists_continuous_heat_family_lift (ht.1.trans ht.2) G hG 1
  let J : ℝ → ℝ →ᵇ ℂ := fun s => H (t - s, s)
  have hJ : Continuous J := hH.comp ((continuous_const.sub continuous_id).prodMk continuous_id)
  let I : ℝ →ᵇ ℂ := ∫ s in (0 : ℝ)..t, J s
  have hIrep (z : ℝ) : I z = duhamelD 1 G t z := by
    have h := (BoundedContinuousFunction.evalCLM ℝ z).intervalIntegral_comp_comm (μ := volume)
      (hJ.intervalIntegrable 0 t)
    change (∫ s in (0 : ℝ)..t, J s z) = I z at h
    rw [← h, duhamelD]
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le ht.1] at hs
    exact hrep (t - s) s (by linarith [hs.2]) ⟨hs.1, hs.2.trans ht.2⟩ z
  have hc := (coeffBCFCLM M k).intervalIntegral_comp_comm (μ := volume)
    (hJ.intervalIntegrable 0 t)
  change (∫ s in (0 : ℝ)..t, Periodic.coeff M k (J s)) = Periodic.coeff M k I at hc
  have hIeq : (I : ℝ → ℂ) = duhamelD 1 G t := funext hIrep
  rw [hIeq] at hc
  rw [← hc]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [Set.uIcc_of_le ht.1] at hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have heq : (J s : ℝ → ℂ) = heatSG 1 (t - s) (G s) :=
    funext fun z => hrep (t - s) s (by linarith [hs.2]) hsT z
  change Periodic.coeff M k (J s) = _
  rw [heq]
  exact coeff_heatSG M (t - s) hM (by linarith [hs.2]) (G s)
    (isBUCOn_slice hG hsT).2.continuous (hGp s hsT) k

end InfiniteVolume.Stochastic
