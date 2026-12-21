module

public import InfiniteVolume.Stochastic.RandomPDE
public import InfiniteVolume.Stochastic.MaxPrinciple

import InfiniteVolume.Stochastic.Duhamel
import InfiniteVolume.Stochastic.ClassicalRegularity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Interior bounds independent of the initial datum

Proposition S5.2 and Corollary S5.3 of `docs/notes/stochastic-heat-langevin.md`, using spatial
mollification and the local barrier (Deviation 20 in `docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- `C_p = max(4, (B_{1,p}(2^{α_p} + 1) + 1)^{1/2})`, `α_p = 2/(p-1)` (Prop. S5.2). -/
def barrierCp (p : ℝ) : ℝ := max 4 ((barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) + 1) ^ (1 / 2 : ℝ))

private theorem bucOn_congr {T : ℝ} {F G : ℝ → ℝ → ℂ} (hF : IsBUCOn T F)
    (he : ∀ t ∈ Icc 0 T, ∀ x, F t x = G t x) : IsBUCOn T G := by
  rcases hF with ⟨⟨C, hC⟩, hUC⟩
  refine ⟨⟨C, fun t ht x => ?_⟩, hUC.congr fun q hq => he q.1 hq.1 q.2⟩
  rw [← he t ht x]
  exact hC t ht x

private theorem bucOn_add {T : ℝ} {F G : ℝ → ℝ → ℂ}
    (hF : IsBUCOn T F) (hG : IsBUCOn T G) : IsBUCOn T (fun t x => F t x + G t x) := by
  rcases hF.1 with ⟨C, hC⟩
  rcases hG.1 with ⟨D, hD⟩
  refine ⟨⟨C + D, fun t ht x => (norm_add_le _ _).trans
    (add_le_add (hC t ht x) (hD t ht x))⟩, ?_⟩
  rw [uniformContinuousOn_iff_restrict]
  exact (uniformContinuousOn_iff_restrict.mp hF.2).add
    (uniformContinuousOn_iff_restrict.mp hG.2)

private theorem bucOn_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {u : ℝ → ℝ → E}
    (hu : IsBUCOn T u) (L : E →L[ℝ] F) : IsBUCOn T (fun t x => L (u t x)) := by
  rcases hu.1 with ⟨C, hC⟩
  refine ⟨⟨‖L‖ * C, fun t ht x => (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hC t ht x) (norm_nonneg _))⟩, ?_⟩
  rw [uniformContinuousOn_iff_restrict]
  exact L.uniformContinuous.comp (uniformContinuousOn_iff_restrict.mp hu.2)

private theorem mollified_initial_regularity (ε : ℝ) (hε : 0 < ε)
    (f : ℝ → ℂ) (hf : IsBUC f) : IsC2BUC (mollify ε f) := by
  refine ⟨(contDiff_mollify ε hε f hf 2).1, ?_, ?_, (contDiff_mollify ε hε f hf 2).2⟩
  · simpa only [iteratedDeriv_zero] using (contDiff_mollify ε hε f hf 0).2
  · simpa only [iteratedDeriv_one] using (contDiff_mollify ε hε f hf 1).2

private theorem forcing_slice_buc {T : ℝ} {G : ℝ → ℝ → ℂ} (hG : IsBUCOn T G)
    {s : ℝ} (hs : s ∈ Icc 0 T) : IsBUC (G s) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hG.1
    exact ⟨C, hC s hs⟩
  · apply uniformContinuousOn_univ.mp
    exact hG.2.comp (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
      (fun _ _ => ⟨hs, mem_univ _⟩)

private theorem continuousOn_heatSG_forcing_kato (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G) (x : ℝ) :
    ContinuousOn (fun s => heatSG b (t - s) (G s) x) (Icc 0 t) := by
  intro s₀ hs₀
  have hs₀T : s₀ ∈ Icc 0 T := ⟨hs₀.1, hs₀.2.trans ht.2⟩
  have hfix : ContinuousOn (fun s => heatSG b (t - s) (G s₀) x) (Icc 0 t) := by
    exact ((forcing_slice_buc hG hs₀T).isBUCOn_heatSG b T).2.continuousOn.comp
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
  have hslice := forcing_slice_buc hG hsT
  have hslice₀ := forcing_slice_buc hG hs₀T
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

private theorem isBUCOn_kernel_integral (T : ℝ) (hT : 0 ≤ T)
    (K : ℝ → ℝ) (hK : Continuous K) (hKc : HasCompactSupport K)
    (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G) :
    IsBUCOn T (fun t x => ∫ y, K y • G t (x - y)) := by
  obtain ⟨C, hC⟩ := hG.1
  have hCpos : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, hT⟩ 0)
  have hKi : Integrable K := hK.integrable_of_hasCompactSupport hKc
  let J := ∫ y, ‖K y‖
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  have hint (t x : ℝ) (ht : t ∈ Icc 0 T) : Integrable (fun y => K y • G t (x - y)) := by
    have hcont : Continuous (fun y => K y • G t (x - y)) :=
      hK.smul ((forcing_slice_buc hG ht).2.continuous.comp (by fun_prop))
    apply (hKi.norm.mul_const C).mono' hcont.aestronglyMeasurable
    filter_upwards with y
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC t ht (x - y)) (norm_nonneg _)
  refine ⟨⟨J * C, fun t ht x => ?_⟩, ?_⟩
  · calc
      ‖∫ y, K y • G t (x - y)‖ ≤ ∫ y, ‖K y‖ * C :=
        norm_integral_le_of_norm_le (hKi.norm.mul_const C) (ae_of_all _ fun y => by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (hC t ht (x - y)) (norm_nonneg _))
      _ = J * C := integral_mul_const C _
  · rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    have hεJ : 0 < ε / (J + 1) := div_pos hε (by linarith)
    obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp hG.2 (ε / (J + 1)) hεJ
    refine ⟨δ, hδ, ?_⟩
    intro p hp q hq hpq
    have hdiff (y : ℝ) : ‖G p.1 (p.2 - y) - G q.1 (q.2 - y)‖ ≤ ε / (J + 1) := by
      have hh := hUC (p.1, p.2 - y) ⟨hp.1, mem_univ _⟩
        (q.1, q.2 - y) ⟨hq.1, mem_univ _⟩ (by
          simpa only [Prod.dist_eq, dist_sub_right] using hpq)
      rw [dist_eq_norm] at hh
      exact hh.le
    rw [dist_eq_norm, ← integral_sub (hint p.1 p.2 hp.1) (hint q.1 q.2 hq.1)]
    have hnorm : ∀ y, ‖K y • G p.1 (p.2 - y) - K y • G q.1 (q.2 - y)‖ ≤
        ‖K y‖ * (ε / (J + 1)) := by
      intro y
      rw [← smul_sub, norm_smul]
      exact mul_le_mul_of_nonneg_left (hdiff y) (norm_nonneg _)
    calc
      _ ≤ ∫ y, ‖K y‖ * (ε / (J + 1)) :=
        norm_integral_le_of_norm_le (hKi.norm.mul_const _) (ae_of_all _ hnorm)
      _ = J * (ε / (J + 1)) := integral_mul_const _ _
      _ < ε := by
        rw [← mul_div_assoc]
        apply (div_lt_iff₀ (by linarith : 0 < J + 1)).mpr
        nlinarith

private theorem mollifier_kernel_regularity (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ 3 (molKer ε) ∧ HasCompactSupport (molKer ε) := by
  refine ⟨?_, ?_⟩
  · exact contDiff_const.mul (molBump.contDiff_normed.comp (contDiff_id.div_const ε))
  · have hh := molBump.hasCompactSupport_normed (μ := volume)
    have hs := hh.comp_smul (c := ε⁻¹) (inv_ne_zero hε.ne')
    have hm := hs.mul_left (f := fun _ : ℝ => ε⁻¹)
    change HasCompactSupport (fun y : ℝ => ε⁻¹ * molBump.normed volume (y / ε))
    simpa only [Pi.mul_def, smul_eq_mul, div_eq_inv_mul] using hm

private theorem mollified_forcing_regularity (ε T : ℝ) (hε : 0 < ε) (hT : 0 ≤ T)
    (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G) :
    IsC2BUCOn T (fun s => mollify ε (G s)) := by
  let K := molKer ε
  let L : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ
  obtain ⟨hK, hKc⟩ := mollifier_kernel_regularity ε hε
  have hK₁ : ContDiff ℝ 2 (deriv K) := hK.deriv'
  have hK₂ : ContDiff ℝ 1 (deriv (deriv K)) := hK₁.deriv'
  have hd₀ (s : ℝ) (hs : s ∈ Icc 0 T) :
      deriv (mollify ε (G s)) = fun x => ∫ y, deriv K y • G s (x - y) := by
    funext x
    exact (hKc.hasDerivAt_convolution_left L (hK.of_le (by norm_num))
      (forcing_slice_buc hG hs).2.continuous.locallyIntegrable x).deriv
  have hd₁ (s : ℝ) (hs : s ∈ Icc 0 T) :
      iteratedDeriv 2 (mollify ε (G s)) = fun x => ∫ y, deriv (deriv K) y • G s (x - y) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd₀ s hs]
    funext x
    exact (hKc.deriv.hasDerivAt_convolution_left L (hK₁.of_le (by norm_num))
      (forcing_slice_buc hG hs).2.continuous.locallyIntegrable x).deriv
  refine ⟨fun s hs => (contDiff_mollify ε hε (G s) (forcing_slice_buc hG hs) 2).1,
    isBUCOn_kernel_integral T hT K hK.continuous hKc G hG, ?_, ?_⟩
  · rcases isBUCOn_kernel_integral T hT (deriv K) hK₁.continuous hKc.deriv G hG with
      ⟨⟨C, hC⟩, hUC⟩
    refine ⟨⟨C, fun s hs x => ?_⟩, ?_⟩
    · change ‖deriv (mollify ε (G s)) x‖ ≤ C
      rw [hd₀ s hs]
      exact hC s hs x
    · exact hUC.congr fun q hq => (congrFun (hd₀ q.1 hq.1) q.2).symm
  · rcases isBUCOn_kernel_integral T hT (deriv (deriv K)) hK₂.continuous hKc.deriv.deriv G hG with
      ⟨⟨C, hC⟩, hUC⟩
    refine ⟨⟨C, fun s hs x => ?_⟩, ?_⟩
    · change ‖iteratedDeriv 2 (mollify ε (G s)) x‖ ≤ C
      rw [hd₁ s hs]
      exact hC s hs x
    · exact hUC.congr fun q hq => (congrFun (hd₁ q.1 hq.1) q.2).symm

private theorem norm_sq_second_deriv (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    iteratedDeriv 2 (fun y => ‖f y‖ ^ 2) x = 2 * ‖deriv f x‖ ^ 2 +
      2 * inner ℝ (f x) (iteratedDeriv 2 f x) := by
  have hd (y : ℝ) := (hf.differentiable (by norm_num) y).hasDerivAt
  have hdd (y : ℝ) := (hf.differentiable_deriv_two y).hasDerivAt
  have he : deriv (fun y => ‖f y‖ ^ 2) = fun y => 2 * inner ℝ (f y) (deriv f y) := by
    funext y
    exact (hd y).norm_sq.deriv
  have hi := ((hd x).inner ℝ (hdd x)).const_mul (2 : ℝ)
  rw [iteratedDeriv_succ, iteratedDeriv_one, he, hi.deriv,
    iteratedDeriv_succ, iteratedDeriv_one, real_inner_self_eq_norm_sq]
  ring

private theorem bucOn_sub {T : ℝ} {F G : ℝ → ℝ → ℂ}
    (hF : IsBUCOn T F) (hG : IsBUCOn T G) : IsBUCOn T (fun t x => F t x - G t x) := by
  apply bucOn_congr (bucOn_add hF (bucOn_clm hG (-ContinuousLinearMap.id ℝ ℂ)))
  intro t _ x
  simp only [neg_apply, ContinuousLinearMap.id_apply, sub_eq_add_neg]

private theorem duhamelD_sub_kato (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (F G : ℝ → ℝ → ℂ) (hF : IsBUCOn T F) (hG : IsBUCOn T G) (x : ℝ) :
    duhamelD b (fun s y => F s y - G s y) t x = duhamelD b F t x - duhamelD b G t x := by
  have hi (H : ℝ → ℝ → ℂ) (hH : IsBUCOn T H) :
      IntervalIntegrable (fun s => heatSG b (t - s) (H s) x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_heatSG_forcing_kato b T t ht H hH x
  unfold duhamelD
  rw [← intervalIntegral.integral_sub (hi F hF) (hi G hG)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hFs := forcing_slice_buc hF hsT
  have hGs := forcing_slice_buc hG hsT
  have he := congrFun (heatSG_sub b (t - s) (F s) (G s)
    hFs.2.continuous hGs.2.continuous hFs.1 hGs.1) x
  simpa only [Pi.sub_def] using he

private theorem uniform_error_le {ι X E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {S : Set X} {F : ι → X → E} {f : X → E}
    (h : TendstoUniformlyOn F f l S) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∀ x ∈ S, ‖F i x - f x‖ ≤ δ := by
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h δ hδ] with i hi x hx
  have hh := hi x hx
  rw [dist_eq_norm, norm_sub_rev] at hh
  exact hh.le

private theorem mollify_uniform (T : ℝ) (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G) :
    TendstoUniformlyOn (fun ε (q : ℝ × ℝ) => mollify ε (G q.1) q.2)
      (fun q => G q.1 q.2) (𝓝[>] (0 : ℝ)) (Icc 0 T ×ˢ univ) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hh := (tendsto_mollify T G hG).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hδ)))
  filter_upwards [hh] with ε hε q hq
  have hle : ‖mollify ε (G q.1) q.2 - G q.1 q.2‖ₑ ≤ ENNReal.ofReal (δ / 2) :=
    (le_iSup_of_le q (le_iSup_of_le
      (f := fun _ : q ∈ Icc 0 T ×ˢ (univ : Set ℝ) =>
        ‖mollify ε (G q.1) q.2 - G q.1 q.2‖ₑ) hq le_rfl)).trans hε.le
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  simp only [enorm_eq_nnnorm, ENNReal.coe_toReal, ENNReal.toReal_ofReal (half_pos hδ).le,
    coe_nnnorm] at hreal
  rw [dist_eq_norm, norm_sub_rev]
  exact hreal.trans_lt (half_lt_self hδ)

private theorem uniform_comp_bounded {ι X E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [PseudoMetricSpace F] {l : Filter ι} {S : Set X} {u : ι → X → E} {v : X → E}
    (hu : TendstoUniformlyOn u v l S) (C : ℝ) (hC : ∀ x ∈ S, ‖v x‖ ≤ C)
    (g : E → F) (hg : Continuous g) :
    TendstoUniformlyOn (fun i x => g (u i x)) (fun x => g (v x)) l S := by
  let R := max C 0 + 1
  have hev : ∀ᶠ i in l, ∀ x ∈ S, u i x ∈ Metric.closedBall 0 R := by
    filter_upwards [uniform_error_le hu zero_lt_one] with i hi x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hh := norm_le_norm_add_norm_sub (v x) (u i x)
    rw [norm_sub_rev] at hh
    dsimp only [R]
    linarith [hi x hx, hC x hx, le_max_left C 0]
  have hv : ∀ x ∈ S, v x ∈ Metric.closedBall 0 R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC x hx).trans (by dsimp only [R]; linarith [le_max_left C 0])
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually hev hv
    ((isCompact_closedBall (0 : E) R).uniformContinuousOn_of_continuous hg.continuousOn) hu

private theorem heatSG_uniform_limit {ι : Type*} {l : Filter ι} (b T : ℝ)
    (F : ι → ℝ → ℂ) (f : ℝ → ℂ) (hF : ∀ᶠ i in l, IsBUC (F i)) (hf : IsBUC f)
    (hlim : TendstoUniformlyOn F f l univ) :
    TendstoUniformlyOn (fun i (q : ℝ × ℝ) => heatSG b q.1 (F i) q.2)
      (fun q => heatSG b q.1 f q.2) l (Icc 0 T ×ˢ univ) := by
  let K := Real.exp (|b| * T)
  have hK : 0 < K := Real.exp_pos _
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let ρ := δ / (K + 1)
  have hρ : 0 < ρ := div_pos hδ (by linarith)
  filter_upwards [hF, uniform_error_le hlim hρ] with i hi herr q hq
  have hdiff : IsBUC (F i - f) := by
    refine ⟨⟨ρ, fun y => herr y (mem_univ y)⟩, hi.2.sub hf.2⟩
  have he := congrFun (heatSG_sub b q.1 (F i) f hi.2.continuous hf.2.continuous hi.1 hf.1) q.2
  simp only [Pi.sub_apply] at he
  have hnorm := norm_heatSG_le b q.1 hq.1.1 (F i - f) hdiff.2.continuous ρ
    (fun y => herr y (mem_univ y)) q.2
  have hExp : Real.exp (-b * q.1) ≤ K := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (neg_le_abs b) hq.1.1).trans
      (mul_le_mul_of_nonneg_left hq.1.2 (abs_nonneg b))
  rw [dist_eq_norm, norm_sub_rev, ← he]
  calc
    _ ≤ Real.exp (-b * q.1) * ρ := hnorm
    _ ≤ K * ρ := mul_le_mul_of_nonneg_right hExp hρ.le
    _ < δ := by
      dsimp only [ρ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by linarith : 0 < K + 1)).mpr
      nlinarith

private theorem duhamelD_uniform_limit {ι : Type*} {l : Filter ι} (b T : ℝ) (hT : 0 ≤ T)
    (F : ι → ℝ → ℝ → ℂ) (f : ℝ → ℝ → ℂ)
    (hF : ∀ᶠ i in l, IsBUCOn T (F i)) (hf : IsBUCOn T f)
    (hlim : TendstoUniformlyOn (fun i (q : ℝ × ℝ) => F i q.1 q.2)
      (fun q => f q.1 q.2) l (Icc 0 T ×ˢ univ)) :
    TendstoUniformlyOn (fun i (q : ℝ × ℝ) => duhamelD b (F i) q.1 q.2)
      (fun q => duhamelD b f q.1 q.2) l (Icc 0 T ×ˢ univ) := by
  let K := T * Real.exp (|b| * T)
  have hK : 0 ≤ K := mul_nonneg hT (Real.exp_pos _).le
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  let ρ := δ / (K + 1)
  have hρ : 0 < ρ := div_pos hδ (by linarith)
  filter_upwards [hF, uniform_error_le hlim hρ] with i hi herr q hq
  have hdiff := bucOn_sub hi hf
  have he := duhamelD_sub_kato b T q.1 hq.1 (F i) f hi hf q.2
  have hnorm := norm_duhamelD_le b T (fun s y => F i s y - f s y) hdiff ρ
    (fun s hs y => herr (s, y) ⟨hs, mem_univ y⟩) q.1 hq.1 q.2
  have hfactor : q.1 * Real.exp (|b| * q.1) ≤ K := by
    exact mul_le_mul hq.1.2
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hq.1.2 (abs_nonneg b)))
      (Real.exp_pos _).le hT
  rw [dist_eq_norm, norm_sub_rev, ← he]
  calc
    _ ≤ q.1 * Real.exp (|b| * q.1) * ρ := hnorm
    _ ≤ K * ρ := mul_le_mul_of_nonneg_right hfactor hρ.le
    _ < δ := by
      dsimp only [ρ]
      rw [← mul_div_assoc]
      apply (div_lt_iff₀ (by linarith : 0 < K + 1)).mpr
      nlinarith

private theorem bucOn_const_time (f : ℝ → ℂ) (hf : IsBUC f) (T : ℝ) :
    IsBUCOn T (fun _ => f) :=
  ⟨by rcases hf.1 with ⟨C, hC⟩; exact ⟨C, fun _ _ => hC⟩,
    (hf.2.comp uniformContinuous_snd).uniformContinuousOn⟩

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

private theorem smooth_interior (p M η : ℝ) (hp : 1 < p) (hη : 0 ≤ η)
    (f : ℝ → ℂ) (hf : IsC2BUC f) (G : ℝ → ℝ → ℂ) (hG : IsC2BUCOn 1 G)
    (z : ℝ → ℝ → ℂ) (hM : 0 ≤ M)
    (hzb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-2 : ℝ) 2, ‖z t x‖ ≤ M)
    (herr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-2 : ℝ) 2,
      2 * ‖heatSG 1 t f x + duhamelD 1 G t x‖ *
        ‖G t x + nlsNonlin p (heatSG 1 t f x + duhamelD 1 G t x + z t x)‖ ≤ η) :
    ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1,
      ‖heatSG 1 t f x + duhamelD 1 G t x‖ ^ 2 ≤
        barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) +
          ((2 ^ (p + 1) * M ^ (p + 1) + η) / (2 : ℝ) ^ (-p)) ^
            (1 / ((p + 1) / 2)) + 1 := by
  let r : ℝ → ℝ → ℂ := fun t x => heatSG 1 t f x + duhamelD 1 G t x
  let χ : ℝ → ℝ → ℝ := fun t x => ‖r t x‖ ^ 2
  have hr := classical_regularity 1 1 zero_lt_one f hf G hG
  have hχc : ContinuousOn (fun q : ℝ × ℝ => χ q.1 q.2)
      (Icc 0 1 ×ˢ Icc (-2) 2) :=
    (hr.1.2.1.2.continuousOn.norm.pow 2).mono (prod_mono_right (subset_univ _))
  have hx (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) : ContDiff ℝ 2 (χ t) :=
    (hr.1.1 t ⟨ht.1.le, ht.2⟩).norm_sq ℂ
  have hd (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x : ℝ) (_hx : x ∈ Ioo (-2 : ℝ) 2) :
      ∃ d, HasDerivWithinAt (fun s => χ s x) d (Iic t) t ∧
        d - iteratedDeriv 2 (χ t) x ≤
          -(2 : ℝ) ^ (-p) * χ t x ^ ((p + 1) / 2) +
            (2 ^ (p + 1) * M ^ (p + 1) + η) := by
    have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
    have hloc : Icc (0 : ℝ) 1 ∈ 𝓝[Iic t] t := by
      apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      exact ⟨Ioi 0, Ioi_mem_nhds ht.1, fun s hs => ⟨hs.1.le, hs.2.trans ht.2⟩⟩
    have hdr := (hr.2 t htI x).mono_of_mem_nhdsWithin hloc
    refine ⟨_, hdr.norm_sq, ?_⟩
    rw [norm_sq_second_deriv _ (hr.1.1 t htI)]
    change 2 * inner ℝ (r t x) (iteratedDeriv 2 (r t) x - (1 : ℂ) * r t x + G t x) -
      (2 * ‖deriv (r t) x‖ ^ 2 + 2 * inner ℝ (r t x) (iteratedDeriv 2 (r t) x)) ≤ _
    rw [one_mul, inner_add_right, inner_sub_right, real_inner_self_eq_norm_sq]
    have hpow : χ t x ^ ((p + 1) / 2) = ‖r t x‖ ^ (p + 1) := by
      dsimp only [χ]
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]
      congr 1
      ring
    have hnl := nlsNonlin_dissipative p hp (r t x) (z t x)
    have hip : inner ℝ (r t x) (nlsNonlin p (r t x + z t x)) =
        (starRingEnd ℂ (r t x) * nlsNonlin p (r t x + z t x)).re := by
      rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm]
      rfl
    rw [← hip] at hnl
    have he := herr t htI x ⟨_hx.1.le, _hx.2.le⟩
    have hi := real_inner_le_norm (r t x) (G t x + nlsNonlin p (r t x + z t x))
    rw [inner_add_right] at hi
    have hzpow : ‖z t x‖ ^ (p + 1) ≤ M ^ (p + 1) :=
      Real.rpow_le_rpow (norm_nonneg _) (hzb t htI x ⟨_hx.1.le, _hx.2.le⟩) (by linarith)
    have hh := mul_le_mul_of_nonneg_left hzpow (show 0 ≤ (2 : ℝ) ^ (p + 1) by positivity)
    rw [hpow]
    nlinarith [sq_nonneg ‖r t x‖, sq_nonneg ‖deriv (r t) x‖]
  exact local_barrier ((p + 1) / 2) ((2 : ℝ) ^ (-p))
    (2 ^ (p + 1) * M ^ (p + 1) + η) (by linarith) (by positivity) (by positivity) χ hχc
    (fun _ _ _ _ => sq_nonneg _) hx hd

private def smoothApprox (f : ℝ → ℝ → ℂ) (H : ℝ → ℝ → ℝ → ℂ)
    (ε t x : ℝ) : ℂ := heatSG 1 t (f ε) x + duhamelD 1 (H ε) t x

private theorem fixed_error_interior (p M : ℝ) (hp : 1 < p) (hM : 0 ≤ M)
    (f : ℝ → ℝ → ℂ) (H : ℝ → ℝ → ℝ → ℂ) (v z : ℝ → ℝ → ℂ)
    (hf : ∀ ε, 0 < ε → IsC2BUC (f ε))
    (hH : ∀ ε, 0 < ε → IsC2BUCOn 1 (H ε)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, ‖v s y‖ ≤ C)
    (hzb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-2 : ℝ) 2, ‖z t x‖ ≤ M)
    (hRLim : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) => smoothApprox f H ε q.1 q.2)
      (fun q => v q.1 q.2) (𝓝[>] (0 : ℝ)) (Icc 0 1 ×ˢ univ))
    (hErr : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) =>
      H ε q.1 q.2 + nlsNonlin p (smoothApprox f H ε q.1 q.2 + z q.1 q.2))
      (fun _ => (0 : ℂ)) (𝓝[>] (0 : ℝ)) (Icc 0 1 ×ˢ univ))
    (η : ℝ) (hη : 0 < η) (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖v t x‖ ^ 2 ≤ barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) +
      ((2 ^ (p + 1) * M ^ (p + 1) + η) / (2 : ℝ) ^ (-p)) ^ (1 / ((p + 1) / 2)) + 1 := by
  let R := smoothApprox f H
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hRbound : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, ‖R ε s y‖ ≤ C + 1 := by
    filter_upwards [uniform_error_le hRLim zero_lt_one] with ε he s hs y
    have hh := norm_le_norm_add_norm_sub (v s y) (R ε s y)
    rw [norm_sub_rev] at hh
    linarith [he (s, y) ⟨hs, mem_univ y⟩, hC s hs y]
  let δ := η / (2 * (C + 1))
  have hδ : 0 < δ := div_pos hη (by positivity)
  have hevent : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖R ε t x‖ ^ 2 ≤
      barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) +
        ((2 ^ (p + 1) * M ^ (p + 1) + η) / (2 : ℝ) ^ (-p)) ^ (1 / ((p + 1) / 2)) + 1 := by
    filter_upwards [hpos, hRbound, uniform_error_le hErr hδ] with ε hε hb he
    apply smooth_interior p M η hp hη.le (f ε) (hf ε hε) (H ε) (hH ε hε) z hM hzb _ t ht x hx
    intro s hs y _
    have hdiff := he (s, y) ⟨hs, mem_univ y⟩
    rw [sub_zero] at hdiff
    have hh := mul_le_mul (hb s hs y) hdiff (norm_nonneg _)
      (show 0 ≤ C + 1 by positivity)
    have hcancel : 2 * (C + 1) * δ = η := by dsimp only [δ]; field_simp
    change 2 * ‖R ε s y‖ * ‖H ε s y + nlsNonlin p (R ε s y + z s y)‖ ≤ η
    calc
      _ = 2 * (‖R ε s y‖ * ‖H ε s y + nlsNonlin p (R ε s y + z s y)‖) := by ring
      _ ≤ 2 * ((C + 1) * δ) := mul_le_mul_of_nonneg_left hh (by norm_num)
      _ = η := by linarith only [hcancel]
  have htx : (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨⟨by linarith only [ht.1], ht.2⟩, mem_univ x⟩
  have hleft : Tendsto (fun ε => ‖smoothApprox f H ε t x‖ ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (‖v t x‖ ^ 2)) := (hRLim.tendsto_at htx).norm.pow 2
  exact le_of_tendsto hleft hevent

private theorem smooth_limit_interior (p M : ℝ) (hp : 1 < p) (hM : 0 ≤ M)
    (f : ℝ → ℝ → ℂ) (H : ℝ → ℝ → ℝ → ℂ) (v z : ℝ → ℝ → ℂ)
    (hf : ∀ ε, 0 < ε → IsC2BUC (f ε))
    (hH : ∀ ε, 0 < ε → IsC2BUCOn 1 (H ε)) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y, ‖v s y‖ ≤ C)
    (hzb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-2 : ℝ) 2, ‖z t x‖ ≤ M)
    (hRLim : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) => smoothApprox f H ε q.1 q.2)
      (fun q => v q.1 q.2) (𝓝[>] (0 : ℝ)) (Icc 0 1 ×ˢ univ))
    (hErr : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) =>
      H ε q.1 q.2 + nlsNonlin p (smoothApprox f H ε q.1 q.2 + z q.1 q.2))
      (fun _ => (0 : ℂ)) (𝓝[>] (0 : ℝ)) (Icc 0 1 ×ˢ univ))
    (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖v t x‖ ^ 2 ≤ barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) +
      ((2 ^ (p + 1) * M ^ (p + 1)) / (2 : ℝ) ^ (-p)) ^ (1 / ((p + 1) / 2)) + 1 := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hηbound (η : ℝ) (hη : 0 < η) :=
    fixed_error_interior p M hp hM f H v z hf hH C hC0 hC hzb hRLim hErr η hη t ht x hx
  have hlim : Tendsto (fun η : ℝ => barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) +
      ((2 ^ (p + 1) * M ^ (p + 1) + η) / (2 : ℝ) ^ (-p)) ^ (1 / ((p + 1) / 2)) + 1)
      (𝓝[>] 0) (𝓝 (barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) +
        ((2 ^ (p + 1) * M ^ (p + 1)) / (2 : ℝ) ^ (-p)) ^ (1 / ((p + 1) / 2)) + 1)) := by
    have hc : Continuous (fun η : ℝ => barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) +
        ((2 ^ (p + 1) * M ^ (p + 1) + η) / (2 : ℝ) ^ (-p)) ^ (1 / ((p + 1) / 2)) + 1) := by
      apply Continuous.add _ continuous_const
      apply continuous_const.add
      exact (Real.continuous_rpow_const (by positivity : 0 ≤ 1 / ((p + 1) / 2))).comp
        ((continuous_const.add continuous_id).div_const _)
    simpa only [add_zero] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (hpos.mono fun η hη => hηbound η hη)

private theorem mild_interior_sq_bound (p M : ℝ) (hp : 1 < p) (hM : 0 ≤ M)
    (φ : ℝ → ℂ) (hφ : IsBUC φ) (z v : ℝ → ℝ → ℂ) (hz : IsBUCOn 1 z)
    (hv : IsMildOn p 1 φ z v)
    (hzb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-2 : ℝ) 2, ‖z t x‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖v t x‖ ^ 2 ≤ barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) +
      ((2 ^ (p + 1) * M ^ (p + 1)) / (2 : ℝ) ^ (-p)) ^ (1 / ((p + 1) / 2)) + 1 := by
  let F : ℝ → ℝ → ℂ := fun s y => nlsNonlin p (v s y + z s y)
  let G : ℝ → ℝ → ℂ := fun s y => -F s y
  have hF : IsBUCOn 1 F := isBUCOn_nlsNonlin_comp p 1 hp _ (bucOn_add hv.1 hz)
  have hG : IsBUCOn 1 G := bucOn_clm hF (-(ContinuousLinearMap.id ℝ ℂ))
  let f : ℝ → ℝ → ℂ := fun ε => mollify ε φ
  let H : ℝ → ℝ → ℝ → ℂ := fun ε s => mollify ε (G s)
  let R := smoothApprox f H
  have hf (ε : ℝ) (hε : 0 < ε) : IsC2BUC (f ε) := mollified_initial_regularity ε hε φ hφ
  have hH (ε : ℝ) (hε : 0 < ε) : IsC2BUCOn 1 (H ε) :=
    mollified_forcing_regularity ε 1 hε zero_le_one G hG
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hfLim : TendstoUniformlyOn f φ (𝓝[>] (0 : ℝ)) univ := by
    have hh := (mollify_uniform 0 (fun _ => φ) (bucOn_const_time φ hφ 0)).comp
      (fun y : ℝ => (0, y))
    exact hh.mono fun y _ => ⟨⟨le_rfl, le_rfl⟩, mem_univ y⟩
  have hHLim := mollify_uniform 1 G hG
  have hRLim : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) => R ε q.1 q.2)
      (fun q => v q.1 q.2) (𝓝[>] (0 : ℝ)) (Icc 0 1 ×ˢ univ) := by
    have hh := (heatSG_uniform_limit 1 1 f φ (hpos.mono fun ε hε => (hf ε hε).2.1) hφ hfLim).add
      (duhamelD_uniform_limit 1 1 zero_le_one H G
        (hpos.mono fun ε hε => (hH ε hε).2.1) hG hHLim)
    apply hh.congr_right
    intro q hq
    change heatSG 1 q.1 φ q.2 + duhamelD 1 (fun s y => -F s y) q.1 q.2 = v q.1 q.2
    rw [duhamelD_neg, ← sub_eq_add_neg]
    exact (hv.2 q.1 hq.1 q.2).symm
  have hzLim : TendstoUniformlyOn (fun (_ε : ℝ) (q : ℝ × ℝ) => z q.1 q.2)
      (fun q => z q.1 q.2) (𝓝[>] (0 : ℝ)) (Icc 0 1 ×ˢ univ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun δ hδ => Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hδ
  obtain ⟨C, hC⟩ := hv.1.1
  obtain ⟨D, hD⟩ := hz.1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, zero_le_one⟩ 0)
  have hFComp := uniform_comp_bounded (hRLim.add hzLim) (C + D)
    (fun q hq => (norm_add_le _ _).trans (add_le_add (hC q.1 hq.1 q.2) (hD q.1 hq.1 q.2)))
    (nlsNonlin p) (continuous_nlsNonlin p hp.le)
  have hErr : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) =>
      H ε q.1 q.2 + nlsNonlin p (R ε q.1 q.2 + z q.1 q.2))
      (fun _ => (0 : ℂ)) (𝓝[>] (0 : ℝ)) (Icc 0 1 ×ˢ univ) := by
    apply (hHLim.add hFComp).congr_right
    intro q _
    exact neg_add_cancel _
  exact smooth_limit_interior p M hp hM f H v z hf hH C hC0 hC hzb hRLim hErr t ht x hx

private theorem forcing_power_bound (p M : ℝ) (hp : 1 < p) (hM : 0 ≤ M) :
    ((2 ^ (p + 1) * M ^ (p + 1)) / (2 : ℝ) ^ (-p)) ^ (1 / ((p + 1) / 2)) ≤ 16 * M ^ 2 := by
  let β := 1 / ((p + 1) / 2)
  have hp1 : 0 < p + 1 := by linarith
  have hβ : 0 ≤ β := by dsimp only [β]; positivity
  have hmul : (p + 1) * β = 2 := by dsimp only [β]; field_simp
  have he : ((2 * p + 1) * β) ≤ 4 := by
    dsimp only [β]
    rw [one_div, inv_div, ← mul_div_assoc]
    apply (div_le_iff₀ hp1).mpr
    nlinarith
  have hquot : (2 ^ (p + 1) * M ^ (p + 1)) / (2 : ℝ) ^ (-p) =
      (2 : ℝ) ^ (2 * p + 1) * M ^ (p + 1) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
    have hh := Real.rpow_add (show (0 : ℝ) < 2 by norm_num) (p + 1) p
    rw [show p + 1 + p = 2 * p + 1 by ring] at hh
    rw [hh]
    ring
  rw [hquot, Real.mul_rpow (by positivity) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul hM, hmul, Real.rpow_two]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg M)
  calc
    (2 : ℝ) ^ ((2 * p + 1) * β) ≤ (2 : ℝ) ^ (4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) he
    _ = 16 := by norm_num

private theorem mild_interior_point_bound (p M : ℝ) (hp : 1 < p) (hM : 0 ≤ M)
    (φ : ℝ → ℂ) (hφ : IsBUC φ) (z v : ℝ → ℝ → ℂ) (hz : IsBUCOn 1 z)
    (hv : IsMildOn p 1 φ z v)
    (hzb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-2 : ℝ) 2, ‖z t x‖ ≤ M)
    (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 1) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    ‖v t x‖ ≤ barrierCp p * (1 + M) := by
  let B := barrierB ((p + 1) / 2) ((2 : ℝ) ^ (-p)) + 1
  have hκ : 0 < (p + 1) / 2 - 1 := by linarith
  have hB : 0 ≤ B := by dsimp only [B, barrierB]; positivity
  have hsq := mild_interior_sq_bound p M hp hM φ hφ z v hz hv hzb t ht x hx
  have hpow := forcing_power_bound p M hp hM
  have htotal : ‖v t x‖ ^ 2 ≤ B + 16 * M ^ 2 := by dsimp only [B]; linarith
  have hsqrt := Real.sq_sqrt hB
  have hs0 := Real.sqrt_nonneg B
  have hvb : ‖v t x‖ ≤ Real.sqrt B + 4 * M := by
    nlinarith [norm_nonneg (v t x)]
  have hcp : Real.sqrt B ≤ barrierCp p := by
    rw [Real.sqrt_eq_rpow]
    exact le_max_right _ _
  have h4 : (4 : ℝ) ≤ barrierCp p := le_max_left _ _
  calc
    _ ≤ Real.sqrt B + 4 * M := hvb
    _ ≤ barrierCp p + barrierCp p * M := add_le_add hcp (mul_le_mul_of_nonneg_right h4 hM)
    _ = _ := by ring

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
  forcing_slice_buc (periodic_bucOn P 0 hP (fun _ x => φ x)
    (φ.continuous.comp continuous_snd) (fun _ => hφ)) ⟨le_rfl, le_rfl⟩

private theorem linSpace_forcing (M : ℝ) (hM : 0 < M) (z : C(ℝ × ℝ, ℂ))
    (hz : z ∈ linSpace M) : IsForcing z := by
  intro T _
  exact periodic_bucOn (2 * Real.pi * M) T (by positivity) (fun t x => z (t, x))
    z.continuous (fun t x => hz.2.1 t x)

/-- Prop. S5.2 (interior bound for the mild remainder, independent of the datum and the period). -/
theorem remainder_interior_bound (p : ℝ) (hp : 1 < p) (φ : ℝ → ℂ) (hφ : IsBUC φ)
    (z v : ℝ → ℝ → ℂ) (hz : IsBUCOn 1 z) (hv : IsMildOn p 1 φ z v) :
    ⨆ q ∈ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, ‖v q.1 q.2‖ₑ ≤
      ENNReal.ofReal (barrierCp p) * (1 + ⨆ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2,
        ‖z q.1 q.2‖ₑ) := by
  have hcont : ContinuousOn (fun q : ℝ × ℝ => ‖z q.1 q.2‖)
      (Icc 0 1 ×ˢ Icc (-2) 2) := hz.2.continuousOn.norm.mono (prod_mono_right (subset_univ _))
  obtain ⟨qM, hqM, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    (show (Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2).Nonempty from ⟨(0, 0), by norm_num⟩) hcont
  let M := ‖z qM.1 qM.2‖
  have hM : 0 ≤ M := norm_nonneg _
  have hzb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-2 : ℝ) 2, ‖z t x‖ ≤ M :=
    fun t ht x hx => hmax (show (t, x) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 from ⟨ht, hx⟩)
  have hcp : 0 ≤ barrierCp p := (show (0 : ℝ) ≤ 4 by norm_num).trans (le_max_left _ _)
  have hMZ : ENNReal.ofReal M ≤ ⨆ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, ‖z q.1 q.2‖ₑ := by
    rw [show ENNReal.ofReal M = ‖z qM.1 qM.2‖ₑ from ofReal_norm _]
    exact le_iSup_of_le qM (le_iSup_of_le hqM le_rfl)
  refine iSup_le fun q => iSup_le fun hq => ?_
  rw [← ofReal_norm]
  calc
    ENNReal.ofReal ‖v q.1 q.2‖ ≤ ENNReal.ofReal (barrierCp p * (1 + M)) :=
      ENNReal.ofReal_le_ofReal (mild_interior_point_bound p M hp hM φ hφ z v hz hv hzb
        q.1 hq.1 q.2 hq.2)
    _ = ENNReal.ofReal (barrierCp p) * (1 + ENNReal.ofReal M) := by
      rw [ENNReal.ofReal_mul hcp, ENNReal.ofReal_add zero_le_one hM, ENNReal.ofReal_one]
    _ ≤ _ := by gcongr

/-- Cor. S5.3 = `measure:lem-pointwise` at `β = 0` (mild-form route, Deviation 20): for every
`M > 0`, `φ ∈ C_{per,M}`, `z ∈ 𝒵_M`,
`‖Ψ_M(φ, z)‖_{L^∞([1/2,1]×[-1,1])} ≤ (C_p + 1)(1 + ‖z‖_{L^∞([0,1]×[-2,2])})`. -/
theorem shePsi_interior_bound (p M : ℝ) (hp : 1 < p) (hM : 0 < M) (φ : C(ℝ, ℂ))
    (hφ : φ ∈ perSet M) (z : C(ℝ × ℝ, ℂ)) (hz : z ∈ linSpace M) :
    ⨆ q ∈ Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1, ‖shePsi p φ z q‖ₑ ≤
      ENNReal.ofReal (barrierCp p + 1) * (1 + ⨆ q ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (-2 : ℝ) 2,
        ‖z q‖ₑ) := by
  have hφb := periodic_buc (2 * Real.pi * M) (by positivity) φ hφ
  have hzf := linSpace_forcing M hM z hz
  have hv := (isRemSol_remSol p hp φ hφb z hzf).2 1 zero_lt_one
  have hb := remainder_interior_bound p hp φ hφb (fun t x => z (t, x))
    (fun t x => remSol p φ z (t, x)) (hzf 1 zero_lt_one) hv
  simp only [Prod.mk.eta] at hb
  let Z := ⨆ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2, ‖z q‖ₑ
  have hcp : 0 ≤ barrierCp p := (show (0 : ℝ) ≤ 4 by norm_num).trans (le_max_left _ _)
  rw [ENNReal.ofReal_add hcp zero_le_one, ENNReal.ofReal_one, add_mul, one_mul]
  refine iSup_le fun q => iSup_le fun hq => ?_
  have hvr : ‖remSol p φ z q‖ₑ ≤ ENNReal.ofReal (barrierCp p) * (1 + Z) :=
    (le_iSup_of_le q (le_iSup_of_le
      (f := fun _ : q ∈ Icc (1 / 2 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 => ‖remSol p φ z q‖ₑ)
      hq le_rfl)).trans hb
  have hzq : ‖z q‖ₑ ≤ Z := le_iSup_of_le q (le_iSup_of_le
    (show q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 from
      ⟨⟨by linarith [hq.1.1], hq.1.2⟩, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩) le_rfl)
  change ‖remSol p φ z q + z q‖ₑ ≤ _
  exact (enorm_add_le _ _).trans (add_le_add hvr (hzq.trans le_add_self))

end InfiniteVolume.Stochastic
