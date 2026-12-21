module

public import InfiniteVolume.Stochastic.HeatSemigroup

import InfiniteVolume.Stochastic.Duhamel
import InfiniteVolume.Stochastic.ClassicalRegularity
import InfiniteVolume.Stochastic.MaxPrinciple
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformConvergenceTopology

/-!
# The Kato–Duhamel inequality

Spatial mollification gives smooth data and forcing. Classical comparison
proves the norm-square inequality, and uniform continuity of the heat and Duhamel operators
passes it to the original mild solution (Deviation 20 in `docs/ERRATA-AND-DEVIATIONS.md`).
-/

public section

open MeasureTheory Filter Topology Set

namespace InfiniteVolume.Stochastic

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

private theorem bucOn_mul {T : ℝ} {F G : ℝ → ℝ → ℂ}
    (hF : IsBUCOn T F) (hG : IsBUCOn T G) : IsBUCOn T (fun t x => F t x * G t x) := by
  rcases hF.1 with ⟨C, hC⟩
  rcases hG.1 with ⟨D, hD⟩
  refine ⟨⟨max C 0 * max D 0, fun t ht x => ?_⟩, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul ((hC t ht x).trans (le_max_left _ _))
      ((hD t ht x).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  · have hmul : UniformContinuousOn (fun p : ℂ × ℂ => p.1 * p.2)
        (Metric.closedBall 0 C ×ˢ Metric.closedBall 0 D) :=
      ((isCompact_closedBall (0 : ℂ) C).prod
        (isCompact_closedBall (0 : ℂ) D)).uniformContinuousOn_of_continuous (by fun_prop)
    have hpair : UniformContinuousOn (fun q : ℝ × ℝ => (F q.1 q.2, G q.1 q.2))
        (Icc 0 T ×ˢ univ) :=
      uniformContinuousOn_iff_restrict.mpr
        ((uniformContinuousOn_iff_restrict.mp hF.2).prodMk
          (uniformContinuousOn_iff_restrict.mp hG.2))
    exact hmul.comp hpair
      (fun q hq => ⟨by simpa only [Metric.mem_closedBall, dist_zero_right] using hC q.1 hq.1 q.2,
        by simpa only [Metric.mem_closedBall, dist_zero_right] using hD q.1 hq.1 q.2⟩)

private theorem c2bucOn_clm {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsC2BUCOn T u)
    (L : ℂ →L[ℝ] ℂ) : IsC2BUCOn T (fun t x => L (u t x)) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      deriv (fun x => L (u t x)) = fun x => L (deriv (u t) x) := by
    funext x
    exact (L.hasFDerivAt.comp_hasDerivAt x
      ((hu.1 t ht).differentiable (by norm_num) x).hasDerivAt).deriv
  have hdd (t : ℝ) (ht : t ∈ Icc 0 T) :
      iteratedDeriv 2 (fun x => L (u t x)) = fun x => L (iteratedDeriv 2 (u t) x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd t ht]
    funext x
    simpa only [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_zero] using
      (L.hasFDerivAt.comp_hasDerivAt x
        ((hu.1 t ht).differentiable_deriv_two x).hasDerivAt).deriv
  refine ⟨fun t ht => L.contDiff.comp (hu.1 t ht), bucOn_clm hu.2.1 L, ?_, ?_⟩
  · exact bucOn_congr (bucOn_clm hu.2.2.1 L) fun t ht x => (congrFun (hd t ht) x).symm
  · exact bucOn_congr (bucOn_clm hu.2.2.2 L) fun t ht x => (congrFun (hdd t ht) x).symm

private theorem c2bucOn_mul {T : ℝ} {u v : ℝ → ℝ → ℂ}
    (hu : IsC2BUCOn T u) (hv : IsC2BUCOn T v) :
    IsC2BUCOn T (fun t x => u t x * v t x) := by
  have hd (t : ℝ) (ht : t ∈ Icc 0 T) :
      deriv (fun x => u t x * v t x) =
        fun x => deriv (u t) x * v t x + u t x * deriv (v t) x := by
    funext x
    exact (((hu.1 t ht).differentiable (by norm_num) x).hasDerivAt.mul
      ((hv.1 t ht).differentiable (by norm_num) x).hasDerivAt).deriv
  have hdd (t : ℝ) (ht : t ∈ Icc 0 T) :
      iteratedDeriv 2 (fun x => u t x * v t x) = fun x =>
        (iteratedDeriv 2 (u t) x * v t x + deriv (u t) x * deriv (v t) x) +
          (deriv (u t) x * deriv (v t) x + u t x * iteratedDeriv 2 (v t) x) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd t ht]
    funext x
    have hu₀ := ((hu.1 t ht).differentiable (by norm_num) x).hasDerivAt
    have hv₀ := ((hv.1 t ht).differentiable (by norm_num) x).hasDerivAt
    have hu₁ := ((hu.1 t ht).differentiable_deriv_two x).hasDerivAt
    have hv₁ := ((hv.1 t ht).differentiable_deriv_two x).hasDerivAt
    simpa only [Pi.add_def, Pi.mul_def, iteratedDeriv_succ, iteratedDeriv_zero] using
      ((hu₁.mul hv₀).add (hu₀.mul hv₁)).deriv
  refine ⟨fun t ht => (hu.1 t ht).mul (hv.1 t ht), bucOn_mul hu.2.1 hv.2.1, ?_, ?_⟩
  · apply bucOn_congr (bucOn_add (bucOn_mul hu.2.2.1 hv.2.1) (bucOn_mul hu.2.1 hv.2.2.1))
    intro t ht x
    exact (congrFun (hd t ht) x).symm
  · apply bucOn_congr (bucOn_add
      (bucOn_add (bucOn_mul hu.2.2.2 hv.2.1) (bucOn_mul hu.2.2.1 hv.2.2.1))
      (bucOn_add (bucOn_mul hu.2.2.1 hv.2.2.1) (bucOn_mul hu.2.1 hv.2.2.2)))
    intro t ht x
    exact (congrFun (hdd t ht) x).symm

private theorem c2bucOn_congr {T : ℝ} {u v : ℝ → ℝ → ℂ} (hu : IsC2BUCOn T u)
    (he : u = v) : IsC2BUCOn T v := he ▸ hu

private theorem norm_square_complex (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private theorem c2bucOn_norm_sq {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsC2BUCOn T u) :
    IsC2BUCOn T (fun t x => ((‖u t x‖ ^ 2 : ℝ) : ℂ)) := by
  apply c2bucOn_congr (c2bucOn_mul (c2bucOn_clm hu Complex.conjCLE.toContinuousLinearMap) hu)
  funext t x
  exact norm_square_complex _

private theorem c2bucOn_const_time (f : ℝ → ℂ) (hf : IsC2BUC f) (T : ℝ) :
    IsC2BUCOn T (fun _ => f) := by
  have hconst (g : ℝ → ℂ) (hg : IsBUC g) : IsBUCOn T (fun _ => g) :=
    ⟨by rcases hg.1 with ⟨C, hC⟩; exact ⟨C, fun _ _ => hC⟩,
      (hg.2.comp uniformContinuous_snd).uniformContinuousOn⟩
  exact ⟨fun _ _ => hf.1, hconst f hf.2.1, hconst _ hf.2.2.1, hconst _ hf.2.2.2⟩

private theorem heatSG_ofReal (b t : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    heatSG b t (fun y => (f y : ℂ)) x = ((heatSG b t f x : ℝ) : ℂ) := by
  unfold heatSG
  split_ifs
  · simp only [Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul]
    exact integral_ofReal
  · rfl

private theorem duhamelD_ofReal (b : ℝ) (F : ℝ → ℝ → ℝ) (t x : ℝ) :
    duhamelD b (fun s y => (F s y : ℂ)) t x = ((duhamelD b F t x : ℝ) : ℂ) := by
  unfold duhamelD
  simp_rw [heatSG_ofReal]
  exact intervalIntegral.integral_ofReal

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

private theorem c2buc_norm_sq (f : ℝ → ℂ) (hf : IsC2BUC f) :
    IsC2BUC (fun x => ((‖f x‖ ^ 2 : ℝ) : ℂ)) := by
  have hh := c2bucOn_norm_sq (c2bucOn_const_time f hf 0)
  have h0 : (0 : ℝ) ∈ Icc 0 0 := ⟨le_rfl, le_rfl⟩
  exact ⟨hh.1 0 h0, forcing_slice_buc hh.2.1 h0, forcing_slice_buc hh.2.2.1 h0,
    forcing_slice_buc hh.2.2.2 h0⟩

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

private theorem second_deriv_re (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (x : ℝ) :
    iteratedDeriv 2 (fun y => (f y).re) x = (iteratedDeriv 2 f x).re := by
  have he : deriv (fun y => (f y).re) = fun y => (deriv f y).re := by
    funext y
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
      (hf.differentiable (by norm_num) y).hasDerivAt).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he]
  simpa only [Function.comp_def, iteratedDeriv_succ, iteratedDeriv_zero, Complex.reCLM_apply] using
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf.differentiable_deriv_two x).hasDerivAt).deriv

private theorem c2bucOn_real_inner {T : ℝ} {u v : ℝ → ℝ → ℂ}
    (hu : IsC2BUCOn T u) (hv : IsC2BUCOn T v) :
    IsC2BUCOn T (fun t x => ((2 * inner ℝ (u t x) (v t x) : ℝ) : ℂ)) := by
  let L : ℂ →L[ℝ] ℂ := (2 : ℝ) • (Complex.ofRealCLM.comp Complex.reCLM)
  apply c2bucOn_congr
    (c2bucOn_clm (c2bucOn_mul (c2bucOn_clm hu Complex.conjCLE.toContinuousLinearMap) hv) L)
  funext t x
  change (2 : ℝ) • (((starRingEnd ℂ (u t x) * v t x).re : ℝ) : ℂ) = _
  rw [Complex.real_smul, real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm (v t x)]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

private theorem kato_smooth (a T : ℝ) (hT : 0 < T) (f : ℝ → ℂ)
    (G : ℝ → ℝ → ℂ) (hf : IsC2BUC f) (hG : IsC2BUCOn T G)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    ‖heatSG a t f x + duhamelD a G t x‖ ^ 2 ≤
      heatSG (2 * a) t (fun y => ‖f y‖ ^ 2) x +
        duhamelD (2 * a) (fun s y => 2 * inner ℝ
          (heatSG a s f y + duhamelD a G s y) (G s y)) t x := by
  let r : ℝ → ℝ → ℂ := fun s y => heatSG a s f y + duhamelD a G s y
  have hr := classical_regularity a T hT f hf G hG
  let H : ℝ → ℝ → ℝ := fun s y => 2 * inner ℝ (r s y) (G s y)
  have hH := c2bucOn_real_inner hr.1 hG
  let U : ℝ → ℝ → ℂ := fun s y =>
    heatSG (2 * a) s (fun z => ((‖f z‖ ^ 2 : ℝ) : ℂ)) y +
      duhamelD (2 * a) (fun v z => (H v z : ℂ)) s y
  have hU := classical_regularity (2 * a) T hT (fun z => ((‖f z‖ ^ 2 : ℝ) : ℂ))
    (c2buc_norm_sq f hf) (fun v z => (H v z : ℂ)) hH
  let w : ℝ → ℝ → ℝ := fun s y => ‖r s y‖ ^ 2 - (U s y).re
  have hwbound : ∃ C, ∀ s ∈ Icc 0 T, ∀ y, |w s y| ≤ C := by
    obtain ⟨C, hC⟩ := (c2bucOn_norm_sq hr.1).2.1.1
    obtain ⟨D, hD⟩ := hU.1.2.1.1
    refine ⟨C + D, fun s hs y => ?_⟩
    have hχ : ‖r s y‖ ^ 2 ≤ C := by
      have hh := hC s hs y
      change ‖((‖r s y‖ ^ 2 : ℝ) : ℂ)‖ ≤ C at hh
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖r s y‖)] at hh
      exact hh
    have hure : |(U s y).re| ≤ D := (Complex.abs_re_le_norm _).trans (hD s hs y)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _)]; linarith)
  have hwcont : ContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (Icc 0 T ×ˢ univ) :=
    (hr.1.2.1.2.continuousOn.norm.pow 2).sub
      (Complex.continuous_re.comp_continuousOn hU.1.2.1.2.continuousOn)
  have hwx (s : ℝ) (hs : s ∈ Ioc 0 T) : ContDiff ℝ 2 (w s) :=
    ((hr.1.1 s ⟨hs.1.le, hs.2⟩).norm_sq ℂ).sub
      (Complex.reCLM.contDiff.comp (hU.1.1 s ⟨hs.1.le, hs.2⟩))
  have hwd (s : ℝ) (hs : s ∈ Ioc 0 T) (y : ℝ) : ∃ d,
      HasDerivWithinAt (fun v => w v y) d (Iic s) s ∧
        d - iteratedDeriv 2 (w s) y + 2 * a * w s y ≤ 0 := by
    have hsI : s ∈ Icc 0 T := ⟨hs.1.le, hs.2⟩
    have hloc : Icc (0 : ℝ) T ∈ 𝓝[Iic s] s := by
      apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      exact ⟨Ioi 0, Ioi_mem_nhds hs.1, fun v hv => ⟨hv.1.le, hv.2.trans hs.2⟩⟩
    have hdr := (hr.2 s hsI y).mono_of_mem_nhdsWithin hloc
    have hdu := (Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt s
      (hU.2 s hsI y)).mono_of_mem_nhdsWithin hloc
    refine ⟨_, hdr.norm_sq.sub hdu, ?_⟩
    have hχdiff := (hr.1.1 s hsI).norm_sq ℂ
    have hUdiff := Complex.reCLM.contDiff.comp (hU.1.1 s hsI)
    have hwxx : iteratedDeriv 2 (w s) y =
        (2 * ‖deriv (r s) y‖ ^ 2 + 2 * inner ℝ (r s y) (iteratedDeriv 2 (r s) y)) -
          (iteratedDeriv 2 (U s) y).re := by
      have he : iteratedDeriv 2 (w s) y =
          iteratedDeriv 2 (fun z => ‖r s z‖ ^ 2) y -
            iteratedDeriv 2 (fun z => (U s z).re) y :=
        iteratedDeriv_fun_sub hχdiff.contDiffAt hUdiff.contDiffAt
      rw [he, norm_sq_second_deriv _ (hr.1.1 s hsI), second_deriv_re _ (hU.1.1 s hsI)]
    rw [hwxx]
    change 2 * inner ℝ (r s y)
      (iteratedDeriv 2 (r s) y - (a : ℂ) * r s y + G s y) -
      (iteratedDeriv 2 (U s) y - ((2 * a : ℝ) : ℂ) * U s y + (H s y : ℂ)).re -
      _ + 2 * a * w s y ≤ 0
    rw [← Complex.real_smul, inner_add_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    dsimp only [w, H]
    nlinarith [sq_nonneg (‖deriv (r s) y‖)]
  have hw0 (y : ℝ) : w 0 y ≤ 0 := by
    simp only [w, r, U, heatSG, lt_self_iff_false, ↓reduceIte, duhamelD,
      intervalIntegral.integral_same, add_zero, Complex.ofReal_re, sub_self, le_refl]
  have hh := weak_maximum_principle (2 * a) T hT w hwbound hwcont hwx hwd hw0 t ht x
  have hureal : (U t x).re = heatSG (2 * a) t (fun y => ‖f y‖ ^ 2) x +
      duhamelD (2 * a) H t x := by
    dsimp only [U]
    rw [heatSG_ofReal, duhamelD_ofReal, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re]
  dsimp only [w] at hh
  rw [hureal] at hh
  exact sub_nonpos.mp hh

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

private theorem uniform_pair {ι X E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {l : Filter ι} {S : Set X} {u : ι → X → E} {v : X → E} {u' : ι → X → F} {v' : X → F}
    (hu : TendstoUniformlyOn u v l S) (hu' : TendstoUniformlyOn u' v' l S) :
    TendstoUniformlyOn (fun i x => (u i x, u' i x)) (fun x => (v x, v' x)) l S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hu' δ hδ] with i hi hi' x hx
  exact max_lt (hi x hx) (hi' x hx)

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

private theorem bucOn_real_inner {T : ℝ} {u v : ℝ → ℝ → ℂ}
    (hu : IsBUCOn T u) (hv : IsBUCOn T v) :
    IsBUCOn T (fun t x => ((2 * inner ℝ (u t x) (v t x) : ℝ) : ℂ)) := by
  let L : ℂ →L[ℝ] ℂ := (2 : ℝ) • (Complex.ofRealCLM.comp Complex.reCLM)
  apply bucOn_congr (bucOn_clm (bucOn_mul
    (bucOn_clm hu Complex.conjCLE.toContinuousLinearMap) hv) L)
  intro t _ x
  change (2 : ℝ) • (((starRingEnd ℂ (u t x) * v t x).re : ℝ) : ℂ) = _
  rw [Complex.real_smul, real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm (v t x)]
  simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]
  rfl

/-- Lemma S2.7 (Kato–Duhamel inequality): for the mild solution `r = S_a(·)r₀ + 𝒟_aG`,
`|r|² ≤ S_{2a}(t)|r₀|² + 𝒟_{2a}(2 Re(r̄ G))`. -/
theorem kato_duhamel (a T : ℝ) (hT : 0 < T) (r₀ : ℝ → ℂ) (G : ℝ → ℝ → ℂ) (hr₀ : IsBUC r₀)
    (hG : IsBUCOn T G) (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    ‖heatSG a t r₀ x + duhamelD a G t x‖ ^ 2 ≤
      heatSG (2 * a) t (fun y ↦ ‖r₀ y‖ ^ 2) x +
        duhamelD (2 * a) (fun s y ↦
          2 * (starRingEnd ℂ (heatSG a s r₀ y + duhamelD a G s y) * G s y).re) t x := by
  let f : ℝ → ℝ → ℂ := fun ε => mollify ε r₀
  let F : ℝ → ℝ → ℝ → ℂ := fun ε s => mollify ε (G s)
  let r : ℝ → ℝ → ℂ := fun s y => heatSG a s r₀ y + duhamelD a G s y
  let R : ℝ → ℝ → ℝ → ℂ := fun ε s y => heatSG a s (f ε) y + duhamelD a (F ε) s y
  have hf (ε : ℝ) (hε : 0 < ε) : IsC2BUC (f ε) := mollified_initial_regularity ε hε r₀ hr₀
  have hF (ε : ℝ) (hε : 0 < ε) : IsC2BUCOn T (F ε) :=
    mollified_forcing_regularity ε T hε hT.le G hG
  have hR (ε : ℝ) (hε : 0 < ε) : IsBUCOn T (R ε) :=
    bucOn_add ((hf ε hε).2.1.isBUCOn_heatSG a T) (isBUCOn_duhamelD (hF ε hε).2.1 a)
  have hr : IsBUCOn T r := bucOn_add (hr₀.isBUCOn_heatSG a T) (isBUCOn_duhamelD hG a)
  have hεpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hfLim : TendstoUniformlyOn f r₀ (𝓝[>] (0 : ℝ)) univ := by
    have hh := (mollify_uniform 0 (fun _ => r₀) (bucOn_const_time r₀ hr₀ 0)).comp
      (fun y : ℝ => (0, y))
    exact hh.mono fun y _ => ⟨⟨le_rfl, le_rfl⟩, mem_univ y⟩
  have hFLim : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) => F ε q.1 q.2)
      (fun q => G q.1 q.2) (𝓝[>] (0 : ℝ)) (Icc 0 T ×ˢ univ) := mollify_uniform T G hG
  have hRLim : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) => R ε q.1 q.2)
      (fun q => r q.1 q.2) (𝓝[>] (0 : ℝ)) (Icc 0 T ×ˢ univ) := by
    have hs := heatSG_uniform_limit a T f r₀ (hεpos.mono fun ε hε => (hf ε hε).2.1) hr₀ hfLim
    have hd := duhamelD_uniform_limit a T hT.le F G
      (hεpos.mono fun ε hε => (hF ε hε).2.1) hG hFLim
    exact hs.add hd
  let n : ℝ → ℂ := fun y => ((‖r₀ y‖ ^ 2 : ℝ) : ℂ)
  let N : ℝ → ℝ → ℂ := fun ε y => ((‖f ε y‖ ^ 2 : ℝ) : ℂ)
  have hn : IsBUC n := by
    have hconst := bucOn_const_time r₀ hr₀ 0
    have hp := bucOn_mul (bucOn_clm hconst Complex.conjCLE.toContinuousLinearMap) hconst
    have he : IsBUCOn 0 (fun _ => n) := bucOn_congr hp fun _ _ y => norm_square_complex _
    exact forcing_slice_buc he ⟨le_rfl, le_rfl⟩
  have hN (ε : ℝ) (hε : 0 < ε) : IsBUC (N ε) := (c2buc_norm_sq (f ε) (hf ε hε)).2.1
  obtain ⟨C₀, hC₀⟩ := hr₀.1
  have hNLim : TendstoUniformlyOn N n (𝓝[>] (0 : ℝ)) univ :=
    uniform_comp_bounded hfLim C₀ (fun y _ => hC₀ y)
      (fun z : ℂ => ((‖z‖ ^ 2 : ℝ) : ℂ)) (by fun_prop)
  let H : ℝ → ℝ → ℝ := fun s y => 2 * inner ℝ (r s y) (G s y)
  let Hε : ℝ → ℝ → ℝ → ℝ := fun ε s y => 2 * inner ℝ (R ε s y) (F ε s y)
  have hH : IsBUCOn T (fun s y => (H s y : ℂ)) := bucOn_real_inner hr hG
  have hHε (ε : ℝ) (hε : 0 < ε) : IsBUCOn T (fun s y => (Hε ε s y : ℂ)) :=
    bucOn_real_inner (hR ε hε) (hF ε hε).2.1
  obtain ⟨C, hC⟩ := hr.1
  obtain ⟨D, hD⟩ := hG.1
  have hHLim : TendstoUniformlyOn (fun ε (q : ℝ × ℝ) => (Hε ε q.1 q.2 : ℂ))
      (fun q => (H q.1 q.2 : ℂ)) (𝓝[>] (0 : ℝ)) (Icc 0 T ×ˢ univ) := by
    apply uniform_comp_bounded (uniform_pair hRLim hFLim) (max C D)
      (fun q hq => ?_) (fun z : ℂ × ℂ => ((2 * inner ℝ z.1 z.2 : ℝ) : ℂ)) (by fun_prop)
    exact max_le_max (hC q.1 hq.1 q.2) (hD q.1 hq.1 q.2)
  have hNL := heatSG_uniform_limit (2 * a) T N n
    (hεpos.mono fun ε hε => hN ε hε) hn hNLim
  have hHL := duhamelD_uniform_limit (2 * a) T hT.le
    (fun ε s y => (Hε ε s y : ℂ)) (fun s y => (H s y : ℂ))
    (hεpos.mono fun ε hε => hHε ε hε) hH hHLim
  have hleft := (hRLim.tendsto_at (show (t, x) ∈ _ from ⟨ht, mem_univ x⟩)).norm.pow 2
  have hright := Complex.continuous_re.continuousAt.tendsto.comp
    ((hNL.add hHL).tendsto_at (show (t, x) ∈ _ from ⟨ht, mem_univ x⟩))
  have hineq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖R ε t x‖ ^ 2 ≤
      (heatSG (2 * a) t (N ε) x + duhamelD (2 * a)
        (fun s y => (Hε ε s y : ℂ)) t x).re := by
    filter_upwards [hεpos] with ε hε
    have hh := kato_smooth a T hT (f ε) (F ε) (hf ε hε) (hF ε hε) t ht x
    simpa only [N, heatSG_ofReal, duhamelD_ofReal, Complex.add_re, Complex.ofReal_re] using hh
  have hfinal := le_of_tendsto_of_tendsto hleft hright hineq
  change ‖r t x‖ ^ 2 ≤ (heatSG (2 * a) t n x +
    duhamelD (2 * a) (fun s y => (H s y : ℂ)) t x).re at hfinal
  dsimp only [n] at hfinal
  rw [heatSG_ofReal, duhamelD_ofReal, Complex.add_re,
    Complex.ofReal_re, Complex.ofReal_re] at hfinal
  have he : H = fun s y => 2 * (starRingEnd ℂ (r s y) * G s y).re := by
    funext s y
    dsimp only [H]
    rw [real_inner_eq_re_inner ℂ, RCLike.inner_apply, mul_comm (G s y)]
    rfl
  rw [he] at hfinal
  exact hfinal

end InfiniteVolume.Stochastic
