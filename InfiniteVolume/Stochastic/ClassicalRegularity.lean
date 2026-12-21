module

public import InfiniteVolume.Stochastic.HeatSemigroup

import InfiniteVolume.Stochastic.Duhamel
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.UniformMulAction

/-!
# Classical regularity for the heat equation

Spatial differentiation under the Duhamel integral and the triangle Fubini
identity give classical regularity, including one-sided time derivatives at the endpoints.
-/

public section

open MeasureTheory Filter Topology Set

namespace InfiniteVolume.Stochastic

private theorem isBUC_sub_mul {f g : ℝ → ℂ} (hf : IsBUC f) (hg : IsBUC g) (c : ℂ) :
    IsBUC (fun x => f x - c * g x) := by
  obtain ⟨C, hC⟩ := hf.1
  obtain ⟨D, hD⟩ := hg.1
  refine ⟨⟨C + ‖c‖ * D, fun x => ?_⟩, ?_⟩
  · calc
      ‖f x - c * g x‖ ≤ ‖f x‖ + ‖c * g x‖ := norm_sub_le _ _
      _ ≤ C + ‖c‖ * D := by rw [norm_mul]; gcongr; exacts [hC x, hD x]
  · simpa only [Pi.smul_apply, smul_eq_mul] using hf.2.sub (hg.2.const_smul c)

private theorem continuousOn_time_of_isBUCOn {T : ℝ} {G : ℝ → ℝ → ℂ}
    (hG : IsBUCOn T G) (x : ℝ) : ContinuousOn (fun t => G t x) (Icc 0 T) := by
  exact hG.2.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ ht => ⟨ht, mem_univ _⟩)

private theorem isBUC_slice {T : ℝ} {G : ℝ → ℝ → ℂ} (hG : IsBUCOn T G)
    {s : ℝ} (hs : s ∈ Icc 0 T) : IsBUC (G s) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hG.1
    exact ⟨C, hC s hs⟩
  · apply uniformContinuousOn_univ.mp
    exact hG.2.comp (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
      (fun _ _ => ⟨hs, mem_univ _⟩)

private theorem isBUCOn_add {T : ℝ} {F G : ℝ → ℝ → ℂ}
    (hF : IsBUCOn T F) (hG : IsBUCOn T G) : IsBUCOn T (fun t x => F t x + G t x) := by
  obtain ⟨C, hC⟩ := hF.1
  obtain ⟨D, hD⟩ := hG.1
  refine ⟨⟨C + D, fun t ht x => (norm_add_le _ _).trans (add_le_add (hC t ht x)
    (hD t ht x))⟩, ?_⟩
  rw [uniformContinuousOn_iff_restrict]
  exact (uniformContinuousOn_iff_restrict.mp hF.2).add
    (uniformContinuousOn_iff_restrict.mp hG.2)

private theorem isBUCOn_sub_mul {T : ℝ} {F G : ℝ → ℝ → ℂ}
    (hF : IsBUCOn T F) (hG : IsBUCOn T G) (c : ℂ) :
    IsBUCOn T (fun t x => F t x - c * G t x) := by
  obtain ⟨C, hC⟩ := hF.1
  obtain ⟨D, hD⟩ := hG.1
  refine ⟨⟨C + ‖c‖ * D, fun t ht x => ?_⟩, ?_⟩
  · calc
      ‖F t x - c * G t x‖ ≤ ‖F t x‖ + ‖c * G t x‖ := norm_sub_le _ _
      _ ≤ C + ‖c‖ * D := by rw [norm_mul]; gcongr; exacts [hC t ht x, hD t ht x]
  · rw [uniformContinuousOn_iff_restrict]
    change UniformContinuous
      (fun q : Icc 0 T ×ˢ (univ : Set ℝ) => F q.1.1 q.1.2 - c * G q.1.1 q.1.2)
    simpa only [Pi.smul_apply, smul_eq_mul, Set.domRestrict_apply] using
      (uniformContinuousOn_iff_restrict.mp hF.2).sub
        ((uniformContinuousOn_iff_restrict.mp hG.2).const_smul c)

private theorem heatSG_complex_mul (b t : ℝ) (c : ℂ) (f : ℝ → ℂ) (x : ℝ) :
    heatSG b t (fun y => c * f y) x = c * heatSG b t f x := by
  unfold heatSG
  split_ifs
  · simp only [Complex.real_smul]
    simp_rw [mul_left_comm (↑(Real.exp (-b * t) * gaussKer t (x - _))) c]
    exact integral_const_mul c _
  · rfl

private theorem triangle_integral_swap (t : ℝ) (ht : 0 ≤ t) (g : ℝ → ℝ → ℂ)
    (hg : ContinuousOn (Function.uncurry g) (Icc 0 t ×ˢ Icc 0 t)) :
    (∫ s in (0 : ℝ)..t, ∫ u in s..t, g s u) =
      ∫ u in (0 : ℝ)..t, ∫ s in (0 : ℝ)..u, g s u := by
  let μ := volume.restrict (Icc (0 : ℝ) t)
  have hi : Integrable (Function.uncurry g) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hm : MeasurableSet {q : ℝ × ℝ | q.1 ≤ q.2} := measurableSet_le measurable_fst measurable_snd
  have hi' : Integrable (Function.uncurry (fun s u => if s ≤ u then g s u else 0))
      (μ.prod μ) := hi.indicator hm
  have hleft (s : ℝ) (hs : s ∈ Icc 0 t) :
      (∫ u in s..t, g s u) = ∫ u in Icc (0 : ℝ) t, if s ≤ u then g s u else 0 := by
    rw [intervalIntegral.integral_of_le hs.2, ← integral_Icc_eq_integral_Ioc]
    change (∫ u in Icc s t, g s u) = ∫ u in Icc (0 : ℝ) t, (Ici s).indicator (g s) u
    rw [setIntegral_indicator measurableSet_Ici]
    have he : Icc s t = Icc 0 t ∩ Ici s := by
      ext u
      constructor
      · intro hu
        exact ⟨⟨hs.1.trans hu.1, hu.2⟩, hu.1⟩
      · rintro ⟨hu, hsu⟩
        exact ⟨hsu, hu.2⟩
    rw [he]
  have hright (u : ℝ) (hu : u ∈ Icc 0 t) :
      (∫ s in (0 : ℝ)..u, g s u) = ∫ s in Icc (0 : ℝ) t, if s ≤ u then g s u else 0 := by
    rw [intervalIntegral.integral_of_le hu.1, ← integral_Icc_eq_integral_Ioc]
    change (∫ s in Icc (0 : ℝ) u, g s u) =
      ∫ s in Icc (0 : ℝ) t, (Iic u).indicator (fun s => g s u) s
    rw [setIntegral_indicator measurableSet_Iic]
    have he : Icc 0 u = Icc 0 t ∩ Iic u := by
      ext s
      constructor
      · intro hs
        exact ⟨⟨hs.1, hs.2.trans hu.2⟩, hs.2⟩
      · rintro ⟨hs, hsu⟩
        exact ⟨hs.1, hsu⟩
    rw [he]
  rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  calc
    _ = ∫ s, ∫ u, (if s ≤ u then g s u else 0) ∂μ ∂μ := by
      apply setIntegral_congr_fun measurableSet_Icc
      exact hleft
    _ = ∫ u, ∫ s, (if s ≤ u then g s u else 0) ∂μ ∂μ := integral_integral_swap hi'
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      exact (hright u hu).symm

private theorem heatSG_clamp_time (b r : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    heatSG b r f x = heatSG b (max 0 r) f x := by
  by_cases hr : 0 < r
  · rw [max_eq_right hr.le]
  · rw [max_eq_left (not_lt.mp hr)]
    simp only [heatSG, hr, lt_self_iff_false, ↓reduceIte]

private theorem continuousOn_heatSG_square (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G) (x : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => heatSG b (q.2 - q.1) (G q.1) x)
      (Icc 0 t ×ˢ Icc 0 t) := by
  have hτ (q : ℝ × ℝ) (hq : q ∈ Icc 0 t ×ˢ Icc 0 t) : max 0 (q.2 - q.1) ∈ Icc 0 T := by
    refine ⟨le_max_left _ _, max_le (ht.1.trans ht.2) ?_⟩
    linarith [hq.1.1, hq.2.2, ht.2]
  suffices hh : ContinuousOn (fun q : ℝ × ℝ => heatSG b (max 0 (q.2 - q.1)) (G q.1) x)
      (Icc 0 t ×ˢ Icc 0 t) by
    exact hh.congr fun q _ => heatSG_clamp_time b (q.2 - q.1) (G q.1) x
  intro q₀ hq₀
  have hq₀T : q₀.1 ∈ Icc 0 T := ⟨hq₀.1.1, hq₀.1.2.trans ht.2⟩
  have hfix : ContinuousOn
      (fun q : ℝ × ℝ => heatSG b (max 0 (q.2 - q.1)) (G q₀.1) x)
      (Icc 0 t ×ˢ Icc 0 t) := by
    exact ((isBUC_slice hG hq₀T).isBUCOn_heatSG b T).2.continuousOn.comp
      (show ContinuousOn (fun q : ℝ × ℝ => (max 0 (q.2 - q.1), x))
        (Icc 0 t ×ˢ Icc 0 t) from by fun_prop)
      (fun q hq => ⟨hτ q hq, mem_univ x⟩)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let C := Real.exp (|b| * T)
  have hC : 0 < C := Real.exp_pos _
  obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp hG.2
    (ε / (2 * C)) (by positivity)
  obtain ⟨η, hη, hfixη⟩ := Metric.continuousWithinAt_iff.mp (hfix q₀ hq₀)
    (ε / 2) (by positivity)
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro q hq hqq
  have hqT : q.1 ∈ Icc 0 T := ⟨hq.1.1, hq.1.2.trans ht.2⟩
  have hdist : dist q.1 q₀.1 < δ :=
    (le_max_left _ _).trans_lt (hqq.trans_le (min_le_left δ η))
  have hdiff (y : ℝ) : ‖G q.1 y - G q₀.1 y‖ ≤ ε / (2 * C) := by
    have hh := hUC (q.1, y) ⟨hqT, mem_univ y⟩ (q₀.1, y) ⟨hq₀T, mem_univ y⟩
      (by simpa only [dist_prod_same_right] using hdist)
    rw [dist_eq_norm] at hh
    exact hh.le
  have hslice := isBUC_slice hG hqT
  have hslice₀ := isBUC_slice hG hq₀T
  let r := max 0 (q.2 - q.1)
  have hr : r ∈ Icc 0 T := hτ q hq
  have hExp : Real.exp (-b * r) ≤ C := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (neg_le_abs b) hr.1).trans
      (mul_le_mul_of_nonneg_left hr.2 (abs_nonneg b))
  have hNorm := norm_heatSG_le b r hr.1 (G q.1 - G q₀.1)
    (hslice.2.continuous.sub hslice₀.2.continuous) (ε / (2 * C)) hdiff x
  have hSub := congrFun (heatSG_sub b r (G q.1) (G q₀.1)
    hslice.2.continuous hslice₀.2.continuous hslice.1 hslice₀.1) x
  simp only [Pi.sub_apply] at hSub
  have hNorm' : dist (heatSG b r (G q.1) x) (heatSG b r (G q₀.1) x) ≤ ε / 2 := by
    rw [dist_eq_norm, ← hSub]
    calc
      ‖heatSG b r (G q.1 - G q₀.1) x‖ ≤ Real.exp (-b * r) * (ε / (2 * C)) := hNorm
      _ ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_right hExp (by positivity)
      _ = ε / 2 := by field_simp
  calc
    _ ≤ dist (heatSG b r (G q.1) x) (heatSG b r (G q₀.1) x) +
        dist (heatSG b r (G q₀.1) x) (heatSG b (max 0 (q₀.2 - q₀.1)) (G q₀.1) x) :=
      dist_triangle _ _ _
    _ < ε / 2 + ε / 2 :=
      add_lt_add_of_le_of_lt hNorm' (hfixη hq (hqq.trans_le (min_le_right δ η)))
    _ = ε := by ring

private theorem duhamelD_triangle (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (A : ℝ → ℝ → ℂ) (hA : IsBUCOn T A) (x : ℝ) :
    (∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..(t - s), heatSG b r (A s) x) =
      ∫ u in (0 : ℝ)..t, duhamelD b A u x := by
  calc
    _ = ∫ s in (0 : ℝ)..t, ∫ u in s..t, heatSG b (u - s) (A s) x := by
      apply intervalIntegral.integral_congr
      intro s _
      simpa only [sub_self, sub_zero] using
        (intervalIntegral.integral_comp_sub_right (fun r => heatSG b r (A s) x) s
          (a := s) (b := t)).symm
    _ = _ := triangle_integral_swap t ht.1 _ (continuousOn_heatSG_square b T t ht A hA x)

private theorem continuousOn_heatSG_forcing (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G) (x : ℝ) :
    ContinuousOn (fun s => heatSG b (t - s) (G s) x) (Icc 0 t) := by
  intro s₀ hs₀
  have hs₀T : s₀ ∈ Icc 0 T := ⟨hs₀.1, hs₀.2.trans ht.2⟩
  have hfix : ContinuousOn (fun s => heatSG b (t - s) (G s₀) x) (Icc 0 t) := by
    exact ((isBUC_slice hG hs₀T).isBUCOn_heatSG b T).2.continuousOn.comp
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
  have hslice := isBUC_slice hG hsT
  have hslice₀ := isBUC_slice hG hs₀T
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

private theorem heatSG_time_deriv (b T : ℝ) (f : ℝ → ℂ)
    (hf : IsC2BUC f) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => heatSG b s f x)
      (heatSG b t (fun y => iteratedDeriv 2 f y - (b : ℂ) * f y) x) (Icc 0 T) t := by
  let A : ℝ → ℂ := fun y => iteratedDeriv 2 f y - (b : ℂ) * f y
  have hA : IsBUC A := isBUC_sub_mul hf.2.2.2 hf.2.1 b
  have hcont := continuousOn_time_of_isBUCOn (hA.isBUCOn_heatSG b T) x
  have hi : IntervalIntegrable (fun s => heatSG b s A x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hcont.mono (Icc_subset_Icc_right ht.2)
  let : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
    (t := Icc 0 T) hi (hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hcont t ht)
  apply (hd.const_add (f x)).congr_of_mem _ ht
  intro s hs
  exact heatSG_eq_add_integral b s hs.1 f hf.1 hf.2.1 hf.2.2.1 hf.2.2.2 x

private theorem duhamelD_space_deriv (b T : ℝ) (G : ℝ → ℝ → ℂ)
    (hG : IsBUCOn T G) (hG₁ : IsBUCOn T (fun s => deriv (G s)))
    (hGdiff : ∀ s ∈ Icc 0 T, ContDiff ℝ 1 (G s))
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivAt (duhamelD b G t) (duhamelD b (fun s => deriv (G s)) t x) x := by
  obtain ⟨C₀, hC₀⟩ := hG.1
  obtain ⟨C₁, hC₁⟩ := hG₁.1
  have hC₁pos : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0 ⟨le_rfl, ht.1.trans ht.2⟩ 0)
  have hcont (y : ℝ) := continuousOn_heatSG_forcing b T t ht G hG y
  have hcont₁ (y : ℝ) :=
    continuousOn_heatSG_forcing b T t ht (fun s => deriv (G s)) hG₁ y
  have hdiff (s : ℝ) (hs : s ∈ Icc 0 t) (y : ℝ) :
      HasDerivAt (heatSG b (t - s) (G s))
        (heatSG b (t - s) (deriv (G s)) y) y := by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hslice := isBUC_slice hG hsT
    have hslice₁ := isBUC_slice hG₁ hsT
    have hτ : 0 ≤ t - s := sub_nonneg.mpr hs.2
    have hDifferentiable : DifferentiableAt ℝ (heatSG b (t - s) (G s)) y := by
      obtain hp | he := lt_or_eq_of_le hτ
      · exact (heatSG_smoothing b (t - s) hp (G s) hslice.2.continuous C₀
          (hC₀ s hsT)).1.differentiable (by norm_num) y
      · have he' : t - s = 0 := he.symm
        have hzero : heatSG b (t - s) (G s) = G s := by
          funext z
          simp only [he', heatSG, lt_self_iff_false, ↓reduceIte]
        rw [hzero]
        exact (hGdiff s hsT).differentiable (by norm_num) y
    have hder := deriv_heatSG b (t - s) hτ (G s) (hGdiff s hsT) hslice hslice₁
    simpa only [hder] using hDifferentiable.hasDerivAt
  have hdom (s : ℝ) (hs : s ∈ Icc 0 t) (y : ℝ) :
      ‖heatSG b (t - s) (deriv (G s)) y‖ ≤ Real.exp (|b| * T) * C₁ := by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hτ : 0 ≤ t - s := sub_nonneg.mpr hs.2
    apply (norm_heatSG_le b (t - s) hτ _ (isBUC_slice hG₁ hsT).2.continuous C₁
      (hC₁ s hsT) y).trans
    apply mul_le_mul_of_nonneg_right _ hC₁pos
    apply Real.exp_le_exp.mpr
    calc
      -b * (t - s) ≤ |b| * (t - s) :=
        mul_le_mul_of_nonneg_right (neg_le_abs b) hτ
      _ ≤ |b| * T := mul_le_mul_of_nonneg_left (by linarith [hs.1, ht.2]) (abs_nonneg b)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y s => heatSG b (t - s) (G s) y)
    (F' := fun y s => heatSG b (t - s) (deriv (G s)) y)
    (bound := fun _ => Real.exp (|b| * T) * C₁) (s := univ) (x₀ := x)
    (a := 0) (b := t) (μ := volume) (by simp only [univ_mem])
    (Filter.Eventually.of_forall fun y =>
      ((hcont y).mono (by rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc)
    (by apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le ht.1]; exact hcont x)
    (((hcont₁ x).mono (by rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc)
    (ae_of_all _ fun s hs y _ => hdom s (by
      rw [uIoc_of_le ht.1] at hs
      exact ⟨hs.1.le, hs.2⟩) y)
    (intervalIntegrable_const)
    (ae_of_all _ fun s hs y _ => hdiff s (by
      rw [uIoc_of_le ht.1] at hs
      exact ⟨hs.1.le, hs.2⟩) y)
  exact hres.2

private theorem duhamelD_spatial_regularity (b T : ℝ) (G : ℝ → ℝ → ℂ)
    (hG : IsC2BUCOn T G) : IsC2BUCOn T (duhamelD b G) := by
  have hG₂ : IsBUCOn T (fun s => deriv (deriv (G s))) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hG.2.2.2
  have hdiff₀ (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiff ℝ 1 (G s) :=
    (hG.1 s hs).of_le (by norm_num)
  have hdiff₁ (s : ℝ) (hs : s ∈ Icc 0 T) : ContDiff ℝ 1 (deriv (G s)) :=
    (hG.1 s hs).deriv'
  have hd₀ (t : ℝ) (ht : t ∈ Icc 0 T) :
      deriv (duhamelD b G t) = duhamelD b (fun s => deriv (G s)) t := by
    funext x
    exact (duhamelD_space_deriv b T G hG.2.1 hG.2.2.1 hdiff₀ t ht x).deriv
  have hd₁ (t : ℝ) (ht : t ∈ Icc 0 T) :
      deriv (duhamelD b (fun s => deriv (G s)) t) =
        duhamelD b (fun s => deriv (deriv (G s))) t := by
    funext x
    exact (duhamelD_space_deriv b T (fun s => deriv (G s)) hG.2.2.1 hG₂
      hdiff₁ t ht x).deriv
  have hdd₀ (t : ℝ) (ht : t ∈ Icc 0 T) : Differentiable ℝ (duhamelD b G t) :=
    fun x => (duhamelD_space_deriv b T G hG.2.1 hG.2.2.1 hdiff₀ t ht x).differentiableAt
  have hdd₁ (t : ℝ) (ht : t ∈ Icc 0 T) :
      Differentiable ℝ (duhamelD b (fun s => deriv (G s)) t) := fun x =>
    (duhamelD_space_deriv b T (fun s => deriv (G s)) hG.2.2.1 hG₂ hdiff₁ t ht x).differentiableAt
  have hcont₂ (t : ℝ) (ht : t ∈ Icc 0 T) :
      Continuous (duhamelD b (fun s => deriv (deriv (G s))) t) :=
    (isBUC_slice (isBUCOn_duhamelD hG₂ b) ht).2.continuous
  refine ⟨?_, isBUCOn_duhamelD hG.2.1 b, ?_, ?_⟩
  · intro t ht
    apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨hdd₀ t ht, by norm_num, ?_⟩
    rw [hd₀ t ht, contDiff_one_iff_deriv]
    exact ⟨hdd₁ t ht, by rw [hd₁ t ht]; exact hcont₂ t ht⟩
  · rcases isBUCOn_duhamelD hG.2.2.1 b with ⟨⟨C, hC⟩, hUC⟩
    refine ⟨⟨C, fun t ht x => ?_⟩, ?_⟩
    · change ‖deriv (duhamelD b G t) x‖ ≤ C
      rw [hd₀ t ht]
      exact hC t ht x
    · apply hUC.congr
      intro q hq
      exact (congrFun (hd₀ q.1 hq.1) q.2).symm
  · have he₂ (t : ℝ) (ht : t ∈ Icc 0 T) :
        iteratedDeriv 2 (duhamelD b G t) =
          duhamelD b (fun s => deriv (deriv (G s))) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, hd₀ t ht, hd₁ t ht]
    have hB := isBUCOn_duhamelD hG₂ b
    rcases hB with ⟨⟨C, hC⟩, hUC⟩
    refine ⟨⟨C, fun t ht x => ?_⟩, ?_⟩
    · change ‖iteratedDeriv 2 (duhamelD b G t) x‖ ≤ C
      rw [he₂ t ht]
      exact hC t ht x
    · apply hUC.congr
      intro q hq
      exact (congrFun (he₂ q.1 hq.1) q.2).symm

private theorem duhamelD_eq_primitive (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (G : ℝ → ℝ → ℂ) (hG : IsC2BUCOn T G) (x : ℝ) :
    duhamelD b G t x = (∫ s in (0 : ℝ)..t, G s x) +
      ∫ u in (0 : ℝ)..t,
        duhamelD b (fun s y => iteratedDeriv 2 (G s) y - (b : ℂ) * G s y) u x := by
  let A : ℝ → ℝ → ℂ := fun s y => iteratedDeriv 2 (G s) y - (b : ℂ) * G s y
  have hA : IsBUCOn T A := isBUCOn_sub_mul hG.2.2.2 hG.2.1 b
  have hid (s : ℝ) (hs : s ∈ Icc 0 t) :
      heatSG b (t - s) (G s) x = G s x +
        ∫ r in (0 : ℝ)..(t - s), heatSG b r (A s) x := by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    exact heatSG_eq_add_integral b (t - s) (sub_nonneg.mpr hs.2) (G s)
      (hG.1 s hsT) (isBUC_slice hG.2.1 hsT) (isBUC_slice hG.2.2.1 hsT)
      (isBUC_slice hG.2.2.2 hsT) x
  have hiG : IntervalIntegrable (fun s => G s x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact (continuousOn_time_of_isBUCOn hG.2.1 x).mono (Icc_subset_Icc_right ht.2)
  have hiS : IntervalIntegrable (fun s => heatSG b (t - s) (G s) x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_heatSG_forcing b T t ht G hG.2.1 x
  have hiA : IntervalIntegrable
      (fun s => ∫ r in (0 : ℝ)..(t - s), heatSG b r (A s) x) volume 0 t := by
    apply IntervalIntegrable.congr (f := fun s => heatSG b (t - s) (G s) x - G s x)
      (fun s hs => ?_) (hiS.sub hiG)
    rw [uIoc_of_le ht.1] at hs
    dsimp only
    rw [hid s ⟨hs.1.le, hs.2⟩]
    abel
  calc
    _ = ∫ s in (0 : ℝ)..t, G s x +
        ∫ r in (0 : ℝ)..(t - s), heatSG b r (A s) x := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hid s hs
    _ = (∫ s in (0 : ℝ)..t, G s x) +
        ∫ s in (0 : ℝ)..t, ∫ r in (0 : ℝ)..(t - s), heatSG b r (A s) x :=
      intervalIntegral.integral_add hiG hiA
    _ = _ := by rw [duhamelD_triangle b T t ht A hA x]

private theorem duhamelD_time_deriv (b T : ℝ) (G : ℝ → ℝ → ℂ)
    (hG : IsC2BUCOn T G) (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    HasDerivWithinAt (fun s => duhamelD b G s x)
      (G t x + duhamelD b (fun s y => iteratedDeriv 2 (G s) y - (b : ℂ) * G s y) t x)
      (Icc 0 T) t := by
  let A : ℝ → ℝ → ℂ := fun s y => iteratedDeriv 2 (G s) y - (b : ℂ) * G s y
  have hA : IsBUCOn T A := isBUCOn_sub_mul hG.2.2.2 hG.2.1 b
  have hcontG := continuousOn_time_of_isBUCOn hG.2.1 x
  have hcontA := continuousOn_time_of_isBUCOn (isBUCOn_duhamelD hA b) x
  have hiG : IntervalIntegrable (fun s => G s x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hcontG.mono (Icc_subset_Icc_right ht.2)
  have hiA : IntervalIntegrable (fun s => duhamelD b A s x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact hcontA.mono (Icc_subset_Icc_right ht.2)
  let : Fact (t ∈ Icc 0 T) := ⟨ht⟩
  have hdG := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
    (t := Icc 0 T) hiG (hcontG.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hcontG t ht)
  have hdA := intervalIntegral.integral_hasDerivWithinAt_right (s := Icc 0 T)
    (t := Icc 0 T) hiA (hcontA.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hcontA t ht)
  apply (hdG.add hdA).congr_of_mem _ ht
  intro s hs
  exact duhamelD_eq_primitive b T s hs G hG x

private theorem isBUC_complex_mul {f : ℝ → ℂ} (hf : IsBUC f) (c : ℂ) :
    IsBUC (fun y => c * f y) := by
  rcases hf.1 with ⟨C, hC⟩
  refine ⟨⟨‖c‖ * C, fun y => ?_⟩, ?_⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC y) (norm_nonneg c)
  · simpa only [Pi.smul_def, smul_eq_mul] using hf.2.const_smul c

private theorem duhamelD_generator (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (F G : ℝ → ℝ → ℂ) (hF : IsBUCOn T F) (hG : IsBUCOn T G) (x : ℝ) :
    duhamelD b (fun s y => F s y - (b : ℂ) * G s y) t x =
      duhamelD b F t x - (b : ℂ) * duhamelD b G t x := by
  have hpoint (s : ℝ) (hs : s ∈ Icc 0 t) :
      heatSG b (t - s) (fun y => F s y - (b : ℂ) * G s y) x =
        heatSG b (t - s) (F s) x - (b : ℂ) * heatSG b (t - s) (G s) x := by
    have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hsF := isBUC_slice hF hsT
    have hsG := isBUC_slice hG hsT
    have hsB := isBUC_complex_mul hsG (b : ℂ)
    have he := congrFun (heatSG_sub b (t - s) (F s) (fun y => (b : ℂ) * G s y)
      hsF.2.continuous hsB.2.continuous hsF.1 hsB.1) x
    simpa only [Pi.sub_def, heatSG_complex_mul] using he
  have hiF : IntervalIntegrable (fun s => heatSG b (t - s) (F s) x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_heatSG_forcing b T t ht F hF x
  have hiG : IntervalIntegrable (fun s => heatSG b (t - s) (G s) x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_heatSG_forcing b T t ht G hG x
  unfold duhamelD
  calc
    _ = ∫ s in (0 : ℝ)..t, heatSG b (t - s) (F s) x -
        (b : ℂ) * heatSG b (t - s) (G s) x := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      exact hpoint s hs
    _ = _ := by
      rw [intervalIntegral.integral_sub hiF (hiG.const_mul _),
        intervalIntegral.integral_const_mul]

private theorem isBUCOn_congr_on {T : ℝ} {F G : ℝ → ℝ → ℂ}
    (hF : IsBUCOn T F) (he : ∀ t ∈ Icc 0 T, ∀ x, F t x = G t x) : IsBUCOn T G := by
  rcases hF with ⟨⟨C, hC⟩, hUC⟩
  refine ⟨⟨C, fun t ht x => ?_⟩, ?_⟩
  · rw [← he t ht x]
    exact hC t ht x
  · exact hUC.congr fun q hq => he q.1 hq.1 q.2

private theorem heatSG_second_deriv (b t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℂ)
    (hf : IsC2BUC f) : iteratedDeriv 2 (heatSG b t f) = heatSG b t (iteratedDeriv 2 f) := by
  have hf₂ : IsBUC (deriv (deriv f)) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hf.2.2.2
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    deriv_heatSG b t ht f (hf.1.of_le (by norm_num)) hf.2.1 hf.2.2.1,
    deriv_heatSG b t ht (deriv f) hf.1.deriv' hf.2.2.1 hf₂,
    iteratedDeriv_succ, iteratedDeriv_one]

private theorem heatSG_spatial_regularity (b T : ℝ) (f : ℝ → ℂ)
    (hf : IsC2BUC f) : IsC2BUCOn T (fun t x => heatSG b t f x) := by
  refine ⟨?_, hf.2.1.isBUCOn_heatSG b T, ?_, ?_⟩
  · intro t ht
    obtain hp | he := lt_or_eq_of_le ht.1
    · obtain ⟨C, hC⟩ := hf.2.1.1
      exact (heatSG_smoothing b t hp f hf.2.1.2.continuous C hC).1
    · have hzero : heatSG b t f = f := by
        funext x
        simp only [← he, heatSG, lt_self_iff_false, ↓reduceIte]
      simpa only [hzero] using hf.1
  · apply isBUCOn_congr_on (hf.2.2.1.isBUCOn_heatSG b T)
    intro t ht x
    exact (congrFun (deriv_heatSG b t ht.1 f (hf.1.of_le (by norm_num))
      hf.2.1 hf.2.2.1) x).symm
  · apply isBUCOn_congr_on (hf.2.2.2.isBUCOn_heatSG b T)
    intro t ht x
    exact (congrFun (heatSG_second_deriv b t ht.1 f hf) x).symm

private theorem isC2BUCOn_add {T : ℝ} {F G : ℝ → ℝ → ℂ}
    (hF : IsC2BUCOn T F) (hG : IsC2BUCOn T G) :
    IsC2BUCOn T (fun t x => F t x + G t x) := by
  refine ⟨fun t ht => (hF.1 t ht).add (hG.1 t ht), isBUCOn_add hF.2.1 hG.2.1, ?_, ?_⟩
  · apply isBUCOn_congr_on (isBUCOn_add hF.2.2.1 hG.2.2.1)
    intro t ht x
    exact (deriv_fun_add ((hF.1 t ht).differentiable (by norm_num) x)
      ((hG.1 t ht).differentiable (by norm_num) x)).symm
  · apply isBUCOn_congr_on (isBUCOn_add hF.2.2.2 hG.2.2.2)
    intro t ht x
    exact (iteratedDeriv_fun_add (hF.1 t ht).contDiffAt (hG.1 t ht).contDiffAt).symm

private theorem duhamelD_second_deriv (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (G : ℝ → ℝ → ℂ) (hG : IsC2BUCOn T G) :
    iteratedDeriv 2 (duhamelD b G t) = duhamelD b (fun s => iteratedDeriv 2 (G s)) t := by
  have hG₂ : IsBUCOn T (fun s => deriv (deriv (G s))) := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using hG.2.2.2
  have hd₀ : deriv (duhamelD b G t) = duhamelD b (fun s => deriv (G s)) t := by
    funext x
    exact (duhamelD_space_deriv b T G hG.2.1 hG.2.2.1
      (fun s hs => (hG.1 s hs).of_le (by norm_num)) t ht x).deriv
  have hd₁ : deriv (duhamelD b (fun s => deriv (G s)) t) =
      duhamelD b (fun s => deriv (deriv (G s))) t := by
    funext x
    exact (duhamelD_space_deriv b T (fun s => deriv (G s)) hG.2.2.1 hG₂
      (fun s hs => (hG.1 s hs).deriv') t ht x).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd₀, hd₁]
  simp only [iteratedDeriv_succ, iteratedDeriv_zero]

/-- Lemma S2.5: for data smooth in `x`, `u = S_b(·)f + 𝒟_bG` is a classical solution of
`∂ₜu = ∂ₓ²u - bu + G` on `[0, T] × ℝ`. -/
theorem classical_regularity (b T : ℝ) (hT : 0 < T) (f : ℝ → ℂ) (hf : IsC2BUC f)
    (G : ℝ → ℝ → ℂ) (hG : IsC2BUCOn T G) :
    IsC2BUCOn T (fun t x ↦ heatSG b t f x + duhamelD b G t x) ∧
      ∀ t ∈ Set.Icc 0 T, ∀ x, HasDerivWithinAt (fun s ↦ heatSG b s f x + duhamelD b G s x)
        (iteratedDeriv 2 (fun y ↦ heatSG b t f y + duhamelD b G t y) x -
          (b : ℂ) * (heatSG b t f x + duhamelD b G t x) + G t x) (Set.Icc 0 T) t := by
  have _ := hT
  have hS := heatSG_spatial_regularity b T f hf
  have hD := duhamelD_spatial_regularity b T G hG
  refine ⟨isC2BUCOn_add hS hD, ?_⟩
  intro t ht x
  have hdS := heatSG_time_deriv b T f hf t ht x
  have hdD := duhamelD_time_deriv b T G hG t ht x
  have hlinS : heatSG b t (fun y => iteratedDeriv 2 f y - (b : ℂ) * f y) x =
      heatSG b t (iteratedDeriv 2 f) x - (b : ℂ) * heatSG b t f x := by
    have hbf := isBUC_complex_mul hf.2.1 (b : ℂ)
    have he := congrFun (heatSG_sub b t (iteratedDeriv 2 f) (fun y => (b : ℂ) * f y)
      hf.2.2.2.2.continuous hbf.2.continuous hf.2.2.2.1 hbf.1) x
    simpa only [Pi.sub_def, heatSG_complex_mul] using he
  have hlinD := duhamelD_generator b T t ht (fun s => iteratedDeriv 2 (G s)) G
    hG.2.2.2 hG.2.1 x
  have hadd := iteratedDeriv_fun_add (hS.1 t ht).contDiffAt (hD.1 t ht).contDiffAt
    (n := 2) (x := x)
  have hS₂ := congrFun (heatSG_second_deriv b t ht.1 f hf) x
  have hD₂ := congrFun (duhamelD_second_deriv b T t ht G hG) x
  convert hdS.add hdD using 1
  rw [hadd, hS₂, hD₂, hlinS, hlinD]
  ring

end InfiniteVolume.Stochastic
