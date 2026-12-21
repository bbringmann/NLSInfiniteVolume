module

public import InfiniteVolume.Stochastic.HeatKernel
public import InfiniteVolume.Coupling.Weighted
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# The massive heat semigroup

Section 2 of `docs/notes/stochastic-heat-langevin.md`. The carrier `X` (bounded uniformly continuous
functions), the semigroup `heatSG`, the Duhamel operator `duhamelD` and the mollifier (definitions),
and Lemma S2.3 for `heatSG` together with the `CE^θ` bound of `measure:lem-heat-CE`. The Duhamel
results of Lemma S2.4 are in `Duhamel`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

section Semigroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `f ∈ X = BUC(ℝ; E)`: bounded and uniformly continuous (§1.1, §C.1). -/
def IsBUC (f : ℝ → E) : Prop := (∃ C, ∀ x, ‖f x‖ ≤ C) ∧ UniformContinuous f

/-- `v ∈ C([0, T]; X)`: bounded and uniformly continuous on `[0, T] × ℝ` (§1.1). -/
def IsBUCOn (T : ℝ) (v : ℝ → ℝ → E) : Prop :=
  (∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, ‖v t x‖ ≤ C) ∧
    UniformContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (Set.Icc 0 T ×ˢ Set.univ)

/-- `S_b(t) f = e^{-bt} g_t * f` for `t > 0`, `S_b(t) f = f` for `t ≤ 0` (§1.1), pointwise for
every function (junk for non-integrable `f`). -/
def heatSG (b t : ℝ) (f : ℝ → E) (x : ℝ) : E :=
  if 0 < t then ∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) • f y else f x

/-- The Duhamel operator `𝒟_b G(t, x) = ∫_0^t (S_b(t - s) G(s))(x) ds` (Lemma S2.4, pointwise; an
oriented integral for `t < 0`, never used there). -/
def duhamelD (b : ℝ) (G : ℝ → ℝ → E) (t x : ℝ) : E :=
  ∫ s in (0 : ℝ)..t, heatSG b (t - s) (G s) x

/-- The fixed mollifier profile `ρ` (§1.1): a normalized smooth bump with support in `[-1, 1]`. -/
def molBump : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `ρ_ε(y) = ε⁻¹ ρ(y/ε)`. -/
def molKer (ε y : ℝ) : ℝ := ε⁻¹ * molBump.normed volume (y / ε)

/-- Spatial mollification `ρ_ε * f` (meaningful for `ε > 0`; every theorem assumes it). -/
def mollify (ε : ℝ) (f : ℝ → E) (x : ℝ) : E := ∫ y, molKer ε y • f (x - y)

end Semigroup

/-- `f ∈ X` of class `C²` with `f', f'' ∈ X` (Lemmas S2.3(d), S2.5). -/
def IsC2BUC (f : ℝ → ℂ) : Prop :=
  ContDiff ℝ 2 f ∧ IsBUC f ∧ IsBUC (deriv f) ∧ IsBUC (iteratedDeriv 2 f)

/-- `G, ∂ₓG, ∂ₓ²G ∈ C([0, T]; X)` (Lemma S2.5). -/
def IsC2BUCOn (T : ℝ) (G : ℝ → ℝ → ℂ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ContDiff ℝ 2 (G t)) ∧ IsBUCOn T G ∧ IsBUCOn T (fun t ↦ deriv (G t)) ∧
    IsBUCOn T (fun t ↦ iteratedDeriv 2 (G t))

section Translation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integrable_heatSG_kernel (b t x : ℝ) (ht : 0 < t) :
    Integrable (fun y : ℝ => Real.exp (-b * t) * gaussKer t (x - y)) := by
  have hmass : ∫ y, gaussKer t y = 1 := (gaussKer_spec t t ht ht).2.1
  have hbase : Integrable (gaussKer t) := by
    by_contra hnot
    rw [MeasureTheory.integral_undef hnot] at hmass
    norm_num at hmass
  have hshift : Integrable (fun y : ℝ => gaussKer t (x - y)) := by
    convert hbase.comp_add_left (-x) using 1
    funext y
    simp only [gaussKer, ite_eq_left ht]
    congr 1
    congr 1
    ring_nf
  exact hshift.const_mul (Real.exp (-b * t))

private theorem integral_gaussKer_shift (t x : ℝ) (ht : 0 < t) :
    ∫ y, gaussKer t (x - y) = 1 := by
  have heven (y : ℝ) : gaussKer t (x - y) = gaussKer t (y - x) := by
    simp only [gaussKer, ite_eq_left ht]
    congr 1
    congr 1
    ring_nf
  calc
    ∫ y, gaussKer t (x - y) = ∫ y, gaussKer t (y - x) :=
      integral_congr_ae (Filter.Eventually.of_forall heven)
    _ = ∫ y, gaussKer t y := by
      simpa only [sub_eq_add_neg] using
        (integral_add_right_eq_self (fun y : ℝ => gaussKer t y) (-x))
    _ = 1 := (gaussKer_spec t t ht ht).2.1

/-- Lemma S2.3(a): commutation with translations and mollification. -/
theorem heatSG_comp_add_right [CompleteSpace E] (b t a : ℝ) (f : ℝ → E) (x : ℝ) :
    heatSG b t (fun y ↦ f (y + a)) x = heatSG b t f (x + a) := by
  by_cases ht : 0 < t
  · calc
      heatSG b t (fun y ↦ f (y + a)) x =
          ∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) • f (y + a) := by
            simp [heatSG, ht]
      _ = ∫ y, (Real.exp (-b * t) * gaussKer t (x + a - y)) • f y := by
            simpa only [add_sub_add_right_eq_sub] using
              (integral_add_right_eq_self
                (fun y : ℝ => (Real.exp (-b * t) * gaussKer t (x + a - y)) • f y) a)
      _ = heatSG b t f (x + a) := by simp [heatSG, ht]
  · simp [heatSG, ht]

/-- Lemma S2.3(a): linearity. -/
theorem heatSG_sub [CompleteSpace E] (b t : ℝ) (f g : ℝ → E) (hf : Continuous f) (hg : Continuous g)
    (hfb : ∃ C, ∀ y, ‖f y‖ ≤ C) (hgb : ∃ C, ∀ y, ‖g y‖ ≤ C) :
    heatSG b t (f - g) = heatSG b t f - heatSG b t g := by
  funext x
  by_cases ht : 0 < t
  · rcases hfb with ⟨Cf, hCf⟩
    rcases hgb with ⟨Cg, hCg⟩
    have hf_int : Integrable (fun y : ℝ =>
        (Real.exp (-b * t) * gaussKer t (x - y)) • f y) := by
      apply (integrable_heatSG_kernel b t x ht).smul_bdd Cf
        hf.stronglyMeasurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall hCf
    have hg_int : Integrable (fun y : ℝ =>
        (Real.exp (-b * t) * gaussKer t (x - y)) • g y) := by
      apply (integrable_heatSG_kernel b t x ht).smul_bdd Cg
        hg.stronglyMeasurable.aestronglyMeasurable
      exact Filter.Eventually.of_forall hCg
    simp only [heatSG, ite_eq_left ht, Pi.sub_apply]
    calc
      ∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) • (f y - g y) =
          ∫ y, ((Real.exp (-b * t) * gaussKer t (x - y)) • f y -
            (Real.exp (-b * t) * gaussKer t (x - y)) • g y) := by
              congr 1
              funext y
              rw [smul_sub]
      _ = (∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) • f y) -
          ∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) • g y :=
            integral_sub hf_int hg_int
  · simp only [heatSG, ite_eq_right ht, Pi.sub_apply]

end Translation

/-- Lemma S2.3(a): `‖S_b(t) f‖ ≤ e^{-bt}‖f‖`. -/
theorem norm_heatSG_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b t : ℝ) (ht : 0 ≤ t) (f : ℝ → E) (hf : Continuous f) (C : ℝ)
    (hC : ∀ y, ‖f y‖ ≤ C) (x : ℝ) :
    ‖heatSG b t f x‖ ≤ Real.exp (-b * t) * C := by
  by_cases hpos : 0 < t
  · have hC0 : 0 ≤ C := (norm_nonneg (f x)).trans (hC x)
    have hφ : Integrable (fun y : ℝ => Real.exp (-b * t) * gaussKer t (x - y)) :=
      integrable_heatSG_kernel b t x hpos
    have hI : Integrable (fun y : ℝ =>
        (Real.exp (-b * t) * gaussKer t (x - y)) • f y) :=
      hφ.smul_bdd C hf.stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
    have hbound (y : ℝ) :
        ‖(Real.exp (-b * t) * gaussKer t (x - y)) • f y‖ ≤
          (Real.exp (-b * t) * gaussKer t (x - y)) * C := by
      have hnonneg : 0 ≤ Real.exp (-b * t) * gaussKer t (x - y) :=
        mul_nonneg (Real.exp_pos _).le ((gaussKer_spec t t hpos hpos).1 _).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      exact mul_le_mul_of_nonneg_left (hC y) hnonneg
    calc
      ‖heatSG b t f x‖ =
          ‖∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) • f y‖ := by
            simp [heatSG, hpos]
      _ ≤ ∫ y, ‖(Real.exp (-b * t) * gaussKer t (x - y)) • f y‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) * C :=
        integral_mono_ae hI.norm (hφ.mul_const C)
          (Filter.Eventually.of_forall hbound)
      _ = (∫ y, Real.exp (-b * t) * gaussKer t (x - y)) * C := by
        rw [integral_mul_const]
      _ = Real.exp (-b * t) * C := by
        rw [integral_const_mul, integral_gaussKer_shift t x hpos]
        ring
  · have ht0 : t = 0 := le_antisymm (le_of_not_gt hpos) ht
    rw [ht0]
    rw [heatSG]
    simp only [lt_irrefl, ite_false]
    rw [mul_zero, Real.exp_zero, one_mul]
    exact hC x

/-- Lemma S2.3(a): `S_b(t)` maps `X` to `X`. -/
theorem isBUC_heatSG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : IsBUC f) (b t : ℝ) : IsBUC (heatSG b t f) := by
  by_cases ht : 0 < t
  · rcases hf.1 with ⟨C, hC⟩
    let A : ℝ := Real.exp (-b * t)
    have hA : 0 < A := Real.exp_pos _
    refine ⟨⟨A * C, ?_⟩, ?_⟩
    · intro x
      simpa [A] using norm_heatSG_le b t ht.le f hf.2.continuous C hC x
    · apply Metric.uniformContinuous_iff.2
      intro ε hε
      obtain ⟨δ, hδ, hδ'⟩ :=
        (Metric.uniformContinuous_iff.1 hf.2) (ε / (2 * A))
          (div_pos hε (mul_pos (by norm_num) hA))
      refine ⟨δ, hδ, ?_⟩
      intro x y hxy
      let g : ℝ → E := fun z => f (z + (x - y)) - f z
      have hdist (z : ℝ) : dist (z + (x - y)) z = dist x y := by
        rw [dist_eq_norm, dist_eq_norm]
        congr 1
        ring_nf
      have hgb : ∀ z, ‖g z‖ ≤ ε / (2 * A) := by
        intro z
        apply le_of_lt
        simpa only [dist_eq_norm] using
          hδ' (a := z + (x - y)) (b := z) (by rw [hdist z]; exact hxy)
      have hgCont : Continuous g := by
        dsimp [g]
        exact (hf.2.continuous.comp (continuous_id.add continuous_const)).sub
          hf.2.continuous
      have heq : heatSG b t f x - heatSG b t f y = heatSG b t g y := by
        dsimp [g]
        have hsub := heatSG_sub b t (fun z => f (z + (x - y))) f
          (hf.2.continuous.comp (continuous_id.add continuous_const)) hf.2.continuous
          ⟨C, fun z => hC (z + (x - y))⟩ ⟨C, hC⟩
        have hsubY := congrArg (fun F : ℝ → E => F y) hsub
        change heatSG b t f x - heatSG b t f y =
          heatSG b t ((fun z => f (z + (x - y))) - f) y
        rw [hsubY]
        simp only [Pi.sub_apply]
        rw [heatSG_comp_add_right]
        rw [show y + (x - y) = x by ring_nf]
      have hsmall : A * (ε / (2 * A)) < ε := by
        field_simp [ne_of_gt hA]
        linarith
      rw [dist_eq_norm]
      calc
        ‖heatSG b t f x - heatSG b t f y‖ = ‖heatSG b t g y‖ := by rw [heq]
        _ ≤ A * (ε / (2 * A)) := by
          simpa [A] using
            norm_heatSG_le b t ht.le g hgCont (ε / (2 * A)) hgb y
        _ < ε := hsmall
  · have hEq : heatSG b t f = f := by
      funext x
      simp [heatSG, ht]
    rw [hEq]
    exact hf

/-- The semigroup satisfies the pointwise norm inequality. -/
theorem norm_heatSG_le_heatSG_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b t : ℝ) (f : ℝ → E) (hf : Continuous f)
    (hfb : ∃ C, ∀ y, ‖f y‖ ≤ C) (x : ℝ) :
    ‖heatSG b t f x‖ ≤ heatSG b t (fun y ↦ ‖f y‖) x := by
  by_cases ht : 0 < t
  · rcases hfb with ⟨C, hC⟩
    have hφ : Integrable (fun y : ℝ => Real.exp (-b * t) * gaussKer t (x - y)) :=
      integrable_heatSG_kernel b t x ht
    have hf_int : Integrable (fun y : ℝ =>
        (Real.exp (-b * t) * gaussKer t (x - y)) • f y) :=
      hφ.smul_bdd C hf.stronglyMeasurable.aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
    have hnorm : ∀ y : ℝ, ‖‖f y‖‖ ≤ C := by
      intro y
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg (f y))]
      exact hC y
    have hn_int : Integrable (fun y : ℝ =>
        (Real.exp (-b * t) * gaussKer t (x - y)) * ‖f y‖) := by
      apply hφ.smul_bdd C (hf.norm.stronglyMeasurable.aestronglyMeasurable)
      exact Filter.Eventually.of_forall hnorm
    have heq (y : ℝ) :
        ‖(Real.exp (-b * t) * gaussKer t (x - y)) • f y‖ =
          (Real.exp (-b * t) * gaussKer t (x - y)) * ‖f y‖ := by
      have hnonneg : 0 ≤ Real.exp (-b * t) * gaussKer t (x - y) :=
        mul_nonneg (Real.exp_pos _).le ((gaussKer_spec t t ht ht).1 _).le
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    rw [heatSG, ite_eq_left ht, heatSG, ite_eq_left ht]
    calc
      ‖∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) • f y‖ ≤
          ∫ y, ‖(Real.exp (-b * t) * gaussKer t (x - y)) • f y‖ :=
        norm_integral_le_integral_norm _
      _ = ∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) * ‖f y‖ :=
        integral_congr_ae (Filter.Eventually.of_forall heq)
      _ = ∫ y, (Real.exp (-b * t) * gaussKer t (x - y)) • ‖f y‖ := rfl
  · rw [heatSG, ite_eq_right ht, heatSG, ite_eq_right ht]

/-- Lemma S2.3(a): positivity and `|S_b(t) f| ≤ S_b(t)|f|`. -/
theorem heatSG_nonneg (b t : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hfb : ∃ C, ∀ y, |f y| ≤ C) (hf0 : ∀ y, 0 ≤ f y) (x : ℝ) :
    0 ≤ heatSG b t f x := by
  have _hf := hf
  by_cases ht : 0 < t
  · rcases hfb with ⟨_, _⟩
    rw [heatSG, ite_eq_left ht]
    apply integral_nonneg
    intro y
    change 0 ≤ (Real.exp (-b * t) * gaussKer t (x - y)) • f y
    rw [smul_eq_mul]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      ((gaussKer_spec t t ht ht).1 _).le) (hf0 y)
  · rw [heatSG, ite_eq_right ht]
    exact hf0 x

/-- Lemma S2.3(b): periodicity and the periodic kernel. -/
theorem heatSG_periodic (b t M : ℝ) (hM : 0 < M) (ht : 0 < t) (f : ℝ → ℂ) (hf : Continuous f)
    (hfp : Function.Periodic f (2 * Real.pi * M)) :
    Function.Periodic (heatSG b t f) (2 * Real.pi * M) ∧ ∀ x, heatSG b t f x =
      (Real.exp ((1 - b) * t) : ℂ) *
        ∫ y in -(Real.pi * M)..Real.pi * M, (perHeat M t x y : ℂ) * f y := by
  constructor
  · intro x
    rw [← heatSG_comp_add_right]
    have heq : (fun y => f (y + 2 * Real.pi * M)) = f := funext hfp
    rw [heq]
  · intro x
    have hfb : ∃ C, ∀ y, ‖f y‖ ≤ C := by
      obtain ⟨C, hC⟩ :=
        (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi * M)).exists_bound_of_continuousOn
          hf.continuousOn
      refine ⟨C, fun y => ?_⟩
      obtain ⟨z, hz, heq⟩ := hfp.exists_mem_Ico₀ (by positivity) y
      rw [heq]
      exact hC z ⟨hz.1, hz.2.le⟩
    rw [← integral_qKer_mul_eq_perHeat M t x hM ht f hf.measurable hfb hfp,
      ← integral_const_mul, heatSG, ite_eq_left ht]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [Complex.real_smul]
    simp only [qKer, Complex.ofReal_mul]
    have he : Real.exp ((1 - b) * t) * Real.exp (-t) = Real.exp (-b * t) := by
      rw [← Real.exp_add]
      congr 1
      ring
    conv_rhs => rw [← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul, he]

open scoped Convolution

private theorem convolution_assoc_bounded {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (a b : ℝ → ℝ) (ha : Integrable a) (hb : Integrable b)
    (f : ℝ → E) (hf : Continuous f) (hfb : ∃ C, ∀ y, ‖f y‖ ≤ C) (x : ℝ) :
    (((a ⋆[ContinuousLinearMap.mul ℝ ℝ] b) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x) =
      (a ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
        (b ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)) x := by
  obtain ⟨C, hC⟩ := hfb
  apply convolution_assoc' (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (fun r s z => mul_smul r s z)
  · exact ha.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hb
  · apply Filter.Eventually.of_forall
    intro y
    exact hb.smul_bdd C
      (hf.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun z => hC (y - z))
  · have hi := (ha.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hb).smul_bdd C
      (hf.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p : ℝ × ℝ => hC (x - p.1))
    change Integrable (fun p : ℝ × ℝ => (a p.2 * b (p.1 - p.2)) • f (x - p.1))
      (volume.prod volume) at hi
    simpa only [Function.uncurry_def, ContinuousLinearMap.lsmul_apply, mul_smul] using hi

private theorem heatSG_eq_convolution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (b t : ℝ) (ht : 0 < t) (f : ℝ → E) :
    heatSG b t f = (fun y => Real.exp (-b * t) * gaussKer t y) ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ] f := by
  funext x
  rw [heatSG, ite_eq_left ht, convolution_lsmul_swap (μ := (volume : Measure ℝ))]

private theorem heatSG_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : ℝ) (f : ℝ → E) : heatSG b 0 f = f := by
  funext x
  exact ite_eq_right (by norm_num)

/-- Lemma S2.3(a): the semigroup law. -/
theorem heatSG_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (f : ℝ → E) (hf : Continuous f)
    (hfb : ∃ C, ∀ y, ‖f y‖ ≤ C) : heatSG b (t + s) f = heatSG b t (heatSG b s f) := by
  by_cases hs0 : s = 0
  · simp only [hs0, add_zero, heatSG_zero]
  by_cases ht0 : t = 0
  · simp only [ht0, zero_add, heatSG_zero]
  have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let K : ℝ → ℝ → ℝ := fun r y => Real.exp (-b * r) * gaussKer r y
  have hi (r : ℝ) (hr : 0 < r) : Integrable (K r) := by
    convert integrable_heatSG_kernel b r 0 hr using 1
    ext y
    simp only [K, zero_sub, gaussKer, neg_sq]
  have hconv : (K t ⋆[ContinuousLinearMap.mul ℝ ℝ] K s) = K (t + s) := by
    funext x
    rw [convolution_mul_swap (μ := (volume : Measure ℝ))]
    calc
      ∫ y, K t (x - y) * K s y = (Real.exp (-b * t) * Real.exp (-b * s)) *
          ∫ y, gaussKer t (x - y) * gaussKer s y := by
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [] with y
        dsimp [K]
        ring
      _ = K (t + s) x := by
        rw [(gaussKer_spec t s htpos hspos).2.2 x, ← Real.exp_add]
        dsimp [K]
        rw [show -b * t + -b * s = -b * (t + s) by ring]
  rw [heatSG_eq_convolution b (t + s) (add_pos htpos hspos),
    heatSG_eq_convolution b t htpos, heatSG_eq_convolution b s hspos]
  funext x
  change (K (t + s) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f) x =
    (K t ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      (K s ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)) x
  rw [← hconv]
  exact convolution_assoc_bounded (K t) (K s) (hi t htpos) (hi s hspos) f hf hfb x

theorem deriv_heatSG (b t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℂ) (hf : ContDiff ℝ 1 f)
    (hf0 : IsBUC f) (hf1 : IsBUC (deriv f)) :
    deriv (heatSG b t f) = heatSG b t (deriv f) := by
  by_cases ht0 : t = 0
  · simp only [ht0, heatSG_zero]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  rw [heatSG_eq_convolution b t htpos, heatSG_eq_convolution b t htpos]
  let K : ℝ → ℝ := fun y => Real.exp (-b * t) * gaussKer t y
  have hK : Integrable K := by
    convert integrable_heatSG_kernel b t 0 htpos using 1
    ext y
    simp only [K, zero_sub, gaussKer, neg_sq]
  obtain ⟨C0, hC0⟩ := hf0.1
  obtain ⟨C1, hC1⟩ := hf1.1
  funext x
  change deriv (fun z => ∫ y, K y • f (z - y)) x = ∫ y, K y • deriv f (x - y)
  have hmeas : ∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun y => K y • f (z - y)) :=
    Filter.Eventually.of_forall fun z =>
      hK.aestronglyMeasurable.smul (hf.continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hi : Integrable (fun y => K y • f (x - y)) :=
    hK.smul_bdd C0 (hf.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hC0 (x - y))
  have hmeas' : AEStronglyMeasurable (fun y => K y • deriv f (x - y)) :=
    hK.aestronglyMeasurable.smul (hf1.2.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hb : ∀ᵐ y, ∀ z ∈ (Set.univ : Set ℝ),
      ‖K y • deriv f (z - y)‖ ≤ |K y| * C1 := by
    apply Filter.Eventually.of_forall
    intro y z _
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC1 (z - y)) (abs_nonneg _)
  have hd : ∀ᵐ y, ∀ z ∈ (Set.univ : Set ℝ),
      HasDerivAt (fun z => K y • f (z - y)) (K y • deriv f (z - y)) z := by
    apply Filter.Eventually.of_forall
    intro y z _
    have hdf := (hf.differentiable one_ne_zero (z - y)).hasDerivAt
    have h := (hdf.scomp z ((hasDerivAt_id' z).sub_const y)).const_smul (K y)
    change HasDerivAt (fun z => K y • f (z - y)) (K y • (1 : ℝ) • deriv f (z - y)) z at h
    simpa only [one_smul] using h
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Set.univ) Filter.univ_mem hmeas hi hmeas' hb (hK.norm.mul_const C1) hd
  exact h.2.deriv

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

theorem heatSG_mollify {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b t ε : ℝ) (hε : 0 < ε) (f : ℝ → E) (hf : Continuous f)
    (hfb : ∃ C, ∀ y, ‖f y‖ ≤ C) : mollify ε (heatSG b t f) = heatSG b t (mollify ε f) := by
  by_cases ht : 0 < t
  · have hiK : Integrable (fun y => Real.exp (-b * t) * gaussKer t y) := by
      convert integrable_heatSG_kernel b t 0 ht using 1
      ext y
      simp only [zero_sub, gaussKer, neg_sq]
    have hiφ : Integrable (molKer ε) :=
      (contDiff_molKer ε 0).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_molKer ε hε)
    have hcomm : (molKer ε ⋆[ContinuousLinearMap.mul ℝ ℝ]
        (fun y => Real.exp (-b * t) * gaussKer t y)) =
        ((fun y => Real.exp (-b * t) * gaussKer t y) ⋆[ContinuousLinearMap.mul ℝ ℝ] molKer ε) := by
      apply convolution_symm (ContinuousLinearMap.mul ℝ ℝ)
      exact ContinuousLinearMap.flip_mul
    rw [heatSG_eq_convolution b t ht, heatSG_eq_convolution b t ht]
    change (molKer ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
      ((fun y => Real.exp (-b * t) * gaussKer t y) ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f)) =
        ((fun y => Real.exp (-b * t) * gaussKer t y) ⋆[ContinuousLinearMap.lsmul ℝ ℝ]
          (molKer ε ⋆[ContinuousLinearMap.lsmul ℝ ℝ] f))
    funext x
    rw [← convolution_assoc_bounded _ _ hiφ hiK f hf hfb x, hcomm,
      convolution_assoc_bounded _ _ hiK hiφ f hf hfb x]
  · have heq (g : ℝ → E) : heatSG b t g = g := by
      funext x
      exact ite_eq_right ht
    rw [heq, heq]

private theorem continuous_perHeat_pair (M t : ℝ) (hM : 0 < M) (ht : 0 < t) :
    Continuous (fun p : ℝ × ℝ => perHeat M t p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  have h := (perHeat_spec M hM).1 (t, p) ⟨ht, mem_univ _⟩
  have h' := h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have hg : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => (t, q)) p := by fun_prop
  exact (h'.comp p hg).continuousAt

private theorem coeff_eq_centered (M : ℝ) (hM : 0 < M) (f : ℝ → ℂ)
    (hfp : Function.Periodic f (2 * Real.pi * M)) (k : ℤ) :
    Periodic.coeff M k f = ∫ x in -(Real.pi * M)..Real.pi * M,
      f x * starRingEnd ℂ (Periodic.mode M k x) := by
  have hp : Function.Periodic (fun x => f x * starRingEnd ℂ (Periodic.mode M k x))
      (2 * Real.pi * M) := by
    intro x
    change f (x + 2 * Real.pi * M) * starRingEnd ℂ (Periodic.mode M k (x + 2 * Real.pi * M)) = _
    rw [hfp x, Periodic.periodic_mode M hM k x]
  have h := hp.intervalIntegral_add_eq 0 (-(Real.pi * M))
  simpa only [Periodic.coeff, zero_add,
    show -(Real.pi * M) + 2 * Real.pi * M = Real.pi * M by ring] using h

/-- Lemma S2.3(b): the Fourier multiplier `e^{-t⟨n⟩²}` of `S(t) = S_1(t)` on `C_{per,M}`. -/
theorem coeff_heatSG (M t : ℝ) (hM : 0 < M) (ht : 0 ≤ t) (f : ℝ → ℂ) (hf : Continuous f)
    (hfp : Function.Periodic f (2 * Real.pi * M)) (k : ℤ) :
    Periodic.coeff M k (heatSG 1 t f) =
      (Real.exp (-t * jp (k / M) ^ 2) : ℂ) * Periodic.coeff M k f := by
  by_cases ht0 : t = 0
  · simp only [ht0, heatSG_zero, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let a := -(Real.pi * M)
  let b := Real.pi * M
  have hab : a ≤ b := by
    dsimp [a, b]
    have hp : 0 < Real.pi * M := by positivity
    linarith
  let F : ℝ → ℝ → ℂ := fun x y => (perHeat M t x y : ℂ) * f y *
    starRingEnd ℂ (Periodic.mode M k x)
  have hFc : Continuous (Function.uncurry F) := by
    exact ((Complex.continuous_ofReal.comp (continuous_perHeat_pair M t hM htpos)).mul
      (hf.comp continuous_snd)).mul ((Periodic.mode M k).continuous.comp continuous_fst).star
  have hFi : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc a b))) := by
    rw [Measure.prod_restrict]
    exact (hFc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hswap : (∫ x in a..b, ∫ y in a..b, F x y) = ∫ y in a..b, ∫ x in a..b, F x y := by
    simp only [intervalIntegral.integral_of_le hab]
    exact integral_integral_swap hFi
  rw [coeff_eq_centered M hM _ (heatSG_periodic 1 t M hM htpos f hf hfp).1 k]
  calc
    _ = ∫ x in a..b, ∫ y in a..b, F x y := by
      apply intervalIntegral.integral_congr
      intro x _
      change heatSG 1 t f x * starRingEnd ℂ (Periodic.mode M k x) = _
      rw [(heatSG_periodic 1 t M hM htpos f hf hfp).2 x]
      norm_num only [sub_self, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
      rw [← intervalIntegral.integral_mul_const]
    _ = ∫ y in a..b, ∫ x in a..b, F x y := hswap
    _ = ∫ y in a..b, (Real.exp (-t * jp (k / M) ^ 2) : ℂ) *
        (f y * starRingEnd ℂ (Periodic.mode M k y)) := by
      apply intervalIntegral.integral_congr
      intro y _
      calc
        ∫ x in a..b, F x y = f y * ∫ x in a..b,
            (perHeat M t y x : ℂ) * starRingEnd ℂ (Periodic.mode M k x) := by
          rw [← intervalIntegral.integral_const_mul]
          apply intervalIntegral.integral_congr
          intro x _
          dsimp [F]
          rw [(perHeat_spec M hM).2.2.1 t x y]
          ring
        _ = _ := by
          rw [(perHeat_fourier M t y hM htpos).1 k]
          ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, coeff_eq_centered M hM f hfp k]

private theorem contDiff_gaussKer (t : ℝ) (ht : 0 < t) (k : ℕ) :
    ContDiff ℝ k (gaussKer t) := by
  have heq : gaussKer t = fun w : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(w ^ 2) / (4 * t)) := funext fun _ => ite_eq_left ht
  rw [heq]
  fun_prop

private theorem continuous_gaussDeriv (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Continuous (iteratedDeriv k (gaussKer t)) :=
  (contDiff_gaussKer t ht k).continuous_iteratedDeriv k le_rfl

private theorem hasDerivAt_gaussDeriv (k : ℕ) (t x : ℝ) (ht : 0 < t) :
    HasDerivAt (iteratedDeriv k (gaussKer t)) (iteratedDeriv (k + 1) (gaussKer t) x) x := by
  simpa only [iteratedDeriv_succ] using
    (((contDiff_gaussKer t ht (k + 1)).differentiable_iteratedDeriv k
      (by exact_mod_cast Nat.lt_succ_self k)) x).hasDerivAt

private theorem integrable_gaussDeriv (k : ℕ) (t : ℝ) (ht : 0 < t) :
    Integrable (iteratedDeriv k (gaussKer t)) := by
  obtain ⟨C, _, hC⟩ := abs_iteratedDeriv_gaussKer_le k
  apply Integrable.mono' ((integrable_exp_neg_mul_sq
    (by positivity : 0 < 1 / (8 * t))).const_mul (C * t ^ (-((1 + k : ℝ) / 2))))
    (continuous_gaussDeriv k t ht).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro y
  have heq : -(1 / (8 * t)) * y ^ 2 = -(y ^ 2) / (8 * t) := by ring
  simpa only [Real.norm_eq_abs, heq] using hC t y ht

private theorem gaussian_local_translate_bound (t x z y : ℝ) (ht : 0 < t)
    (hz : z ∈ Metric.ball x 1) :
    Real.exp (-((z - y) ^ 2) / (8 * t)) ≤
      Real.exp ((|x| + 1) ^ 2 / (8 * t)) * Real.exp (-(y ^ 2) / (16 * t)) := by
  have hz' : |z| ≤ |x| + 1 := by
    have hdist : |z - x| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hz
    calc
      |z| = |z - x + x| := by ring_nf
      _ ≤ |z - x| + |x| := abs_add_le _ _
      _ ≤ _ := by linarith
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 16 * t)).mp
  field_simp
  have hsq : z ^ 2 ≤ (|x| + 1) ^ 2 := by
    nlinarith [sq_abs z, mul_self_le_mul_self (abs_nonneg z) hz']
  nlinarith [hsq, sq_nonneg (z - y / 2)]

private theorem hasDerivAt_gaussian_integral (b t : ℝ) (ht : 0 < t) (f : ℝ → ℂ)
    (hf : Continuous f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) (k : ℕ) (x : ℝ) :
    HasDerivAt (fun z => ∫ y, (Real.exp (-b * t) * iteratedDeriv k (gaussKer t) (z - y)) • f y)
      (∫ y, (Real.exp (-b * t) * iteratedDeriv (k + 1) (gaussKer t) (x - y)) • f y) x := by
  let F : ℕ → ℝ → ℝ → ℂ := fun j z y =>
    (Real.exp (-b * t) * iteratedDeriv j (gaussKer t) (z - y)) • f y
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  have hi (j : ℕ) (z : ℝ) : Integrable (F j z) := by
    exact ((integrable_gaussDeriv j t ht).comp_sub_left z).const_mul
      (Real.exp (-b * t)) |>.smul_bdd C hf.aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
  obtain ⟨D, hD, hbound⟩ := abs_iteratedDeriv_gaussKer_le (k + 1)
  let B : ℝ := Real.exp (-b * t) * D * t ^ (-((1 + ((k + 1 : ℕ) : ℝ)) / 2)) *
    Real.exp ((|x| + 1) ^ 2 / (8 * t)) * C
  have hbound' : ∀ᵐ y, ∀ z ∈ Metric.ball x 1,
      ‖F (k + 1) z y‖ ≤ B * Real.exp (-(1 / (16 * t)) * y ^ 2) := by
    apply Filter.Eventually.of_forall
    intro y z hz
    change ‖(Real.exp (-b * t) * iteratedDeriv (k + 1) (gaussKer t) (z - y)) • f y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (Real.exp (-b * t) *
          (D * t ^ (-((1 + ((k + 1 : ℕ) : ℝ)) / 2)) * Real.exp (-((z - y) ^ 2) / (8 * t)))) * C :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hbound t (z - y) ht) (Real.exp_pos _).le)
          (hC y) (norm_nonneg _) (by positivity)
      _ ≤ (Real.exp (-b * t) *
          (D * t ^ (-((1 + ((k + 1 : ℕ) : ℝ)) / 2)) *
            (Real.exp ((|x| + 1) ^ 2 / (8 * t)) * Real.exp (-(y ^ 2) / (16 * t))))) * C := by
        apply mul_le_mul_of_nonneg_right _ hC0
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact gaussian_local_translate_bound t x z y ht hz
      _ = _ := by dsimp [B]; ring_nf
  have hd : ∀ᵐ y, ∀ z ∈ Metric.ball x 1,
      HasDerivAt (fun z => F k z y) (F (k + 1) z y) z := by
    apply Filter.Eventually.of_forall
    intro y z _
    have h := (((hasDerivAt_gaussDeriv k t (z - y) ht).comp z
      ((hasDerivAt_id' z).sub_const y)).const_mul (Real.exp (-b * t))).smul_const (f y)
    simpa only [F, Function.comp_def, mul_one] using h
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall fun z => (hi k z).aestronglyMeasurable) (hi k x)
      (hi (k + 1) x).aestronglyMeasurable hbound'
        ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (16 * t))).const_mul B) hd
  exact h.2

/-- Lemma S2.3(c): smoothing, `‖∂ₓS_b(t)f‖ ≤ e^{-bt}(πt)^{-1/2}‖f‖`, and `∂ₓS_b(t)f = S_b(t)f'`. -/
theorem heatSG_smoothing (b t : ℝ) (ht : 0 < t) (f : ℝ → ℂ) (hf : Continuous f) (C : ℝ)
    (hC : ∀ y, ‖f y‖ ≤ C) :
    ContDiff ℝ 2 (heatSG b t f) ∧
      ∀ x, ‖deriv (heatSG b t f) x‖ ≤
        Real.exp (-b * t) * (Real.pi * t) ^ (-(1 / 2 : ℝ)) * C := by
  let F : ℕ → ℝ → ℂ := fun j x =>
    ∫ y, (Real.exp (-b * t) * iteratedDeriv j (gaussKer t) (x - y)) • f y
  have hd (j : ℕ) (x : ℝ) : HasDerivAt (F j) (F (j + 1) x) x :=
    hasDerivAt_gaussian_integral b t ht f hf C hC j x
  have hder (j : ℕ) : deriv (F j) = F (j + 1) := funext fun x => (hd j x).deriv
  have hdiff (j : ℕ) : Differentiable ℝ (F j) := fun x => (hd j x).differentiableAt
  have hzero : heatSG b t f = F 0 := by
    funext x
    rw [heatSG, ite_eq_left ht]
    simp only [F, iteratedDeriv_zero]
  have h1 : ContDiff ℝ 1 (F 1) := by
    apply contDiff_one_iff_deriv.mpr
    exact ⟨hdiff 1, by rw [hder]; exact (hdiff 2).continuous⟩
  constructor
  · rw [hzero]
    change ContDiff ℝ ((1 : WithTop ℕ∞) + 1) (F 0)
    apply contDiff_succ_iff_deriv.mpr
    exact ⟨hdiff 0, by simp, by rw [hder]; exact h1⟩
  · intro x
    rw [hzero, hder]
    simp only [F, zero_add, iteratedDeriv_one]
    have hi : Integrable (fun y => |deriv (gaussKer t) (x - y)|) := by
      simpa only [iteratedDeriv_one, Real.norm_eq_abs] using
        ((integrable_gaussDeriv 1 t ht).comp_sub_left x).norm
    calc
      _ ≤ ∫ y, (Real.exp (-b * t) * |deriv (gaussKer t) (x - y)|) * C := by
        apply norm_integral_le_of_norm_le ((hi.const_mul _).mul_const C)
        apply Filter.Eventually.of_forall
        intro y
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (hC y) (by positivity)
      _ = _ := by
        rw [integral_mul_const, integral_const_mul,
          integral_sub_left_eq_self (fun y : ℝ => |deriv (gaussKer t) y|),
          (integral_abs_deriv_gaussKer t ht).1]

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

private def bucTranslate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : IsBUC f) (a : ℝ) : ℝ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f (x - a))
    (hf.2.continuous.comp (continuous_id.sub continuous_const)) hf.1.choose
      (fun x => hf.1.choose_spec (x - a))

private theorem uniformContinuous_bucTranslate {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (hf : IsBUC f) : UniformContinuous (bucTranslate f hf) := by
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuous_iff.mp hf.2 (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun a b hab => ?_⟩
  have hbound : dist (bucTranslate f hf a) (bucTranslate f hf b) ≤ ε / 2 := by
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro x
    have heq : dist (x - a) (x - b) = dist a b := by
      rw [Real.dist_eq, Real.dist_eq]
      rw [show x - a - (x - b) = -(a - b) by ring, abs_neg]
    exact (hδ' (by rw [heq]; exact hab)).le
  exact hbound.trans_lt (by linarith)

private theorem exists_continuous_heatSG_lift {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) (hf : IsBUC f) (b : ℝ) :
    ∃ S : ℝ → ℝ →ᵇ E, Continuous S ∧ ∀ t, 0 ≤ t → ∀ x, S t x = heatSG b t f x := by
  let τ := bucTranslate f hf
  have hτ : Continuous τ := (uniformContinuous_bucTranslate f hf).continuous
  let C := hf.1.choose
  have hC (x : ℝ) : ‖f x‖ ≤ C := hf.1.choose_spec x
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  have hτbound (a : ℝ) : ‖τ a‖ ≤ C := by
    apply (BoundedContinuousFunction.norm_le hC0).mpr
    intro x
    exact hC (x - a)
  have hg : Integrable (gaussKer 1) := by
    simpa only [iteratedDeriv_zero] using integrable_gaussDeriv 0 1 zero_lt_one
  have hgpos (y : ℝ) : 0 < gaussKer 1 y := (gaussKer_spec 1 1 zero_lt_one zero_lt_one).1 y
  let F : ℝ → ℝ → ℝ →ᵇ E := fun t y => gaussKer 1 y • τ (Real.sqrt t * y)
  have hi (t : ℝ) : Integrable (F t) := hg.smul_bdd C
    (hτ.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hτbound (Real.sqrt t * y))
  have hcont : Continuous (fun t => ∫ y, F t y) := by
    refine continuous_of_dominated (fun t => (hi t).aestronglyMeasurable) ?_ (hg.mul_const C) ?_
    · intro t
      apply Filter.Eventually.of_forall
      intro y
      change ‖gaussKer 1 y • τ (Real.sqrt t * y)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hgpos y)]
      exact mul_le_mul_of_nonneg_left (hτbound _) (hgpos y).le
    · apply Filter.Eventually.of_forall
      intro y
      exact (hτ.comp (Real.continuous_sqrt.mul continuous_const)).const_smul (gaussKer 1 y)
  let S : ℝ → ℝ →ᵇ E := fun t => Real.exp (-b * t) • ∫ y, F t y
  refine ⟨S, (by exact (by fun_prop : Continuous fun t : ℝ => Real.exp (-b * t)).smul hcont), ?_⟩
  intro t ht x
  have heval : S t x = Real.exp (-b * t) • ∫ y, gaussKer 1 y •
      f (x - Real.sqrt t * y) := by
    change (Real.exp (-b * t) • ∫ y, F t y) x = _
    rw [smul_apply]
    have h := (BoundedContinuousFunction.evalCLM ℝ x).integral_comp_comm (hi t)
    change (∫ y, (F t y) x) = (∫ y, F t y) x at h
    rw [← h]
    rfl
  rw [heval]
  by_cases ht0 : t = 0
  · subst t
    simp only [mul_zero, Real.exp_zero, one_smul, Real.sqrt_zero, zero_mul,
      sub_zero, integral_smul_const, (gaussKer_spec 1 1 zero_lt_one zero_lt_one).2.1,
        one_smul, heatSG_zero]
  · exact (heatSG_scaled b t (lt_of_le_of_ne ht (Ne.symm ht0)) f x).symm

/-- Lemma S2.3(a): joint continuity, `(t, x) ↦ S_b(t) f(x) ∈ C([0, T]; X)` for `f ∈ X`. -/
theorem IsBUC.isBUCOn_heatSG {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} (hf : IsBUC f) (b T : ℝ) :
    IsBUCOn T (fun t x ↦ heatSG b t f x) := by
  obtain ⟨S, hS, hrep⟩ := exists_continuous_heatSG_lift f hf b
  obtain ⟨C, hC⟩ := hf.1
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  let A : ℝ := Real.exp (|b| * |T|)
  have hA : 0 < A := Real.exp_pos _
  have hexp (s : ℝ) (hs : s ∈ Set.Icc 0 T) : Real.exp (-b * s) ≤ A := by
    apply Real.exp_le_exp.mpr
    exact (mul_le_mul_of_nonneg_right (neg_le_abs b) hs.1).trans
      (mul_le_mul_of_nonneg_left (hs.2.trans (le_abs_self T)) (abs_nonneg b))
  refine ⟨⟨A * C, fun s hs x => ?_⟩, ?_⟩
  · exact (norm_heatSG_le b s hs.1 f hf.2.continuous C hC x).trans
      (mul_le_mul_of_nonneg_right (hexp s hs) hC0)
  · apply Metric.uniformContinuousOn_iff.mpr
    intro ε hε
    have hSu : UniformContinuousOn S (Set.Icc 0 T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hS.continuousOn
    obtain ⟨δt, hδt, htime⟩ := Metric.uniformContinuousOn_iff.mp hSu (ε / 2) (by positivity)
    let η : ℝ := ε / (4 * A)
    have hη : 0 < η := by dsimp [η]; positivity
    obtain ⟨δx, hδx, hspace⟩ := Metric.uniformContinuous_iff.mp hf.2 η hη
    have hsp (s : ℝ) (hs : s ∈ Set.Icc 0 T) (x y : ℝ) (hxy : dist x y < δx) :
        dist (heatSG b s f x) (heatSG b s f y) < ε / 2 := by
      let g : ℝ → E := fun z => f (z + (x - y)) - f z
      have hgb (z : ℝ) : ‖g z‖ ≤ η := by
        have heq : dist (z + (x - y)) z = dist x y := by
          rw [Real.dist_eq, Real.dist_eq]
          congr 1
          ring
        have h := hspace (a := z + (x - y)) (b := z) (by rw [heq]; exact hxy)
        simpa only [dist_eq_norm, g] using h.le
      have hgc : Continuous g :=
        (hf.2.continuous.comp (continuous_id.add continuous_const)).sub hf.2.continuous
      have heq : heatSG b s f x - heatSG b s f y = heatSG b s g y := by
        have h := congrFun (heatSG_sub b s (fun z => f (z + (x - y))) f
          (hf.2.continuous.comp (continuous_id.add continuous_const)) hf.2.continuous
          ⟨C, fun z => hC (z + (x - y))⟩ ⟨C, hC⟩) y
        simp only [Pi.sub_apply] at h
        rw [heatSG_comp_add_right, show y + (x - y) = x by ring] at h
        exact h.symm
      rw [dist_eq_norm, heq]
      calc
        _ ≤ Real.exp (-b * s) * η := norm_heatSG_le b s hs.1 g hgc η hgb y
        _ ≤ A * η := mul_le_mul_of_nonneg_right (hexp s hs) hη.le
        _ < ε / 2 := by dsimp [η]; field_simp; linarith
    refine ⟨min δt δx, lt_min hδt hδx, ?_⟩
    intro p hp q hq hpq
    have hpt : dist p.1 q.1 < δt :=
      (le_max_left _ _).trans_lt (hpq.trans_le (min_le_left δt δx))
    have hpx : dist p.2 q.2 < δx :=
      (le_max_right _ _).trans_lt (hpq.trans_le (min_le_right δt δx))
    have hpoint : dist (heatSG b p.1 f p.2) (heatSG b q.1 f p.2) < ε / 2 := by
      rw [← hrep p.1 hp.1.1 p.2, ← hrep q.1 hq.1.1 p.2]
      exact (BoundedContinuousFunction.dist_coe_le_dist p.2).trans_lt
        (htime p.1 hp.1 q.1 hq.1 hpt)
    exact (dist_triangle _ (heatSG b q.1 f p.2) _).trans_lt
      (by linarith [hpoint, hsp q.1 hq.1 p.2 q.2 hpx])

private theorem uniform_time_gaussDeriv_bound (k : ℕ) (t : ℝ) (ht : 0 < t) :
    ∃ D : ℝ, 0 < D ∧ ∀ r ∈ Metric.ball t (t / 2), ∀ w : ℝ,
      |iteratedDeriv k (gaussKer r) w| ≤ D * Real.exp (-(w ^ 2) / (16 * t)) := by
  obtain ⟨C, hC, hbound⟩ := abs_iteratedDeriv_gaussKer_le k
  let a : ℝ := -((1 + k : ℝ) / 2)
  refine ⟨C * (t / 2) ^ a, by positivity, ?_⟩
  intro r hr w
  have hdist : |r - t| < t / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hr
  have hrt : t / 2 ≤ r := by linarith [(abs_lt.mp hdist).1]
  have hrt' : r ≤ 2 * t := by linarith [(abs_lt.mp hdist).2]
  have hrpos : 0 < r := (half_pos ht).trans_le hrt
  have ha : a ≤ 0 := by
    dsimp [a]
    have hk : 0 ≤ (k : ℝ) := by positivity
    linarith
  calc
    _ ≤ C * r ^ a * Real.exp (-(w ^ 2) / (8 * r)) := hbound r w hrpos
    _ ≤ (C * (t / 2) ^ a) * Real.exp (-(w ^ 2) / (16 * t)) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (half_pos ht) hrt ha) hC.le
      · apply Real.exp_le_exp.mpr
        rw [neg_div, neg_div]
        apply neg_le_neg
        exact div_le_div_of_nonneg_left (sq_nonneg w) (by positivity) (by linarith)
      · exact (Real.exp_pos _).le
      · positivity

private theorem heatSG_const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b t c : ℝ) (f : ℝ → E) : heatSG b t (c • f) = c • heatSG b t f := by
  funext x
  by_cases ht : 0 < t
  · simp only [heatSG, ite_eq_left ht, Pi.smul_apply]
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards [] with y
    exact smul_comm _ _ _
  · simp only [heatSG, ite_eq_right ht, Pi.smul_apply]

private theorem hasDerivAt_heatSG_time (b t : ℝ) (ht : 0 < t) (f : ℝ → ℂ)
    (hf : Continuous f) (C : ℝ) (hC : ∀ y, ‖f y‖ ≤ C) (x : ℝ) :
    HasDerivAt (fun r => heatSG b r f x)
      ((∫ y, (Real.exp (-b * t) * iteratedDeriv 2 (gaussKer t) (x - y)) • f y) -
        b • heatSG b t f x) t := by
  let F : ℝ → ℝ → ℂ := fun r y => (Real.exp (-b * r) * gaussKer r (x - y)) • f y
  let F' : ℝ → ℝ → ℂ := fun r y => (Real.exp (-b * r) *
    (iteratedDeriv 2 (gaussKer r) (x - y) - b * gaussKer r (x - y))) • f y
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hC 0)
  obtain ⟨D0, hD0, hb0⟩ := uniform_time_gaussDeriv_bound 0 t ht
  obtain ⟨D2, hD2, hb2⟩ := uniform_time_gaussDeriv_bound 2 t ht
  let A : ℝ := Real.exp (2 * |b| * t)
  have hA : 0 < A := Real.exp_pos _
  have hrpos (r : ℝ) (hr : r ∈ Metric.ball t (t / 2)) : 0 < r := by
    have hdist : |r - t| < t / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hr
    linarith [(abs_lt.mp hdist).1]
  have hi (r : ℝ) (hr : 0 < r) : Integrable (F r) :=
    (integrable_heatSG_kernel b r x hr).smul_bdd C hf.aestronglyMeasurable
      (Filter.Eventually.of_forall hC)
  have hmeas : ∀ᶠ r in 𝓝 t, AEStronglyMeasurable (F r) := by
    filter_upwards [eventually_gt_nhds ht] with r hr
    exact (hi r hr).aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (F' t) := by
    have hcont : Continuous (fun y => iteratedDeriv 2 (gaussKer t) (x - y) -
        b * gaussKer t (x - y)) :=
      ((continuous_gaussDeriv 2 t ht).sub
        ((contDiff_gaussKer t ht 0).continuous.const_mul b)).comp
          (continuous_const.sub continuous_id)
    exact (continuous_const.mul hcont).aestronglyMeasurable.smul hf.aestronglyMeasurable
  let B : ℝ := A * (D2 + |b| * D0) * C
  have hb : ∀ᵐ y, ∀ r ∈ Metric.ball t (t / 2),
      ‖F' r y‖ ≤ B * Real.exp (-(1 / (16 * t)) * (x - y) ^ 2) := by
    apply Filter.Eventually.of_forall
    intro y r hr
    have hexp : Real.exp (-b * r) ≤ A := by
      apply Real.exp_le_exp.mpr
      have hdist : |r - t| < t / 2 := by simpa only [Metric.mem_ball, Real.dist_eq] using hr
      calc
        -b * r ≤ |b| * r := mul_le_mul_of_nonneg_right (neg_le_abs b) (hrpos r hr).le
        _ ≤ 2 * |b| * t := by nlinarith [(abs_lt.mp hdist).2, abs_nonneg b]
    have hker : |iteratedDeriv 2 (gaussKer r) (x - y) - b * gaussKer r (x - y)| ≤
        (D2 + |b| * D0) * Real.exp (-((x - y) ^ 2) / (16 * t)) := by
      have h0 := hb0 r hr (x - y)
      simp only [iteratedDeriv_zero] at h0
      calc
        _ ≤ |iteratedDeriv 2 (gaussKer r) (x - y)| + |b * gaussKer r (x - y)| := abs_sub _ _
        _ ≤ D2 * Real.exp (-((x - y) ^ 2) / (16 * t)) +
            |b| * (D0 * Real.exp (-((x - y) ^ 2) / (16 * t))) := by
          rw [abs_mul]
          exact add_le_add (hb2 r hr (x - y)) (mul_le_mul_of_nonneg_left h0 (abs_nonneg b))
        _ = _ := by ring
    change ‖(Real.exp (-b * r) * _) • f y‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (A * ((D2 + |b| * D0) * Real.exp (-((x - y) ^ 2) / (16 * t)))) * C :=
        mul_le_mul (mul_le_mul hexp hker (abs_nonneg _) hA.le) (hC y)
          (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [B]; ring_nf
  have hd : ∀ᵐ y, ∀ r ∈ Metric.ball t (t / 2), HasDerivAt (fun r => F r y) (F' r y) r := by
    apply Filter.Eventually.of_forall
    intro y r hr
    have hg := hasDerivAt_iteratedDeriv_gaussKer 0 r (x - y) (hrpos r hr)
    simp only [iteratedDeriv_zero, zero_add] at hg
    have h := ((((hasDerivAt_id' r).const_mul (-b)).exp).mul hg).smul_const (f y)
    convert h using 1
    dsimp [F']
    congr 1
    ring_nf
  have hbi : Integrable (fun y => B * Real.exp (-(1 / (16 * t)) * (x - y) ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (16 * t))).comp_sub_left x).const_mul B
  have hdint := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds t (half_pos ht)) hmeas (hi t ht) hmeas' hb hbi hd).2
  have heq : (fun r => heatSG b r f x) =ᶠ[𝓝 t] fun r => ∫ y, F r y := by
    filter_upwards [eventually_gt_nhds ht] with r hr
    exact ite_eq_left hr
  apply (hdint.congr_of_eventuallyEq heq).congr_deriv
  have hi2 : Integrable (fun y => (Real.exp (-b * t) *
      iteratedDeriv 2 (gaussKer t) (x - y)) • f y) :=
    ((integrable_gaussDeriv 2 t ht).comp_sub_left x).const_mul (Real.exp (-b * t)) |>.smul_bdd C
      hf.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  rw [heatSG, ite_eq_left ht]
  change (∫ y, F' t y) = (∫ y, (Real.exp (-b * t) *
    iteratedDeriv 2 (gaussKer t) (x - y)) • f y) - b • (∫ y, F t y)
  have hi0 : Integrable (fun y => b • F t y) := by
    have h := (hi t ht).smul b
    change Integrable (fun y => b • F t y) at h
    exact h
  rw [← integral_smul, ← integral_sub hi2 hi0]
  apply integral_congr_ae
  filter_upwards [] with y
  dsimp [F', F]
  push_cast
  ring_nf

private theorem isBUC_sub_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : ℝ → E) (hf : IsBUC f) (hg : IsBUC g) (b : ℝ) : IsBUC (f - b • g) := by
  obtain ⟨C, hC⟩ := hf.1
  obtain ⟨D, hD⟩ := hg.1
  refine ⟨⟨C + |b| * D, fun x => ?_⟩, hf.2.sub (hg.2.const_smul b)⟩
  calc
    ‖(f - b • g) x‖ ≤ ‖f x‖ + ‖b • g x‖ := norm_sub_le _ _
    _ ≤ C + |b| * D := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add (hC x) (mul_le_mul_of_nonneg_left (hD x) (abs_nonneg b))

private theorem heatSG_generator (b t : ℝ) (ht : 0 < t) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hf0 : IsBUC f) (hf1 : IsBUC (deriv f)) (hf2 : IsBUC (iteratedDeriv 2 f)) (x : ℝ) :
    HasDerivAt (fun r => heatSG b r f x)
      (heatSG b t (iteratedDeriv 2 f - b • f) x) t := by
  obtain ⟨C, hC⟩ := hf0.1
  have hiter : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  have hdf : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf).2.2
  have h2 : IsBUC (deriv (deriv f)) := by rw [← hiter]; exact hf2
  have hder := deriv_heatSG b t ht.le f (hf.of_le (by norm_num)) hf0 hf1
  have hder' := deriv_heatSG b t ht.le (deriv f) hdf hf1 h2
  let F : ℕ → ℝ → ℂ := fun j z =>
    ∫ y, (Real.exp (-b * t) * iteratedDeriv j (gaussKer t) (z - y)) • f y
  have hd (j : ℕ) : deriv (F j) = F (j + 1) := funext fun z =>
    (hasDerivAt_gaussian_integral b t ht f hf.continuous C hC j z).deriv
  have hzero : F 0 = heatSG b t f := by
    funext z
    simp only [F, iteratedDeriv_zero]
    exact (ite_eq_left ht).symm
  have hsecond : F 2 = heatSG b t (iteratedDeriv 2 f) := by
    calc
      F 2 = deriv (deriv (heatSG b t f)) := by rw [← hzero, hd 0, hd 1]
      _ = _ := by rw [hder, hder', ← hiter]
  have hbound : ∃ D, ∀ y, ‖(b • f) y‖ ≤ D := by
    refine ⟨|b| * C, fun y => ?_⟩
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC y) (abs_nonneg b)
  have hsub := heatSG_sub b t (iteratedDeriv 2 f) (b • f)
    hf2.2.continuous (hf0.2.continuous.const_smul b) hf2.1 hbound
  rw [heatSG_const_smul] at hsub
  have h := hasDerivAt_heatSG_time b t ht f hf.continuous C hC x
  change HasDerivAt (fun r => heatSG b r f x) (F 2 x - b • heatSG b t f x) t at h
  rw [hsecond, ← Pi.smul_apply b (heatSG b t f) x, ← Pi.sub_apply, ← hsub] at h
  exact h

/-- Lemma S2.3(d): for `f ∈ X` of class `C²` with `f', f'' ∈ X`,
`S_b(τ)f = f + ∫_0^τ S_b(r)(f'' - bf) dr`. -/
theorem heatSG_eq_add_integral (b τ : ℝ) (hτ : 0 ≤ τ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f)
    (hf0 : IsBUC f) (hf1 : IsBUC (deriv f)) (hf2 : IsBUC (iteratedDeriv 2 f)) (x : ℝ) :
    heatSG b τ f x =
      f x + ∫ r in (0 : ℝ)..τ,
        heatSG b r (fun y ↦ iteratedDeriv 2 f y - (b : ℂ) * f y) x := by
  let G := iteratedDeriv 2 f - b • f
  have hG : IsBUC G := isBUC_sub_smul (iteratedDeriv 2 f) f hf2 hf0 b
  obtain ⟨S, hS, hrep⟩ := exists_continuous_heatSG_lift f hf0 b
  obtain ⟨R, hR, hrepR⟩ := exists_continuous_heatSG_lift G hG b
  have hc : ContinuousOn (fun r => heatSG b r f x) (Set.Icc 0 τ) := by
    apply ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp hS).continuousOn.congr
    intro r hr
    exact (hrep r hr.1 x).symm
  have hcG : ContinuousOn (fun r => heatSG b r G x) (Set.Icc 0 τ) := by
    apply ((BoundedContinuousFunction.evalCLM ℝ x).continuous.comp hR).continuousOn.congr
    intro r hr
    exact (hrepR r hr.1 x).symm
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ hc
    (fun r hr => heatSG_generator b r hr.1 f hf hf0 hf1 hf2 x)
      (hcG.intervalIntegrable_of_Icc hτ)
  rw [heatSG_zero] at h
  have heq : iteratedDeriv 2 f - b • f = fun y => iteratedDeriv 2 f y - (b : ℂ) * f y := by
    funext y
    change iteratedDeriv 2 f y - b • f y = _
    rw [Complex.real_smul]
  rw [heq] at h
  exact (eq_add_of_sub_eq' h.symm)

private theorem gaussKer_mul_exp_linear (t a y : ℝ) (ht : 0 < t) :
    gaussKer t y * Real.exp (a * y) = Real.exp (a ^ 2 * t) * gaussKer t (y - 2 * a * t) := by
  simp only [gaussKer, ite_eq_left ht]
  rw [mul_assoc, ← Real.exp_add, mul_left_comm]
  congr 1
  rw [← Real.exp_add]
  congr 1
  field_simp
  ring

private theorem gaussian_exp_abs_bound (t a : ℝ) (ht : 0 < t) :
    Integrable (fun y => gaussKer t y * Real.exp (a * |y|)) ∧
      ∫ y, gaussKer t y * Real.exp (a * |y|) ≤ 2 * Real.exp (a ^ 2 * t) := by
  have hi : Integrable (gaussKer t) := by
    simpa only [iteratedDeriv_zero] using integrable_gaussDeriv 0 t ht
  have hlin (c : ℝ) : Integrable (fun y => gaussKer t y * Real.exp (c * y)) ∧
      ∫ y, gaussKer t y * Real.exp (c * y) = Real.exp (c ^ 2 * t) := by
    have heq : (fun y => gaussKer t y * Real.exp (c * y)) =
        fun y => Real.exp (c ^ 2 * t) * gaussKer t (y - 2 * c * t) :=
      funext fun y => gaussKer_mul_exp_linear t c y ht
    rw [heq]
    refine ⟨(hi.comp_sub_right _).const_mul _, ?_⟩
    rw [integral_const_mul, integral_sub_right_eq_self,
      (gaussKer_spec t t ht ht).2.1, mul_one]
  have hbound (y : ℝ) : gaussKer t y * Real.exp (a * |y|) ≤
      gaussKer t y * Real.exp (a * y) + gaussKer t y * Real.exp (-a * y) := by
    have hg : 0 ≤ gaussKer t y := ((gaussKer_spec t t ht ht).1 y).le
    by_cases hy : 0 ≤ y
    · rw [abs_of_nonneg hy]
      exact le_add_of_nonneg_right (mul_nonneg hg (Real.exp_pos _).le)
    · rw [abs_of_neg (lt_of_not_ge hy), mul_neg, neg_mul]
      exact le_add_of_nonneg_left (mul_nonneg hg (Real.exp_pos _).le)
  have hsum := (hlin a).1.add (hlin (-a)).1
  have hia : Integrable (fun y => gaussKer t y * Real.exp (a * |y|)) := by
    apply Integrable.mono' hsum
      (((contDiff_gaussKer t ht 0).continuous).mul (by fun_prop)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro y
    change |gaussKer t y * Real.exp (a * |y|)| ≤ _
    rw [abs_of_nonneg (mul_nonneg
      ((gaussKer_spec t t ht ht).1 y).le (Real.exp_pos _).le)]
    exact hbound y
  refine ⟨hia, ?_⟩
  calc
    _ ≤ ∫ y, gaussKer t y * Real.exp (a * y) + gaussKer t y * Real.exp (-a * y) :=
      integral_mono_ae hia hsum (Filter.Eventually.of_forall hbound)
    _ = _ := by rw [integral_add (hlin a).1 (hlin (-a)).1, (hlin a).2, (hlin (-a)).2, neg_sq]; ring

/-- `measure:lem-heat-CE` (tex L952–970): `‖e^{tΔ}φ‖_{CE^θ} ≤ 2e^{θ²t}‖φ‖_{CE^θ}`
(`e^{tΔ} = S_0(t)`). -/
theorem ceNorm_heatSG_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (θ t : ℝ) (hθ : 0 < θ) (ht : 0 ≤ t) (f : ℝ → E) (hf : Continuous f) :
    Coupling.ceNorm θ (heatSG 0 t f) ≤
      ENNReal.ofReal (2 * Real.exp (θ ^ 2 * t)) * Coupling.ceNorm θ f := by
  have _hf := hf
  have hB : 0 < 2 * Real.exp (θ ^ 2 * t) := by positivity
  by_cases htop : Coupling.ceNorm θ f = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr hB)]
    exact le_top
  let K := (Coupling.ceNorm θ f).toReal
  have hK0 : 0 ≤ K := ENNReal.toReal_nonneg
  have hpoint (x : ℝ) : ‖f x‖ ≤ K * Real.exp (θ * |x|) := by
    have h := ENNReal.toReal_mono htop
      (le_iSup (fun y => ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|))) x)
    change (‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))).toReal ≤ K at h
    simp only [ENNReal.toReal_mul, toReal_enorm, ENNReal.toReal_ofReal (Real.exp_pos _).le] at h
    have hm := mul_le_mul_of_nonneg_right h (Real.exp_pos (θ * |x|)).le
    rw [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at hm
    exact hm
  by_cases ht0 : t = 0
  · subst t
    simp only [heatSG_zero, mul_zero, Real.exp_zero, mul_one]
    calc
      Coupling.ceNorm θ f = 1 * Coupling.ceNorm θ f := by rw [one_mul]
      _ ≤ _ := mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ ENNReal.ofReal 2) le_rfl
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hgauss := gaussian_exp_abs_bound t θ htpos
  have hnorm (x : ℝ) : ‖heatSG 0 t f x‖ ≤
      (2 * Real.exp (θ ^ 2 * t) * K) * Real.exp (θ * |x|) := by
    have hi : Integrable (fun y => (K * Real.exp (θ * |x|)) *
        (gaussKer t (x - y) * Real.exp (θ * |x - y|))) :=
      (hgauss.1.comp_sub_left x).const_mul _
    rw [heatSG, ite_eq_left htpos]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
    calc
      _ ≤ ∫ y, (K * Real.exp (θ * |x|)) *
          (gaussKer t (x - y) * Real.exp (θ * |x - y|)) := by
        apply norm_integral_le_of_norm_le hi
        apply Filter.Eventually.of_forall
        intro y
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ((gaussKer_spec t t htpos htpos).1 _)]
        have hweight : Real.exp (θ * |y|) ≤ Real.exp (θ * |x|) * Real.exp (θ * |x - y|) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have habs : |y| ≤ |x| + |x - y| := by
            have h := abs_sub x (x - y)
            simpa only [sub_sub_cancel] using h
          nlinarith
        calc
          _ ≤ gaussKer t (x - y) * (K * Real.exp (θ * |y|)) :=
            mul_le_mul_of_nonneg_left (hpoint y) ((gaussKer_spec t t htpos htpos).1 _).le
          _ ≤ gaussKer t (x - y) * (K *
              (Real.exp (θ * |x|) * Real.exp (θ * |x - y|))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hweight hK0)
              ((gaussKer_spec t t htpos htpos).1 _).le
          _ = _ := by ring
      _ ≤ (K * Real.exp (θ * |x|)) * (2 * Real.exp (θ ^ 2 * t)) := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun y => gaussKer t y * Real.exp (θ * |y|))]
        exact mul_le_mul_of_nonneg_left hgauss.2 (by positivity)
      _ = _ := by ring
  rw [Coupling.ceNorm]
  apply iSup_le
  intro x
  rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_mul hB.le]
  change ‖heatSG 0 t f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) ≤
    ENNReal.ofReal (2 * Real.exp (θ ^ 2 * t) * K)
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ ((2 * Real.exp (θ ^ 2 * t) * K) * Real.exp (θ * |x|)) * Real.exp (-θ * |x|) :=
      mul_le_mul_of_nonneg_right (hnorm x) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, mul_one]

end InfiniteVolume.Stochastic
