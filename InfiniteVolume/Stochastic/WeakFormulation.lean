module

public import InfiniteVolume.Stochastic.SolutionMap
public import InfiniteVolume.Stochastic.WienerFubini
public import InfiniteVolume.Stochastic.ClassicalRegularity

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import InfiniteVolume.Stochastic.NoiseWindow
import InfiniteVolume.Stochastic.Duhamel
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Weak formulations of the stochastic heat equation

The adjoint heat-kernel identity, the weak linear equation, the deterministic
Duhamel weak formulation, and the weak equation for the stochastic solution map. The periodic
kernel calculation uses positivity and Tonelli before the signed image-sum exchange.

These are Lemmas S2.8, S3.8 and S4.7 of `docs/notes/stochastic-heat-langevin.md`. The module is
formalized and checked but not imported by the main results, whose proofs use the mild (Duhamel)
form of the equation instead.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- `𝓛φ = -∂ₜφ - ∂ₓ²φ + bφ` (Lemma S2.8). -/
def opL (b : ℝ) (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  -(fderiv ℝ φ q (1, 0)) - fderiv ℝ (fun q' ↦ fderiv ℝ φ q' (0, 1)) q (0, 1) + b * φ q

private def partialT (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ φ q (1, 0)

private def partialX (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ φ q (0, 1)

private def partialXX (φ : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  fderiv ℝ (partialX φ) q (0, 1)

private theorem contDiff_partialT (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q ↦ fderiv ℝ φ q (1, 0)) := by
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ φ) :=
    hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (by simp only [ENat.coe_top_add_one, Std.le_refl])
  exact hD.clm_apply contDiff_const

private theorem contDiff_partialX (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun q ↦ fderiv ℝ φ q (0, 1)) := by
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ φ) :=
    hφ.fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (by simp only [ENat.coe_top_add_one, Std.le_refl])
  exact hD.clm_apply contDiff_const

private theorem contDiff_partialXX (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q ↦ fderiv ℝ (partialX φ) q (0, 1)) := by
  have hD : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fderiv ℝ (partialX φ)) :=
    (contDiff_partialX φ hφ).fderiv_right (m := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (by simp only [ENat.coe_top_add_one, Std.le_refl])
  exact hD.clm_apply contDiff_const

private theorem hasDerivAt_timeSlice (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (r t x : ℝ) :
    HasDerivAt (fun s ↦ φ (r + s, x)) (partialT φ (r + t, x)) t := by
  have hfirst : HasDerivAt (fun s : ℝ ↦ r + s) 1 t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).const_add r
  have hpair : HasDerivAt (fun s : ℝ ↦ (r + s, x)) (1, 0) t :=
    HasDerivAt.prodMk hfirst (hasDerivAt_const t x)
  have h := (hφ.differentiable (by simp) (r + t, x)).hasFDerivAt.comp_hasDerivAt t hpair
  simpa only [Function.comp_def, partialT] using h

private theorem hasDerivAt_spaceSlice (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (t x : ℝ) :
    HasDerivAt (fun y ↦ φ (t, y)) (partialX φ (t, x)) x := by
  have hpair : HasDerivAt (fun y : ℝ ↦ (t, y)) (0, 1) x :=
    (hasDerivAt_const x t).prodMk (hasDerivAt_id x)
  have h := (hφ.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt x hpair
  simpa only [Function.comp_def, partialX] using h

private theorem hasDerivAt_secondSpaceSlice (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (t x : ℝ) :
    HasDerivAt (fun y ↦ partialX φ (t, y)) (partialXX φ (t, x)) x := by
  exact hasDerivAt_spaceSlice (partialX φ) (contDiff_partialX φ hφ) t x

private theorem hasDerivAt_dampedGauss (b t y : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s ↦ Real.exp (-b * s) * gaussKer s y)
      (Real.exp (-b * t) *
        (iteratedDeriv 2 (gaussKer t) y - b * gaussKer t y)) t := by
  have hE : HasDerivAt (fun s : ℝ ↦ Real.exp (-b * s))
      (-b * Real.exp (-b * t)) t := by
    have h := ((hasDerivAt_id t).const_mul (-b)).exp
    convert h using 1
    · funext s
      congr 1
    · simp only [id_eq]
      ring
  have hG := hasDerivAt_iteratedDeriv_gaussKer 0 t y ht
  simp only [iteratedDeriv_zero] at hG
  convert hE.mul hG using 1
  ring

private theorem hasDerivAt_kernelTest (b r t x y : ℝ)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (ht : 0 < t) :
    HasDerivAt (fun s ↦ Real.exp (-b * s) * gaussKer s (x - y) * φ (r + s, x))
      (Real.exp (-b * t) *
        (iteratedDeriv 2 (gaussKer t) (x - y) - b * gaussKer t (x - y)) *
          φ (r + t, x) +
        Real.exp (-b * t) * gaussKer t (x - y) * partialT φ (r + t, x)) t := by
  have hK := hasDerivAt_dampedGauss b t (x - y) ht
  have hφt := hasDerivAt_timeSlice φ hφ r t x
  convert hK.mul hφt using 1

private theorem exists_space_radius (φ : ℝ × ℝ → ℝ) (hφc : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ t x, R ≤ |x| → φ (t, x) = 0 := by
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuousOn continuous_snd.continuousOn
  refine ⟨|B| + 1, by positivity, ?_⟩
  intro t x hx
  by_contra hne
  have hs : (t, x) ∈ Function.support φ := Function.mem_support.mpr hne
  have hb := hB (t, x) (subset_tsupport φ hs)
  change |x| ≤ B at hb
  linarith [le_abs_self B]

private theorem exists_time_radius (φ : ℝ × ℝ → ℝ) (hφc : HasCompactSupport φ) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ |t| → ∀ x, φ (t, x) = 0 := by
  obtain ⟨B, hB⟩ := hφc.exists_bound_of_continuousOn continuous_fst.continuousOn
  refine ⟨|B| + 1, by positivity, fun t ht x ↦ ?_⟩
  apply Function.notMem_support.mp
  intro hs
  have hb := hB (t, x) (subset_tsupport φ hs)
  change |t| ≤ B at hb
  linarith [le_abs_self B]

private theorem tsupport_space_interval (φ : ℝ × ℝ → ℝ) (R : ℝ)
    (hR : ∀ t x, R ≤ |x| → φ (t, x) = 0) :
    tsupport φ ⊆ Set.univ ×ˢ Set.Icc (-R) R := by
  apply closure_minimal ?_ (isClosed_univ.prod isClosed_Icc)
  intro q hq
  have hq0 : φ q ≠ 0 := Function.mem_support.mp hq
  have hbound : |q.2| < R := lt_of_not_ge fun h => hq0 (hR q.1 q.2 h)
  have hIcc : q.2 ∈ Set.Icc (-R) R :=
    ⟨le_of_lt (abs_lt.mp hbound).1, le_of_lt (abs_lt.mp hbound).2⟩
  exact ⟨Set.mem_univ _, hIcc⟩

private theorem hasCompactSupport_slice_of_tsupport_bound (f : ℝ × ℝ → ℝ) (R t : ℝ)
    (hf : tsupport f ⊆ Set.univ ×ˢ Set.Icc (-R) R) :
    HasCompactSupport (fun x ↦ f (t, x)) := by
  apply HasCompactSupport.intro isCompact_Icc
  · intro x hx
    have hnot : (t, x) ∉ tsupport f := by
      intro hmem
      have hxmem := hf hmem
      exact hx hxmem.2
    apply Function.notMem_support.mp
    intro hmem
    exact hnot (subset_tsupport f hmem)

private theorem integrable_mul_of_compact_left (f g : ℝ → ℝ) (hf : Continuous f)
    (hg : Continuous g) (hfc : HasCompactSupport f) : Integrable (fun x ↦ f x * g x) :=
  (hf.mul hg).integrable_of_hasCompactSupport hfc.mul_right

private theorem integrable_mul_of_compact_right (f g : ℝ → ℝ) (hf : Continuous f)
    (hg : Continuous g) (hgc : HasCompactSupport g) : Integrable (fun x ↦ f x * g x) := by
  simpa only [mul_comm] using integrable_mul_of_compact_left g f hg hf hgc

private theorem isBUC_of_continuous_hasCompactSupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : ℝ → E) (hf : Continuous f) (hfc : HasCompactSupport f) :
    IsBUC f := by
  obtain ⟨C, hC⟩ := hfc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuousOn continuous_id.continuousOn
  let R : ℝ := |B| + 1
  have hzero (x : ℝ) (hx : R < |x|) : f x = 0 := by
    by_contra hfx
    have hs : x ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hfx)
    have hb := hB x hs
    change |x| ≤ B at hb
    dsimp [R] at hx
    linarith [le_abs_self B]
  refine ⟨⟨max C 0, fun x ↦ ?_⟩, ?_⟩
  · by_cases hx : x ∈ tsupport f
    · exact (hC x hx).trans (le_max_left _ _)
    · have hfx : f x = 0 := by
        by_contra hne
        exact hx (subset_tsupport f (Function.mem_support.mpr hne))
      simp [hfx]
  · apply Metric.uniformContinuous_iff.mpr
    intro ε hε
    have huc : UniformContinuousOn f (Set.Icc (-R) R) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
    obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
    refine ⟨min δ 1, lt_min hδ zero_lt_one, ?_⟩
    intro x y hxy
    by_cases hx : |x| ≤ R
    · by_cases hy : |y| ≤ R
      · have hxI : x ∈ Set.Icc (-R) R := by
          have h := abs_le.mp hx
          exact ⟨h.1, h.2⟩
        have hyI : y ∈ Set.Icc (-R) R := by
          have h := abs_le.mp hy
          exact ⟨h.1, h.2⟩
        exact hsmall x hxI y hyI (hxy.trans_le (min_le_left δ 1))
      · have hfy : f y = 0 := hzero y (lt_of_not_ge hy)
        have hxB : |B| < |x| := by
          have htriangle : |y| ≤ |x| + |x - y| := by
            calc
              |y| = |(y - x) + x| := by congr 1; ring
              _ ≤ |y - x| + |x| := abs_add_le _ _
              _ = |x - y| + |x| := by rw [abs_sub_comm]
              _ = |x| + |x - y| := by ring
          dsimp [R] at hy
          have hxy1 : |x - y| < 1 := by
            simpa only [Real.dist_eq] using hxy.trans_le (min_le_right δ 1)
          linarith
        have hfx : f x = 0 := by
          by_contra hne
          have hs : x ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hne)
          have hb := hB x hs
          change |x| ≤ B at hb
          linarith [le_abs_self B]
        simp [hfx, hfy, hε]
    · have hfx : f x = 0 := hzero x (lt_of_not_ge hx)
      have hyB : |B| < |y| := by
        have htriangle : |x| ≤ |y| + |x - y| := by
          calc
            |x| = |(x - y) + y| := by congr 1; ring
            _ ≤ |x - y| + |y| := abs_add_le _ _
            _ = |y| + |x - y| := by ring
        dsimp [R] at hx
        have hxy1 : |x - y| < 1 := by
          simpa only [Real.dist_eq] using hxy.trans_le (min_le_right δ 1)
        linarith
      have hfy : f y = 0 := by
        by_contra hne
        have hs : y ∈ tsupport f := subset_tsupport f (Function.mem_support.mpr hne)
        have hb := hB y hs
        change |y| ≤ B at hb
        linarith [le_abs_self B]
      simp [hfx, hfy, hε]

private def realSlice (φ : ℝ × ℝ → ℝ) (t : ℝ) : ℝ → ℝ := fun x ↦ φ (t, x)

private theorem tsupport_partialT_subset (φ : ℝ × ℝ → ℝ) :
    tsupport (partialT φ) ⊆ tsupport φ := by
  change tsupport (fun q ↦ fderiv ℝ φ q (1, 0)) ⊆ tsupport φ
  exact tsupport_fderiv_apply_subset ℝ (1, 0)

private theorem tsupport_partialX_subset (φ : ℝ × ℝ → ℝ) :
    tsupport (partialX φ) ⊆ tsupport φ := by
  change tsupport (fun q ↦ fderiv ℝ φ q (0, 1)) ⊆ tsupport φ
  exact tsupport_fderiv_apply_subset ℝ (0, 1)

private theorem tsupport_partialXX_subset (φ : ℝ × ℝ → ℝ) :
    tsupport (partialXX φ) ⊆ tsupport φ := by
  change tsupport (fun q ↦ fderiv ℝ (partialX φ) q (0, 1)) ⊆ tsupport φ
  exact (tsupport_fderiv_apply_subset ℝ (0, 1)).trans (tsupport_partialX_subset φ)

private theorem isBUC_smooth_realSlice (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) (t : ℝ) :
    IsBUC (realSlice φ t) ∧ IsBUC (deriv (realSlice φ t)) ∧
      IsBUC (iteratedDeriv 2 (realSlice φ t)) ∧ IsBUC (realSlice (partialT φ) t) := by
  obtain ⟨R, hR, hzero⟩ := exists_space_radius φ hφc
  have hbound : tsupport φ ⊆ Set.univ ×ˢ Set.Icc (-R) R :=
    tsupport_space_interval φ R hzero
  have hslice : HasCompactSupport (realSlice φ t) :=
    hasCompactSupport_slice_of_tsupport_bound φ R t hbound
  have htime : HasCompactSupport (realSlice (partialT φ) t) := by
    apply hasCompactSupport_slice_of_tsupport_bound (partialT φ) R t
    exact (tsupport_partialT_subset φ).trans hbound
  have hspace : HasCompactSupport (realSlice (partialX φ) t) := by
    apply hasCompactSupport_slice_of_tsupport_bound (partialX φ) R t
    exact (tsupport_partialX_subset φ).trans hbound
  have hspace2 : HasCompactSupport (realSlice (partialXX φ) t) := by
    apply hasCompactSupport_slice_of_tsupport_bound (partialXX φ) R t
    exact (tsupport_partialXX_subset φ).trans hbound
  have hsliceC : Continuous (realSlice φ t) :=
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have htimeC : Continuous (realSlice (partialT φ) t) :=
    (contDiff_partialT φ hφ).continuous.comp (continuous_const.prodMk continuous_id)
  have hspaceC : Continuous (realSlice (partialX φ) t) :=
    (contDiff_partialX φ hφ).continuous.comp (continuous_const.prodMk continuous_id)
  have hspace2C : Continuous (realSlice (partialXX φ) t) :=
    (contDiff_partialXX φ hφ).continuous.comp (continuous_const.prodMk continuous_id)
  have hderiv : deriv (realSlice φ t) = realSlice (partialX φ) t := by
    funext x
    exact (hasDerivAt_spaceSlice φ hφ t x).deriv
  have hderiv2 : iteratedDeriv 2 (realSlice φ t) = realSlice (partialXX φ) t := by
    funext x
    simp only [iteratedDeriv_succ]
    change deriv (deriv (realSlice φ t)) x = partialXX φ (t, x)
    rw [hderiv]
    exact (hasDerivAt_secondSpaceSlice φ hφ t x).deriv
  refine ⟨isBUC_of_continuous_hasCompactSupport _ hsliceC hslice, ?_, ?_,
    isBUC_of_continuous_hasCompactSupport _ htimeC htime⟩
  · rw [hderiv]
    exact isBUC_of_continuous_hasCompactSupport _ hspaceC hspace
  · rw [hderiv2]
    exact isBUC_of_continuous_hasCompactSupport _ hspace2C hspace2

private theorem hasDerivAt_gaussKer_spaceFormula (t w : ℝ) (ht : 0 < t) :
    HasDerivAt (gaussKer t) (-w / (2 * t) * gaussKer t w) w := by
  have hf : gaussKer t = fun x : ℝ => (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
      Real.exp (-(x ^ 2) / (4 * t)) := by
    funext x
    exact ite_eq_left ht
  rw [hf]
  convert (((((hasDerivAt_id w).pow 2).neg.div_const (4 * t)).exp).const_mul
    ((4 * Real.pi * t) ^ (-(1 / 2 : ℝ)))) using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Pi.neg_apply, Nat.reduceSub, Nat.cast_ofNat]
    ring

private theorem iteratedDeriv2_gaussKer_formula (t w : ℝ) (ht : 0 < t) :
    iteratedDeriv 2 (gaussKer t) w =
      (w ^ 2 / (4 * t ^ 2) - 1 / (2 * t)) * gaussKer t w := by
  have hfirst : deriv (gaussKer t) = fun x => -x / (2 * t) * gaussKer t x :=
    funext fun x => (hasDerivAt_gaussKer_spaceFormula t x ht).deriv
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hfirst]
  have h := (((hasDerivAt_id w).neg.div_const (2 * t)).mul
    (hasDerivAt_gaussKer_spaceFormula t w ht)).deriv
  dsimp only [id_eq, Pi.mul_apply, Pi.neg_apply] at h
  change deriv ((fun x : ℝ => -x / (2 * t)) * gaussKer t) w = _
  rw [h]
  field_simp
  ring

private theorem contDiffAt_gaussKernelPair (y : ℝ) (q : ℝ × ℝ) (hq : 0 < q.1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ => gaussKer q.1 (q.2 - y)) q := by
  have hformula : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ => (4 * Real.pi * q.1) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-((q.2 - y) ^ 2) / (4 * q.1))) q := by
    fun_prop (disch := positivity)
  apply hformula.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto q).eventually (eventually_gt_nhds hq)] with q' hq'
  simp only [gaussKer, ite_eq_left hq']

private theorem contDiffAt_gaussSecondPair (y : ℝ) (q : ℝ × ℝ) (hq : 0 < q.1) :
    ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ => iteratedDeriv 2 (gaussKer q.1) (q.2 - y)) q := by
  have hformula : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun q : ℝ × ℝ =>
        (((q.2 - y) ^ 2 / (4 * q.1 ^ 2) - 1 / (2 * q.1)) *
          (4 * Real.pi * q.1) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-((q.2 - y) ^ 2) / (4 * q.1)))) q := by
    fun_prop (disch := positivity)
  apply hformula.congr_of_eventuallyEq
  filter_upwards [(continuous_fst.tendsto q).eventually (eventually_gt_nhds hq)] with q' hq'
  rw [iteratedDeriv2_gaussKer_formula q'.1 (q'.2 - y) hq']
  simp only [gaussKer, ite_eq_left hq']
  ring

private theorem continuousOn_gaussKernelPair (y : ℝ) (s : Set (ℝ × ℝ))
    (hs : ∀ q ∈ s, 0 < q.1) :
    ContinuousOn (fun q : ℝ × ℝ => gaussKer q.1 (q.2 - y)) s := by
  intro q hq
  exact (contDiffAt_gaussKernelPair y q (hs q hq)).continuousAt.continuousWithinAt

private theorem continuousOn_gaussSecondPair (y : ℝ) (s : Set (ℝ × ℝ))
    (hs : ∀ q ∈ s, 0 < q.1) :
    ContinuousOn (fun q : ℝ × ℝ => iteratedDeriv 2 (gaussKer q.1) (q.2 - y)) s := by
  intro q hq
  exact (contDiffAt_gaussSecondPair y q (hs q hq)).continuousAt.continuousWithinAt

private def kernelProfile (b r y : ℝ) (φ : ℝ × ℝ → ℝ) (s x : ℝ) : ℝ :=
  Real.exp (-b * s) * gaussKer s (x - y) * φ (r + s, x)

private def kernelProfileDerivative (b r y : ℝ) (φ : ℝ × ℝ → ℝ) (s x : ℝ) : ℝ :=
  Real.exp (-b * s) *
    ((iteratedDeriv 2 (gaussKer s) (x - y) - b * gaussKer s (x - y)) * φ (r + s, x) +
      gaussKer s (x - y) * partialT φ (r + s, x))

private theorem hasDerivAt_integral_kernelProfile (b r t y : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ ∫ x, kernelProfile b r y φ s x)
      (∫ x, kernelProfileDerivative b r y φ t x) t := by
  obtain ⟨R, hR, hzero⟩ := exists_space_radius φ hφc
  have hsupport : tsupport φ ⊆ Set.univ ×ˢ Set.Icc (-R) R :=
    tsupport_space_interval φ R hzero
  have hsupportT : tsupport (partialT φ) ⊆ Set.univ ×ˢ Set.Icc (-R) R :=
    (tsupport_partialT_subset φ).trans hsupport
  have hphi_zero (s x : ℝ) (hx : x ∉ Set.Icc (-R) R) : φ (r + s, x) = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    have hnot : (r + s, x) ∉ tsupport φ := by
      intro hts
      exact hx (hsupport hts).2
    exact hnot (subset_tsupport φ hmem)
  have htime_zero (s x : ℝ) (hx : x ∉ Set.Icc (-R) R) :
      partialT φ (r + s, x) = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    have hnot : (r + s, x) ∉ tsupport (partialT φ) := by
      intro hts
      exact hx (hsupportT hts).2
    exact hnot (subset_tsupport (partialT φ) hmem)
  have hphiSliceSupport (s : ℝ) : HasCompactSupport (realSlice φ (r + s)) := by
    apply hasCompactSupport_slice_of_tsupport_bound φ R (r + s) hsupport
  have hphiSliceContinuous (s : ℝ) : Continuous (realSlice φ (r + s)) :=
    hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have hkernelContinuous (s : ℝ) : Continuous (fun x ↦ gaussKer s (x - y)) := by
    by_cases hs : 0 < s
    · have hbase : ContDiff ℝ 2 (gaussKer s) := by
        have heq : gaussKer s = fun x ↦ (4 * Real.pi * s) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(x ^ 2) / (4 * s)) := funext fun x ↦ by simp [gaussKer, hs]
        rw [heq]
        fun_prop
      exact (hbase.comp (contDiff_id.sub contDiff_const)).continuous
    · have hzeroS : gaussKer s = 0 := by
        funext x
        simp [gaussKer, hs]
      rw [hzeroS]
      exact continuous_const
  have hkernel2Continuous : Continuous (fun x ↦ iteratedDeriv 2 (gaussKer t) (x - y)) := by
    have hbase : ContDiff ℝ 2 (gaussKer t) := by
      have heq : gaussKer t = fun x ↦ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x ^ 2) / (4 * t)) := funext fun x ↦ by simp [gaussKer, ht]
      rw [heq]
      fun_prop
    exact (hbase.continuous_iteratedDeriv 2 le_rfl).comp (continuous_id.sub continuous_const)
  have htimeContinuous : Continuous (realSlice (partialT φ) (r + t)) :=
    (contDiff_partialT φ hφ).continuous.comp (continuous_const.prodMk continuous_id)
  have hFint : Integrable (kernelProfile b r y φ t) := by
    apply integrable_mul_of_compact_right
      (fun x ↦ Real.exp (-b * t) * gaussKer t (x - y)) (realSlice φ (r + t))
      (continuous_const.mul (hkernelContinuous t)) (hphiSliceContinuous t) (hphiSliceSupport t)
  have hFcontinuous (s : ℝ) : Continuous (kernelProfile b r y φ s) := by
    exact (continuous_const.mul (hkernelContinuous s)).mul (hphiSliceContinuous s)
  let Q : Set (ℝ × ℝ) := Set.Icc (t / 2) (3 * t / 2) ×ˢ Set.Icc (-R) R
  have hQcompact : IsCompact Q := by
    dsimp [Q]
    exact isCompact_Icc.prod isCompact_Icc
  have hQpos (q : ℝ × ℝ) (hq : q ∈ Q) : 0 < q.1 := by
    have hq' : q.1 ∈ Set.Icc (t / 2) (3 * t / 2) ∧
        q.2 ∈ Set.Icc (-R) R := by
      simpa only [Q, Set.mem_prod] using hq
    linarith [ht, hq'.1.1]
  have hgaussC : ContinuousOn (fun q : ℝ × ℝ => gaussKer q.1 (q.2 - y)) Q :=
    continuousOn_gaussKernelPair y Q hQpos
  have hgauss2C : ContinuousOn
      (fun q : ℝ × ℝ => iteratedDeriv 2 (gaussKer q.1) (q.2 - y)) Q :=
    continuousOn_gaussSecondPair y Q hQpos
  have hphiC : ContinuousOn (fun q : ℝ × ℝ => φ (r + q.1, q.2)) Q := by
    exact (hφ.continuous.comp (by fun_prop)).continuousOn
  have htimeC : ContinuousOn (fun q : ℝ × ℝ => partialT φ (r + q.1, q.2)) Q := by
    exact ((contDiff_partialT φ hφ).continuous.comp (by fun_prop)).continuousOn
  have hderivC : ContinuousOn (fun q : ℝ × ℝ => kernelProfileDerivative b r y φ q.1 q.2) Q := by
    have hexp : ContinuousOn (fun q : ℝ × ℝ => Real.exp (-b * q.1)) Q := by fun_prop
    have hinner : ContinuousOn (fun q : ℝ × ℝ =>
        (iteratedDeriv 2 (gaussKer q.1) (q.2 - y) - b * gaussKer q.1 (q.2 - y)) *
          φ (r + q.1, q.2) + gaussKer q.1 (q.2 - y) * partialT φ (r + q.1, q.2)) Q := by
      exact (hgauss2C.sub (hgaussC.const_mul b)).mul hphiC |>.add (hgaussC.mul htimeC)
    change ContinuousOn (fun q : ℝ × ℝ => Real.exp (-b * q.1) *
      ((iteratedDeriv 2 (gaussKer q.1) (q.2 - y) - b * gaussKer q.1 (q.2 - y)) *
        φ (r + q.1, q.2) + gaussKer q.1 (q.2 - y) * partialT φ (r + q.1, q.2))) Q
    exact hexp.mul hinner
  have hFprimeContinuous : Continuous (kernelProfileDerivative b r y φ t) := by
    change Continuous (fun x : ℝ => Real.exp (-b * t) *
      ((iteratedDeriv 2 (gaussKer t) (x - y) - b * gaussKer t (x - y)) *
        φ (r + t, x) + gaussKer t (x - y) * partialT φ (r + t, x)))
    exact continuous_const.mul
      ((hkernel2Continuous.sub (continuous_const.mul (hkernelContinuous t))).mul
        (hphiSliceContinuous t) |>.add ((hkernelContinuous t).mul htimeContinuous))
  obtain ⟨C, hC⟩ := hQcompact.exists_bound_of_continuousOn hderivC
  let C' := max C 0
  have hC' (q : ℝ × ℝ) (hq : q ∈ Q) :
      ‖kernelProfileDerivative b r y φ q.1 q.2‖ ≤ C' := by
    exact (hC q hq).trans (le_max_left _ _)
  have hbound : Integrable (Set.indicator (Set.Icc (-R) R) (fun _ : ℝ ↦ C')) := by
    have hconst : IntegrableOn (fun _ : ℝ ↦ C') (Set.Icc (-R) R) :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    exact hconst.integrable_indicator measurableSet_Icc
  have hboundPoint : ∀ᵐ x : ℝ, ∀ s ∈ Metric.ball t (t / 2),
      ‖kernelProfileDerivative b r y φ s x‖ ≤
        Set.indicator (Set.Icc (-R) R) (fun _ : ℝ ↦ C') x := by
    apply Filter.Eventually.of_forall
    intro x s hs
    by_cases hx : x ∈ Set.Icc (-R) R
    · have hst : |s - t| < t / 2 := by
        simpa only [Metric.mem_ball, Real.dist_eq] using hs
      have hsQ : s ∈ Set.Icc (t / 2) (3 * t / 2) := by
        have hst' := abs_lt.mp hst
        constructor
        · linarith [ht, hst'.1]
        · linarith [hst'.2]
      have hq : (s, x) ∈ Q := ⟨hsQ, hx⟩
      simpa only [Set.indicator_of_mem hx] using hC' (s, x) hq
    · have hz₁ := hphi_zero s x hx
      have hz₂ := htime_zero s x hx
      simp [kernelProfileDerivative, hz₁, hz₂, hx]
  have hdiff : ∀ᵐ x : ℝ, ∀ s ∈ Metric.ball t (t / 2),
      HasDerivAt (kernelProfile b r y φ · x)
        (kernelProfileDerivative b r y φ s x) s := by
    apply Filter.Eventually.of_forall
    intro x s hs
    have hst : |s - t| < t / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hs
    have hst' := abs_lt.mp hst
    have hspos : 0 < s := by linarith [ht, hst'.1]
    convert hasDerivAt_kernelTest b r s x y φ hφ hspos using 1
    · rfl
    · change Real.exp (-b * s) *
        ((iteratedDeriv 2 (gaussKer s) (x - y) - b * gaussKer s (x - y)) *
          φ (r + s, x) + gaussKer s (x - y) * partialT φ (r + s, x)) = _
      ring
  have hball : Metric.ball t (t / 2) ∈ 𝓝 t := Metric.ball_mem_nhds t (by linarith)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball
    (Filter.Eventually.of_forall fun s => (hFcontinuous s).aestronglyMeasurable)
    hFint hFprimeContinuous.aestronglyMeasurable hboundPoint hbound hdiff
  exact h.2

private theorem integral_test_mul_gaussSecond (t y : ℝ) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) :
    ∫ x, φ x * iteratedDeriv 2 (fun z ↦ gaussKer t (z - y)) x =
      ∫ x, iteratedDeriv 2 φ x * gaussKer t (x - y) := by
  have hφ' : ContDiff ℝ (1 + 1) φ := by
    convert hφ using 1
    norm_num
  have hφ1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hφ').2.2
  have hφdiff : Differentiable ℝ φ := (contDiff_succ_iff_deriv.mp hφ').1
  have hφ1diff : Differentiable ℝ (deriv φ) := hφ1.differentiable (by norm_num)
  have hφ1c : HasCompactSupport (deriv φ) := hφc.deriv
  have hφ2c : HasCompactSupport (deriv (deriv φ)) := hφ1c.deriv
  have hgauss : ContDiff ℝ 2 (fun x ↦ gaussKer t (x - y)) := by
    have hbase : ContDiff ℝ 2 (gaussKer t) := by
      by_cases ht : 0 < t
      · have heq : gaussKer t = fun x ↦ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
            Real.exp (-(x ^ 2) / (4 * t)) := funext fun x ↦ by simp [gaussKer, ht]
        rw [heq]
        fun_prop
      · have heq : gaussKer t = 0 := by
          funext x
          simp [gaussKer, ht]
        rw [heq]
        exact contDiff_const
    exact hbase.comp (contDiff_id.sub contDiff_const)
  have hgauss' : ContDiff ℝ (1 + 1) (fun x ↦ gaussKer t (x - y)) := by
    convert hgauss using 1
    norm_num
  have hg1 : ContDiff ℝ 1 (deriv (fun x ↦ gaussKer t (x - y))) :=
    (contDiff_succ_iff_deriv.mp hgauss').2.2
  have hgdiff : Differentiable ℝ (fun x ↦ gaussKer t (x - y)) :=
    (contDiff_succ_iff_deriv.mp hgauss').1
  have hg1diff : Differentiable ℝ (deriv (fun x ↦ gaussKer t (x - y))) :=
    hg1.differentiable (by norm_num)
  have hgauss2 : deriv (deriv (fun x ↦ gaussKer t (x - y))) =
      iteratedDeriv 2 (fun z ↦ gaussKer t (z - y)) := by
    funext x
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
  have hcompactTerms : Integrable (fun x ↦ φ x *
      iteratedDeriv 2 (fun z ↦ gaussKer t (z - y)) x) := by
    apply integrable_mul_of_compact_left φ _ hφ.continuous
      (hgauss.continuous_iteratedDeriv 2 le_rfl)
      hφc
  have hcompactFirst : Integrable (fun x ↦ deriv φ x *
      deriv (fun z ↦ gaussKer t (z - y)) x) :=
    integrable_mul_of_compact_left (deriv φ) _ hφ1.continuous
      (hgauss.continuous_deriv (by norm_num)) hφ1c
  have hcompactBase : Integrable (fun x ↦ φ x *
      deriv (fun z ↦ gaussKer t (z - y)) x) :=
    integrable_mul_of_compact_left φ _ hφ.continuous
      (hgauss.continuous_deriv (by norm_num)) hφc
  have hcompactSecondBase : Integrable (fun x ↦ deriv φ x *
      gaussKer t (x - y)) :=
    integrable_mul_of_compact_left (deriv φ) _ hφ1.continuous
      hgauss.continuous hφ1c
  have hcompactSecond : Integrable (fun x ↦ deriv (deriv φ) x *
      (fun z ↦ gaussKer t (z - y)) x) :=
    integrable_mul_of_compact_left (deriv (deriv φ)) _
      (hφ1.continuous_deriv le_rfl)
      hgauss.continuous hφ2c
  have hparts1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := deriv (fun z ↦ gaussKer t (z - y))) (v := (1 : ℝ))
    (by simpa only [fderiv_apply_one_eq_deriv] using hcompactFirst)
    (by
      simpa only [fderiv_apply_one_eq_deriv, ← hgauss2] using hcompactTerms)
    (by simpa only [fderiv_apply_one_eq_deriv] using hcompactBase)
    (fun x hx ↦ (hφdiff x)) (fun x hx ↦ hg1diff x)
  have hparts2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := deriv φ) (g := fun z ↦ gaussKer t (z - y)) (v := (1 : ℝ))
    (by simpa only [fderiv_apply_one_eq_deriv] using hcompactSecond)
    (by simpa only [fderiv_apply_one_eq_deriv] using hcompactFirst)
    (by simpa only [fderiv_apply_one_eq_deriv] using hcompactSecondBase)
    (fun x hx ↦ hφ1diff x) (fun x hx ↦ hgdiff x)
  have hparts2' : ∫ x, deriv φ x * deriv (fun z ↦ gaussKer t (z - y)) x =
      -∫ x, deriv (deriv φ) x * gaussKer t (x - y) := by
    simpa only [fderiv_apply_one_eq_deriv] using hparts2
  calc
    ∫ x, φ x * iteratedDeriv 2 (fun z ↦ gaussKer t (z - y)) x =
        ∫ x, φ x * deriv (deriv (fun z ↦ gaussKer t (z - y))) x := by
      simp only [← hgauss2]
    _ = -∫ x, deriv φ x * deriv (fun z ↦ gaussKer t (z - y)) x := by
      simpa only [fderiv_apply_one_eq_deriv] using hparts1
    _ = ∫ x, deriv (deriv φ) x * (fun z ↦ gaussKer t (z - y)) x := by
      rw [hparts2']
      simp only [neg_neg]
    _ = ∫ x, iteratedDeriv 2 φ x * gaussKer t (x - y) := by
      simp only [iteratedDeriv_succ, iteratedDeriv_zero]

private theorem integral_kernelProfileDerivative_eq_heatSG (b r t y : ℝ)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (ht : 0 < t) :
    (∫ x, kernelProfileDerivative b r y φ t x) =
      heatSG b t (fun x ↦ partialXX φ (r + t, x) + partialT φ (r + t, x) -
        b * φ (r + t, x)) y := by
  let f : ℝ → ℝ := realSlice φ (r + t)
  let ft : ℝ → ℝ := realSlice (partialT φ) (r + t)
  let fxx : ℝ → ℝ := realSlice (partialXX φ) (r + t)
  let K : ℝ → ℝ := fun x ↦ gaussKer t (x - y)
  let K2 : ℝ → ℝ := fun x ↦ iteratedDeriv 2 (fun z ↦ gaussKer t (z - y)) x
  let A : ℝ := Real.exp (-b * t)
  obtain ⟨R, hR, hzero⟩ := exists_space_radius φ hφc
  have hsupport : tsupport φ ⊆ Set.univ ×ˢ Set.Icc (-R) R :=
    tsupport_space_interval φ R hzero
  have hfSupport : HasCompactSupport f := by
    exact hasCompactSupport_slice_of_tsupport_bound φ R (r + t) hsupport
  have htSupport : HasCompactSupport ft := by
    apply hasCompactSupport_slice_of_tsupport_bound (partialT φ) R (r + t)
    exact (tsupport_partialT_subset φ).trans hsupport
  have hxxSupport : HasCompactSupport fxx := by
    apply hasCompactSupport_slice_of_tsupport_bound (partialXX φ) R (r + t)
    exact (tsupport_partialXX_subset φ).trans hsupport
  have hfC : Continuous f := hφ.continuous.comp (continuous_const.prodMk continuous_id)
  have htC : Continuous ft :=
    (contDiff_partialT φ hφ).continuous.comp (continuous_const.prodMk continuous_id)
  have hxxC : Continuous fxx :=
    (contDiff_partialXX φ hφ).continuous.comp (continuous_const.prodMk continuous_id)
  have hderivF : deriv f = realSlice (partialX φ) (r + t) := by
    funext x
    exact (hasDerivAt_spaceSlice φ hφ (r + t) x).deriv
  have hderivF2 : iteratedDeriv 2 f = fxx := by
    funext x
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    rw [hderivF]
    exact (hasDerivAt_secondSpaceSlice φ hφ (r + t) x).deriv
  have hf2 : ContDiff ℝ 2 f := by
    have hcurve : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
        (fun x : ℝ => (r + t, x)) := contDiff_const.prodMk contDiff_id
    have h := hφ.comp hcurve
    exact h.of_le (by norm_num)
  have hKc : Continuous K := by
    have hbase : ContDiff ℝ 2 (gaussKer t) := by
      have heq : gaussKer t = fun x ↦ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x ^ 2) / (4 * t)) := funext fun x ↦ by simp [gaussKer, ht]
      rw [heq]
      fun_prop
    exact (hbase.comp (contDiff_id.sub contDiff_const)).continuous
  have hK2c : Continuous K2 := by
    have hbase : ContDiff ℝ 2 (fun x ↦ gaussKer t (x - y)) := by
      have heq : gaussKer t = fun x ↦ (4 * Real.pi * t) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-(x ^ 2) / (4 * t)) := funext fun x ↦ by simp [gaussKer, ht]
      rw [heq]
      fun_prop
    simpa only [K2] using hbase.continuous_iteratedDeriv 2 le_rfl
  have hKf : Integrable (fun x ↦ K x * f x) :=
    integrable_mul_of_compact_right K f hKc hfC hfSupport
  have hKft : Integrable (fun x ↦ K x * ft x) :=
    integrable_mul_of_compact_right K ft hKc htC htSupport
  have hKfxx : Integrable (fun x ↦ K x * fxx x) :=
    integrable_mul_of_compact_right K fxx hKc hxxC hxxSupport
  have hK2f : Integrable (fun x ↦ K2 x * f x) :=
    integrable_mul_of_compact_right K2 f hK2c hfC hfSupport
  have hK2minusKf : Integrable (fun x ↦ (K2 x - b * K x) * f x) := by
    apply integrable_mul_of_compact_right (fun x ↦ K2 x - b * K x) f
    · exact hK2c.sub (continuous_const.mul hKc)
    · exact hfC
    · exact hfSupport
  have hIBP : ∫ x, f x * K2 x = ∫ x, fxx x * K x := by
    have h := integral_test_mul_gaussSecond t y f hf2 hfSupport
    simpa only [K, hderivF2] using h
  have hIBP' : ∫ x, K2 x * f x = ∫ x, fxx x * K x := by
    calc
      ∫ x, K2 x * f x = ∫ x, f x * K2 x := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x ↦ mul_comm (K2 x) (f x)
      _ = ∫ x, fxx x * K x := hIBP
  have hsub : ∫ x, (K2 x - b * K x) * f x =
      (∫ x, K2 x * f x) - b * (∫ x, K x * f x) := by
    have hBKf : Integrable (fun x ↦ b * (K x * f x)) :=
      hKf.const_mul b
    calc
      ∫ x, (K2 x - b * K x) * f x =
          ∫ x, (K2 x * f x - b * (K x * f x)) := by
        congr 1
        funext x
        ring
      _ = (∫ x, K2 x * f x) - ∫ x, b * (K x * f x) := integral_sub hK2f hBKf
      _ = (∫ x, K2 x * f x) - b * (∫ x, K x * f x) := by
        rw [integral_const_mul]
  have hfirst : ∫ x, A *
      ((K2 x - b * K x) * f x + K x * ft x) =
        A * ((∫ x, K2 x * f x) - b * (∫ x, K x * f x) + ∫ x, K x * ft x) := by
    calc
      ∫ x, A * ((K2 x - b * K x) * f x + K x * ft x) =
          A * ∫ x, ((K2 x - b * K x) * f x + K x * ft x) := integral_const_mul A _
      _ = A * ((∫ x, (K2 x - b * K x) * f x) + ∫ x, K x * ft x) := by
        rw [integral_add hK2minusKf hKft]
      _ = _ := by rw [hsub]
  have htargetAdd : ∫ x, K x * (fxx x + ft x - b * f x) =
      (∫ x, K x * fxx x) + (∫ x, K x * ft x) - b * (∫ x, K x * f x) := by
    have hBF : Integrable (fun x ↦ b * (K x * f x)) := hKf.const_mul b
    have hinner : Integrable (fun x ↦ K x * fxx x + K x * ft x) := hKfxx.add hKft
    calc
      ∫ x, K x * (fxx x + ft x - b * f x) =
          ∫ x, (K x * fxx x + K x * ft x) - b * (K x * f x) := by
        congr 1
        funext x
        ring
      _ = (∫ x, K x * fxx x + K x * ft x) - ∫ x, b * (K x * f x) :=
        integral_sub hinner hBF
      _ = _ := by rw [integral_add hKfxx hKft, integral_const_mul]
  have htarget : ∫ x, A * (K x * (fxx x + ft x - b * f x)) =
      A * ((∫ x, K x * fxx x) + (∫ x, K x * ft x) -
        b * (∫ x, K x * f x)) := by
    rw [integral_const_mul, htargetAdd]
  have hcomm : ∫ x, fxx x * K x = ∫ x, K x * fxx x := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ mul_comm (fxx x) (K x)
  have hprofile :
      (∫ x, kernelProfileDerivative b r y φ t x) =
        A * ((∫ x, K x * fxx x) + (∫ x, K x * ft x) -
          b * (∫ x, K x * f x)) := by
    have hshift : (fun x : ℝ => iteratedDeriv 2 (gaussKer t) (x - y)) = K2 := by
      simpa only [K2] using (iteratedDeriv_comp_sub_const (n := 2) (gaussKer t) y).symm
    have hshift' (x : ℝ) : iteratedDeriv 2 (gaussKer t) (x - y) = K2 x :=
      congrFun hshift x
    change ∫ x, A * ((iteratedDeriv 2 (gaussKer t) (x - y) - b * K x) * f x +
      K x * ft x) = _
    simp_rw [hshift']
    rw [hfirst, hIBP', hcomm]
    ring
  have hheat : heatSG b t (fun x ↦ fxx x + ft x - b * f x) y =
      ∫ x, A * (K x * (fxx x + ft x - b * f x)) := by
    unfold heatSG
    simp only [ht, smul_eq_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x ↦ by
      change A * gaussKer t (y - x) * (fxx x + ft x - b * f x) =
        A * (K x * (fxx x + ft x - b * f x))
      have heven : gaussKer t (y - x) = gaussKer t (x - y) := by
        simp only [gaussKer, ite_eq_left ht]
        congr 1
        congr 1
        ring
      rw [heven]
      dsimp [A, K]
      ring
  have hheat' : heatSG b t (fun x ↦ fxx x + ft x - b * f x) y =
      heatSG b t (fun x ↦ partialXX φ (r + t, x) + partialT φ (r + t, x) -
        b * φ (r + t, x)) y := by
    simp only [fxx, ft, f, realSlice]
  calc
    ∫ x, kernelProfileDerivative b r y φ t x =
        A * ((∫ x, K x * fxx x) + (∫ x, K x * ft x) -
          b * (∫ x, K x * f x)) := hprofile
    _ = ∫ x, A * (K x * (fxx x + ft x - b * f x)) := htarget.symm
    _ = heatSG b t (fun x ↦ fxx x + ft x - b * f x) y := hheat.symm
    _ = heatSG b t (fun x ↦ partialXX φ (r + t, x) + partialT φ (r + t, x) -
        b * φ (r + t, x)) y := hheat'

private theorem bound_smooth_test (φ : ℝ × ℝ → ℝ) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) : ∃ C, ∀ q, ‖φ q‖ ≤ C := by
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hφ.continuousOn
  refine ⟨max C 0, fun q ↦ ?_⟩
  by_cases hq : q ∈ tsupport φ
  · exact (hC q hq).trans (le_max_left _ _)
  · have hz : φ q = 0 := image_eq_zero_of_notMem_tsupport hq
    simp only [hz, norm_zero]
    exact le_max_right _ _

private theorem continuousOn_moving_heatSG (b r y T : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ContinuousOn (fun t ↦ heatSG b t (realSlice φ (r + t)) y) (Set.Icc 0 T) := by
  have htc : HasCompactSupport (partialT φ) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_partialT_subset φ)
  obtain ⟨C, hC⟩ := bound_smooth_test (partialT φ) (contDiff_partialT φ hφ).continuous htc
  have hdiff (s t x : ℝ) : ‖φ (r + s, x) - φ (r + t, x)‖ ≤ C * ‖s - t‖ := by
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ ↦ (hasDerivAt_timeSlice φ hφ r v x).hasDerivWithinAt)
      (fun v _ ↦ hC (r + v, x)) convex_univ (Set.mem_univ t) (Set.mem_univ s)
  intro t ht
  have hfixed : ContinuousOn (fun s ↦ heatSG b s (realSlice φ (r + t)) y)
      (Set.Icc 0 T) := by
    have H := ((isBUC_smooth_realSlice φ hφ hφc (r + t)).1.isBUCOn_heatSG b T).2
    apply H.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
    exact fun s hs ↦ ⟨hs, Set.mem_univ y⟩
  have hbound (s : ℝ) (hs : s ∈ Set.Icc 0 T) :
      ‖heatSG b s (realSlice φ (r + s)) y - heatSG b s (realSlice φ (r + t)) y‖ ≤
        Real.exp (-b * s) * (C * ‖s - t‖) := by
    have hf := (isBUC_smooth_realSlice φ hφ hφc (r + s)).1
    have hg := (isBUC_smooth_realSlice φ hφ hφc (r + t)).1
    rw [← Pi.sub_apply, ← heatSG_sub b s _ _ hf.2.continuous hg.2.continuous hf.1 hg.1]
    exact norm_heatSG_le b s hs.1 _ (hf.2.continuous.sub hg.2.continuous)
      (C * ‖s - t‖) (fun x ↦ hdiff s t x) y
  have hlim : Tendsto (fun s : ℝ ↦ Real.exp (-b * s) * (C * ‖s - t‖))
      (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    have H : ContinuousAt (fun s : ℝ ↦ Real.exp (-b * s) * (C * ‖s - t‖)) t := by
      fun_prop
    simpa only [sub_self, norm_zero, mul_zero] using H.tendsto.mono_left nhdsWithin_le_nhds
  have hzero : Tendsto (fun s ↦ heatSG b s (realSlice φ (r + s)) y -
      heatSG b s (realSlice φ (r + t)) y) (𝓝[Set.Icc 0 T] t) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      ((show ∀ᶠ s in 𝓝[Set.Icc 0 T] t, s ∈ Set.Icc 0 T from self_mem_nhdsWithin).mono
        fun s hs ↦ hbound s hs) hlim
  have H := hzero.add (hfixed t ht)
  exact (by simpa only [zero_add, sub_add_cancel] using H :
    Tendsto _ _ _)

private theorem integral_kernelProfile_eq_heatSG (b r t y : ℝ) (φ : ℝ × ℝ → ℝ)
    (ht : 0 < t) :
    (∫ x, kernelProfile b r y φ t x) = heatSG b t (realSlice φ (r + t)) y := by
  simp only [kernelProfile, heatSG, ite_eq_left ht, realSlice, smul_eq_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  have heven : gaussKer t (x - y) = gaussKer t (y - x) := by
    simp only [gaussKer, ite_eq_left ht]
    congr 1
    congr 1
    ring
  rw [heven]

private theorem contDiff_opL (b : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (opL b φ) := by
  exact ((contDiff_partialT φ hφ).neg.sub (contDiff_partialXX φ hφ)).add
    (contDiff_const.mul hφ)

private theorem hasCompactSupport_opL (b : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφc : HasCompactSupport φ) : HasCompactSupport (opL b φ) := by
  have ht : HasCompactSupport (partialT φ) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_partialT_subset φ)
  have hxx : HasCompactSupport (partialXX φ) :=
    hφc.of_isClosed_subset (isClosed_tsupport _) (tsupport_partialXX_subset φ)
  exact (ht.neg.sub hxx).add hφc.mul_left

private theorem hasDerivAt_moving_heatSG (b r t y : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (ht : 0 < t) :
    HasDerivAt (fun s ↦ heatSG b s (realSlice φ (r + s)) y)
      (-heatSG b t (realSlice (opL b φ) (r + t)) y) t := by
  have H := hasDerivAt_integral_kernelProfile b r t y φ hφ hφc ht
  rw [integral_kernelProfileDerivative_eq_heatSG b r t y φ hφ hφc ht] at H
  have heq : (fun x ↦ partialXX φ (r + t, x) + partialT φ (r + t, x) -
      b * φ (r + t, x)) = fun x ↦ -(realSlice (opL b φ) (r + t) x) := by
    funext x
    change fderiv ℝ (fun q' ↦ fderiv ℝ φ q' (0, 1)) (r + t, x) (0, 1) +
      fderiv ℝ φ (r + t, x) (1, 0) - b * φ (r + t, x) =
      -(-fderiv ℝ φ (r + t, x) (1, 0) -
        fderiv ℝ (fun q' ↦ fderiv ℝ φ q' (0, 1)) (r + t, x) (0, 1) +
          b * φ (r + t, x))
    ring
  have hneg : heatSG b t (fun x ↦ -(realSlice (opL b φ) (r + t) x)) y =
      -heatSG b t (realSlice (opL b φ) (r + t)) y := by
    simp only [heatSG, ite_eq_left ht, smul_neg, integral_neg]
  rw [heq, hneg] at H
  apply H.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with s hs
  exact (integral_kernelProfile_eq_heatSG b r s y φ hs).symm

/-- Lemma S2.8 (kernel identity against test functions). -/
theorem kernel_identity (b r y : ℝ) (hr : 0 ≤ r) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    ∫ τ in Set.Ioi 0, ∫ x, Real.exp (-b * τ) * gaussKer τ (x - y) * opL b φ (r + τ, x) =
      φ (r, y) := by
  have hLc := hasCompactSupport_opL b φ hφc
  have hLd := contDiff_opL b φ hφ
  obtain ⟨T₀, hT₀, hz₀⟩ := exists_time_radius φ hφc
  obtain ⟨T₁, hT₁, hz₁⟩ := exists_time_radius (opL b φ) hLc
  let T := T₀ + T₁ + 1
  have hT : 0 < T := by dsimp [T]; linarith
  let F : ℝ → ℝ := fun t ↦ heatSG b t (realSlice φ (r + t)) y
  let H : ℝ → ℝ := fun t ↦ heatSG b t (realSlice (opL b φ) (r + t)) y
  have hzero (s : ℝ) (hs : T ≤ s) : H s = 0 := by
    have hz : realSlice (opL b φ) (r + s) = 0 := by
      funext x
      apply hz₁ (r + s)
      dsimp [T] at hs
      exact (by linarith : T₁ ≤ r + s).trans (le_abs_self _)
    simp only [H, hz, heatSG, Pi.zero_apply, smul_zero, integral_zero, ite_self]
  have hFT : F T = 0 := by
    have hz : realSlice φ (r + T) = 0 := by
      funext x
      apply hz₀ (r + T)
      dsimp [T]
      exact (by linarith : T₀ ≤ r + (T₀ + T₁ + 1)).trans (le_abs_self _)
    simp only [F, hz, heatSG, Pi.zero_apply, smul_zero, integral_zero, ite_self]
  have hF0 : F 0 = φ (r, y) := by
    simp only [F, heatSG, lt_self_iff_false, ite_false, realSlice, add_zero]
  have hFc : ContinuousOn F (Set.Icc 0 T) :=
    continuousOn_moving_heatSG b r y T φ hφ hφc
  have hHc : ContinuousOn H (Set.Icc 0 T) :=
    continuousOn_moving_heatSG b r y T (opL b φ) hLd hLc
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f' := fun t ↦ -H t) hT.le hFc
    (fun t ht ↦ hasDerivAt_moving_heatSG b r t y φ hφ hφc ht.1)
    (hHc.neg.intervalIntegrable_of_Icc hT.le)
  have hI : (∫ t in (0 : ℝ)..T, H t) = φ (r, y) := by
    rw [intervalIntegral.integral_neg, hFT, hF0] at hFTC
    linarith
  calc
    (∫ τ in Set.Ioi 0, ∫ x, Real.exp (-b * τ) * gaussKer τ (x - y) *
        opL b φ (r + τ, x)) = ∫ τ in Set.Ioi 0, H τ := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      exact integral_kernelProfile_eq_heatSG b r t y (opL b φ) ht
    _ = ∫ τ in Set.Ioc 0 T, H τ := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (show Set.Ioc 0 T ⊆ Set.Ioi 0 from fun t ht ↦ ht.1)
      intro t ht
      apply hzero t
      have ht' : ¬t ≤ T := fun h ↦ ht.2 ⟨ht.1, h⟩
      exact (lt_of_not_ge ht').le
    _ = ∫ τ in (0 : ℝ)..T, H τ := (intervalIntegral.integral_of_le hT.le).symm
    _ = φ (r, y) := hI

private theorem measurable_heatKerM_pair (M : ℝ) (hM : 0 < M) :
    Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ heatKerM M p.1.1 p.1.2 p.2) := by
  classical
  let D : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    {p | 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧ p.2.2 ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)}
  have hD : MeasurableSet D := by
    exact (measurableSet_lt measurable_const measurable_snd.fst).inter
      ((measurableSet_lt measurable_snd.fst measurable_fst.fst).inter
        (measurable_snd.snd measurableSet_Ico))
  have hc : ContinuousOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      perHeat M (p.1.1 - p.2.1) p.1.2 p.2.2) D := by
    apply (perHeat_spec M hM).1.continuousOn.comp
      (by fun_prop : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (p.1.1 - p.2.1, p.1.2, p.2.2))).continuousOn
    exact fun p hp ↦ ⟨sub_pos.mpr hp.2.1, Set.mem_univ _⟩
  convert hc.measurable_piecewise continuous_zero.continuousOn hD using 1
  funext p
  by_cases hp : p ∈ D
  · rw [Set.piecewise_eq_of_mem D _ _ hp]
    exact Set.indicator_of_mem (show p.2 ∈ Set.Ioo 0 p.1.1 ×ˢ
      Set.Ico (-(Real.pi * M)) (Real.pi * M) from ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩) _
  · rw [Set.piecewise_eq_of_notMem D _ _ hp]
    apply Set.indicator_of_notMem
    intro h
    exact hp ⟨h.1.1, h.1.2, h.2⟩

private theorem linearObject_wiener_average {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W)
    {E : Type*} [TopologicalSpace E] [CompactSpace E]
    [TopologicalSpace.MetrizableSpace E] [MeasurableSpace E] [BorelSpace E]
    (m : Measure E) [IsFiniteMeasure m] (q : E → ℝ × ℝ) (hq : Continuous q)
    (ht : ∀ e, 0 ≤ (q e).1) (M : ℝ) (hM : 0 < M) (a : E → ℝ)
    (ha : Measurable a) (hab : ∃ C, ∀ e, |a e| ≤ C) :
    (fun ω ↦ ∫ e, (a e : ℂ) * linearObject M W ω (q e) ∂m) =ᵐ[P]
      fun ω ↦ (Real.sqrt 2 : ℂ) * cnoise W
        (fun z ↦ ∫ e, a e * heatKerM M (q e).1 (q e).2 z ∂m) 0 ω := by
  let c : ℂ := (Real.sqrt 2 : ℂ)
  have hc : c ≠ 0 := by
    dsimp [c]
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  let Y : E → Ω → ℂ := fun e ω ↦ c⁻¹ * linearObject M W ω (q e)
  let h₁ : E → ℝ × ℝ → ℝ := fun e ↦ heatKerM M (q e).1 (q e).2
  let h₂ : E → ℝ × ℝ → ℝ := fun _ ↦ 0
  have hm₁ (e : E) : MemLp (h₁ e) 2 stMeasure := memLp_heatKerM M _ _ hM
  have hm₂ (e : E) : MemLp (h₂ e) 2 stMeasure := MemLp.zero
  have hcont₁ : Continuous (fun e ↦ (hm₁ e).toLp (h₁ e)) :=
    (continuous_heatKerM M hM).comp hq
  have hcont₂ : Continuous (fun e ↦ (hm₂ e).toLp (h₂ e)) := by
    change Continuous (fun _ : E ↦ (0 : Lp ℝ 2 stMeasure))
    exact continuous_const
  have hj₁ : Measurable (Function.uncurry h₁) :=
    (measurable_heatKerM_pair M hM).comp ((hq.measurable.comp measurable_fst).prodMk
      measurable_snd)
  have hj₂ : Measurable (Function.uncurry h₂) := measurable_const
  have hmZ : Measurable (linearObject M W) :=
    (hW.measurable_linearObject M hM).1.mono (hW.windowSigma_le (Set.Ioi 0)) le_rfl
  have hY : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω ↦ continuous_const.mul ((linearObject M W ω).continuous.comp hq))
      (fun e ↦ measurable_const.mul ((ContinuousMap.measurable_eval (q e)).comp hmZ))
  have hYe (e : E) : Y e =ᵐ[P] cnoise W (h₁ e) (h₂ e) := by
    filter_upwards [hW.linearObject_ae_eq M hM (q e),
      hW.rnoise_ae_eq_cnoise (h₁ e) (hm₁ e)] with ω hω hn
    dsimp [Y]
    rw [hω, max_eq_left (ht e)]
    change c⁻¹ * (c * rnoise W (h₁ e) ω) = _
    rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    exact hn
  have hF := (hW.wienerFubini m h₁ h₂ hm₁ hm₂ hcont₁ hcont₂ hj₁ hj₂ Y hY hYe
    a ha hab).2
  have hz : (fun z ↦ ∫ e, a e * h₂ e z ∂m) = 0 := by
    funext z
    simp only [h₂, Pi.zero_apply, mul_zero, integral_zero]
  rw [hz] at hF
  filter_upwards [hF] with ω hω
  rw [← hω, ← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun e ↦ by
    dsimp [Y]
    change (a e : ℂ) * _ = c * ((a e : ℂ) * (c⁻¹ * _))
    field_simp

private theorem perHeat_interval_mass (M t y a : ℝ) (hM : 0 < M) (ht : 0 < t)
    (n : ℕ) :
    (∫ x in a..a + n * (2 * Real.pi * M), perHeat M t x y) =
      (n : ℝ) * Real.exp (-t) := by
  have hp : Function.Periodic (fun x ↦ perHeat M t x y) (2 * Real.pi * M) :=
    fun x ↦ (perHeat_spec M hM).2.2.2.2 t x y
  have hcont : Continuous (fun x ↦ perHeat M t x y) := by
    rw [← continuousOn_univ]
    apply (perHeat_spec M hM).1.continuousOn.comp
      (by fun_prop : Continuous (fun x : ℝ ↦ (t, x, y))).continuousOn
    exact fun x _ ↦ ⟨ht, Set.mem_univ _⟩
  have hbase : (∫ x in a..a + 2 * Real.pi * M, perHeat M t x y) =
      Real.exp (-t) := by
    rw [hp.intervalIntegral_add_eq a (-(Real.pi * M))]
    have hend : -(Real.pi * M) + 2 * Real.pi * M = Real.pi * M := by ring
    rw [hend]
    have hs : (fun x ↦ perHeat M t x y) = fun x ↦ perHeat M t y x :=
      funext fun x ↦ (perHeat_spec M hM).2.2.1 t x y
    rw [hs]
    exact (perHeat_mass_chapman M t t y y hM ht ht).1
  have hn := hp.intervalIntegral_add_zsmul_eq (n : ℤ) a
    (fun u v ↦ hcont.intervalIntegrable u v)
  simpa only [zsmul_eq_mul, Int.cast_natCast, hbase] using hn

private theorem measurable_perHeat_pair (M y : ℝ) (hM : 0 < M) :
    Measurable (fun q : ℝ × ℝ ↦ perHeat M q.1 q.2 y) := by
  let D : Set (ℝ × ℝ) := Set.Ioi 0 ×ˢ Set.univ
  have hc : ContinuousOn (fun q : ℝ × ℝ ↦ perHeat M q.1 q.2 y) D := by
    apply (perHeat_spec M hM).1.continuousOn.comp
      (by fun_prop : Continuous (fun q : ℝ × ℝ ↦ (q.1, q.2, y))).continuousOn
    exact fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩
  have hm := hc.measurable_piecewise continuous_zero.continuousOn
    (measurableSet_Ioi.prod MeasurableSet.univ)
  convert hm using 1
  funext q
  by_cases hq : q ∈ D
  · rw [Set.piecewise_eq_of_mem D _ _ hq]
  · rw [Set.piecewise_eq_of_notMem D _ _ hq]
    have ht : ¬0 < q.1 := fun ht ↦ hq ⟨ht, Set.mem_univ _⟩
    simp only [perHeat, qKer, gaussKer, ite_eq_right ht, mul_zero, tsum_zero, Pi.zero_apply]

private theorem integrableOn_perHeat_rectangle (M T y a : ℝ) (hM : 0 < M)
    (n : ℕ) :
    IntegrableOn (fun q : ℝ × ℝ ↦ perHeat M q.1 q.2 y)
      (Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  let ν : Measure ℝ := volume.restrict (Set.Icc a (a + n * (2 * Real.pi * M)))
  have hmeas := (measurable_perHeat_pair M y hM).aestronglyMeasurable
    (μ := μ.prod ν)
  rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
  apply (integrable_prod_iff hmeas).mpr
  have hsection (t : ℝ) (ht : 0 < t) :
      Integrable (fun x ↦ perHeat M t x y) ν := by
    have hc : Continuous (fun x ↦ perHeat M t x y) := by
      rw [← continuousOn_univ]
      apply (perHeat_spec M hM).1.continuousOn.comp
        (by fun_prop : Continuous (fun x : ℝ ↦ (t, x, y))).continuousOn
      exact fun x _ ↦ ⟨ht, Set.mem_univ _⟩
    exact hc.continuousOn.integrableOn_compact isCompact_Icc
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hsection t ht.1
  · have hc : Continuous (fun t : ℝ ↦ (n : ℝ) * Real.exp (-t)) := by fun_prop
    have hi : Integrable (fun t : ℝ ↦ (n : ℝ) * Real.exp (-t)) μ :=
      (hc.continuousOn.integrableOn_compact (K := Set.Icc 0 T) isCompact_Icc).mono_set
        Set.Ioc_subset_Icc_self
    apply hi.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hnorm : (fun x : ℝ ↦ ‖perHeat M t x y‖) = fun x ↦ perHeat M t x y := by
      funext x
      exact Real.norm_of_nonneg ((perHeat_spec M hM).2.1 t x y ht.1).le
    rw [hnorm]
    have hlen : a ≤ a + n * (2 * Real.pi * M) := by
      have hp : 0 ≤ (n : ℝ) * (2 * Real.pi * M) := by positivity
      linarith
    change (n : ℝ) * Real.exp (-t) = ∫ x in Set.Icc a
      (a + n * (2 * Real.pi * M)), perHeat M t x y
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hlen]
    exact (perHeat_interval_mass M t y a hM ht.1 n).symm

private theorem qKer_nonneg (t x : ℝ) : 0 ≤ qKer t x := by
  unfold qKer gaussKer
  split_ifs <;> positivity

private theorem summable_qKer_images (M t x y : ℝ) (hM : 0 < M) :
    Summable (fun m : ℤ ↦ qKer t (x - y + 2 * Real.pi * m * M)) := by
  by_cases ht : 0 < t
  · by_contra hn
    have hz : perHeat M t x y = 0 := tsum_eq_zero_of_not_summable hn
    exact (ne_of_gt ((perHeat_spec M hM).2.1 t x y ht)) hz
  · simp only [qKer, gaussKer, ite_eq_right ht, mul_zero]
    exact summable_zero

private theorem image_sum_exchange (M T y a : ℝ) (hM : 0 < M) (n : ℕ)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ q, ‖f q‖ ≤ C) :
    (∫ q in Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M)),
      perHeat M q.1 q.2 y * f q) =
      ∑' m : ℤ, ∫ q in Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M)),
        qKer q.1 (q.2 - y + 2 * Real.pi * m * M) * f q := by
  let K := Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M))
  let μ : Measure (ℝ × ℝ) := volume.restrict K
  let F : ℤ → ℝ × ℝ → ℝ := fun m q ↦
    qKer q.1 (q.2 - y + 2 * Real.pi * m * M) * f q
  have hFm (m : ℤ) : Measurable (F m) := by
    have hq : Measurable (fun q : ℝ × ℝ ↦
        qKer q.1 (q.2 - y + 2 * Real.pi * m * M)) := by
      unfold qKer gaussKer
      apply Measurable.mul (by fun_prop)
      exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
        (by fun_prop) measurable_const
    exact hq.mul hf
  obtain ⟨C, hC⟩ := hb
  have hi : Integrable (fun q ↦ perHeat M q.1 q.2 y * f q) μ :=
    (integrableOn_perHeat_rectangle M T y a hM n).mul_bdd
      hf.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hC)
  have hnorm (q : ℝ × ℝ) : (∑' m : ℤ, ‖F m q‖ₑ) =
      ‖perHeat M q.1 q.2 y * f q‖ₑ := by
    have hsum := summable_qKer_images M q.1 q.2 y hM
    have hn (m : ℤ) : 0 ≤ qKer q.1 (q.2 - y + 2 * Real.pi * m * M) :=
      qKer_nonneg _ _
    have hpn : 0 ≤ perHeat M q.1 q.2 y := tsum_nonneg hn
    have hterm (m : ℤ) : ‖F m q‖ₑ =
        ENNReal.ofReal (qKer q.1 (q.2 - y + 2 * Real.pi * m * M) * ‖f q‖) := by
      rw [← enorm_norm, Real.enorm_of_nonneg (norm_nonneg _)]
      simp only [F, norm_mul, Real.norm_of_nonneg (hn m)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (hn m) (norm_nonneg _))
      (hsum.mul_right ‖f q‖), tsum_mul_right]
    rw [← enorm_norm, Real.enorm_of_nonneg (norm_nonneg _), norm_mul,
      Real.norm_of_nonneg hpn]
    rfl
  have hfinite : (∑' m : ℤ, ∫⁻ q, ‖F m q‖ₑ ∂μ) ≠ ∞ := by
    rw [← lintegral_tsum (fun m ↦ (hFm m).enorm.aemeasurable),
      show (fun q ↦ ∑' m : ℤ, ‖F m q‖ₑ) =
        (fun q ↦ ‖perHeat M q.1 q.2 y * f q‖ₑ) from funext hnorm]
    exact hi.hasFiniteIntegral.ne
  have heq (q : ℝ × ℝ) : (∑' m : ℤ, F m q) = perHeat M q.1 q.2 y * f q := by
    exact tsum_mul_right
  change (∫ q, perHeat M q.1 q.2 y * f q ∂μ) = ∑' m : ℤ, ∫ q, F m q ∂μ
  rw [← show (fun q ↦ ∑' m : ℤ, F m q) =
    (fun q ↦ perHeat M q.1 q.2 y * f q) from funext heq]
  exact integral_tsum (fun m ↦ (hFm m).aestronglyMeasurable) hfinite

private theorem measurable_qKer_image (y M : ℝ) (m : ℤ) :
    Measurable (fun q : ℝ × ℝ ↦ qKer q.1 (q.2 - y + 2 * Real.pi * m * M)) := by
  unfold qKer gaussKer
  apply Measurable.mul (by fun_prop)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

private theorem integrable_qKer_image_rectangle (M T y a : ℝ) (hM : 0 < M) (n : ℕ)
    (f : ℝ × ℝ → ℝ) (hf : Measurable f) (hb : ∃ C, ∀ q, ‖f q‖ ≤ C) (m : ℤ) :
    IntegrableOn (fun q : ℝ × ℝ ↦
      qKer q.1 (q.2 - y + 2 * Real.pi * m * M) * f q)
      (Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M))) := by
  obtain ⟨C, hC⟩ := hb
  have hi := (integrableOn_perHeat_rectangle M T y a hM n).mul_bdd
    hf.aestronglyMeasurable.restrict (Filter.Eventually.of_forall hC)
  apply hi.norm.mono' ((measurable_qKer_image y M m).mul hf).aestronglyMeasurable.restrict
  apply Filter.Eventually.of_forall
  intro q
  have hsum := summable_qKer_images M q.1 q.2 y hM
  have hle : qKer q.1 (q.2 - y + 2 * Real.pi * m * M) ≤ perHeat M q.1 q.2 y :=
    hsum.le_tsum m (fun k _ ↦ qKer_nonneg _ _)
  have hpn : 0 ≤ perHeat M q.1 q.2 y := tsum_nonneg fun k ↦ qKer_nonneg _ _
  dsimp only [Pi.mul_apply]
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (qKer_nonneg _ _),
    Real.norm_of_nonneg hpn]
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private theorem kernel_identity_rectangle (M T r y a : ℝ) (hM : 0 < M) (hr : 0 ≤ r)
    (n : ℕ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hs : ∀ t x, x ∉ Set.Icc a (a + n * (2 * Real.pi * M)) → opL 1 φ (t, x) = 0)
    (ht : ∀ t, T < t → ∀ x, opL 1 φ (r + t, x) = 0) :
    (∫ q in Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M)),
      qKer q.1 (q.2 - y) * opL 1 φ (r + q.1, q.2)) = φ (r, y) := by
  let f : ℝ × ℝ → ℝ := fun q ↦ opL 1 φ (r + q.1, q.2)
  have hf : Measurable f := ((contDiff_opL 1 φ hφ).continuous.comp (by fun_prop)).measurable
  obtain ⟨C, hC⟩ := bound_smooth_test (opL 1 φ) (contDiff_opL 1 φ hφ).continuous
    (hasCompactSupport_opL 1 φ hφc)
  have hb : ∃ C, ∀ q, ‖f q‖ ≤ C := ⟨C, fun q ↦ hC (r + q.1, q.2)⟩
  have hi := integrable_qKer_image_rectangle M T y a hM n f hf hb 0
  simp only [Int.cast_zero, mul_zero, zero_mul, add_zero, f] at hi
  rw [Measure.volume_eq_prod ℝ ℝ] at hi ⊢
  rw [setIntegral_prod _ hi]
  have hinner (t : ℝ) :
      (∫ x in Set.Icc a (a + n * (2 * Real.pi * M)), qKer t (x - y) *
        opL 1 φ (r + t, x)) = ∫ x, qKer t (x - y) * opL 1 φ (r + t, x) := by
    symm
    rw [← setIntegral_univ]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
      (Set.subset_univ _)
    intro x hx
    rw [hs (r + t) x hx.2, mul_zero]
  simp_rw [hinner]
  calc
    (∫ t in Set.Ioc 0 T, ∫ x, qKer t (x - y) * opL 1 φ (r + t, x)) =
        ∫ t in Set.Ioi 0, ∫ x, qKer t (x - y) * opL 1 φ (r + t, x) := by
      symm
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (show Set.Ioc 0 T ⊆ Set.Ioi 0 from fun t ht ↦ ht.1)
      intro t ht'
      have hT : T < t := lt_of_not_ge fun h ↦ ht'.2 ⟨ht'.1, h⟩
      simp only [ht t hT, mul_zero, integral_zero]
    _ = φ (r, y) := by
      simpa only [qKer, neg_one_mul] using kernel_identity 1 r y hr φ hφ hφc

private theorem periodic_kernel_identity_rectangle (M T r y a : ℝ) (hM : 0 < M)
    (hr : 0 ≤ r) (n : ℕ) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hs : ∀ t x, x ∉ Set.Icc a (a + n * (2 * Real.pi * M)) → opL 1 φ (t, x) = 0)
    (ht : ∀ t, T < t → ∀ x, opL 1 φ (r + t, x) = 0) :
    (∫ q in Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M)),
      perHeat M q.1 q.2 y * opL 1 φ (r + q.1, q.2)) = periodizeST M φ (r, y) := by
  let f : ℝ × ℝ → ℝ := fun q ↦ opL 1 φ (r + q.1, q.2)
  have hf : Measurable f := ((contDiff_opL 1 φ hφ).continuous.comp (by fun_prop)).measurable
  obtain ⟨C, hC⟩ := bound_smooth_test (opL 1 φ) (contDiff_opL 1 φ hφ).continuous
    (hasCompactSupport_opL 1 φ hφc)
  have hb : ∃ C, ∀ q, ‖f q‖ ≤ C := ⟨C, fun q ↦ hC (r + q.1, q.2)⟩
  rw [image_sum_exchange M T y a hM n f hf hb]
  have himage (m : ℤ) :
      (∫ q in Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M)),
        qKer q.1 (q.2 - y + 2 * Real.pi * m * M) * f q) =
          φ (r, y - 2 * Real.pi * m * M) := by
    have heq (x : ℝ) : x - y + 2 * Real.pi * m * M =
        x - (y - 2 * Real.pi * m * M) := by ring
    simp_rw [heq]
    exact kernel_identity_rectangle M T r (y - 2 * Real.pi * m * M) a
      hM hr n φ hφ hφc hs ht
  simp_rw [himage]
  unfold periodizeST
  have heq (m : ℤ) : φ (r, y - 2 * Real.pi * m * M) =
      φ (r, y + 2 * Real.pi * (-m) * M) := by
    congr 1
    ring_nf
  simp_rw [heq]
  simpa only [Equiv.neg_apply, Int.cast_neg] using
    (Equiv.neg ℤ).tsum_eq (fun m : ℤ ↦ φ (r, y + 2 * Real.pi * m * M))

private theorem compact_test_box (M : ℝ) (hM : 0 < M) (f : ℝ × ℝ → ℝ)
    (hc : HasCompactSupport f) :
    ∃ T a : ℝ, ∃ n : ℕ, 0 < T ∧
      (∀ t x, x ∉ Set.Icc a (a + n * (2 * Real.pi * M)) → f (t, x) = 0) ∧
      ∀ t, T < t → ∀ x, f (t, x) = 0 := by
  obtain ⟨R, hR, hz⟩ := exists_space_radius f hc
  obtain ⟨T, hT, ht⟩ := exists_time_radius f hc
  have hP : 0 < 2 * Real.pi * M := by positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * R / (2 * Real.pi * M))
  have hlen : 2 * R < n * (2 * Real.pi * M) := (div_lt_iff₀ hP).mp hn
  refine ⟨T, -R, n, hT, ?_, ?_⟩
  · intro t x hx
    apply hz t x
    by_contra habs
    have hh := abs_lt.mp (lt_of_not_ge habs)
    exact hx ⟨hh.1.le, by linarith [hh.2]⟩
  · intro t ht' x
    exact ht t (ht'.le.trans (le_abs_self t)) x

private theorem periodic_kernel_identity_Ioi (M r y : ℝ) (hM : 0 < M) (hr : 0 ≤ r)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    IntegrableOn (fun q : ℝ × ℝ ↦ perHeat M q.1 q.2 y * opL 1 φ (r + q.1, q.2))
        (Set.Ioi 0 ×ˢ Set.univ) ∧
      (∫ q in Set.Ioi 0 ×ˢ Set.univ,
        perHeat M q.1 q.2 y * opL 1 φ (r + q.1, q.2)) = periodizeST M φ (r, y) := by
  obtain ⟨T, a, n, hT, hs, ht⟩ := compact_test_box M hM (opL 1 φ)
    (hasCompactSupport_opL 1 φ hφc)
  let f : ℝ × ℝ → ℝ := fun q ↦ opL 1 φ (r + q.1, q.2)
  have hf : Measurable f := ((contDiff_opL 1 φ hφ).continuous.comp (by fun_prop)).measurable
  obtain ⟨C, hC⟩ := bound_smooth_test (opL 1 φ) (contDiff_opL 1 φ hφ).continuous
    (hasCompactSupport_opL 1 φ hφc)
  have hτ (t : ℝ) (htt : T < t) (x : ℝ) : opL 1 φ (r + t, x) = 0 :=
    ht (r + t) (by linarith) x
  have hi := (integrableOn_perHeat_rectangle M T y a hM n).mul_bdd
    hf.aestronglyMeasurable.restrict
      (Filter.Eventually.of_forall fun q ↦ hC (r + q.1, q.2))
  have hz (q : ℝ × ℝ)
      (hq : q ∈ (Set.Ioi 0 ×ˢ Set.univ) \
        (Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M)))) :
      perHeat M q.1 q.2 y * f q = 0 := by
    by_cases hx : q.2 ∈ Set.Icc a (a + n * (2 * Real.pi * M))
    · have hqt : T < q.1 := lt_of_not_ge fun h ↦ hq.2 ⟨⟨hq.1.1, h⟩, hx⟩
      simp only [f, hτ q.1 hqt, mul_zero]
    · simp only [f, hs (r + q.1) q.2 hx, mul_zero]
  have hsub : Set.Ioc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M)) ⊆
      Set.Ioi 0 ×ˢ Set.univ := fun q hq ↦ ⟨hq.1.1, Set.mem_univ _⟩
  refine ⟨IntegrableOn.of_forall_sdiff_eq_zero hi
    (measurableSet_Ioi.prod MeasurableSet.univ) hz, ?_⟩
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ioi.prod MeasurableSet.univ) hsub hz]
  exact periodic_kernel_identity_rectangle M T r y a hM hr n φ hφ hφc hs hτ

private theorem averaged_heatKerM (M r y : ℝ) (hM : 0 < M) (hr : 0 < r)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) :
    IntegrableOn (fun q : ℝ × ℝ ↦ opL 1 φ q * heatKerM M q.1 q.2 (r, y))
        (Set.Ici 0 ×ˢ Set.univ) ∧
      (∫ q in Set.Ici 0 ×ˢ Set.univ, opL 1 φ q * heatKerM M q.1 q.2 (r, y)) =
        fundRestrict M (periodizeST M φ) (r, y) := by
  by_cases hy : y ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  · let S : Set (ℝ × ℝ) := Set.Ioi r ×ˢ Set.univ
    have hS : MeasurableSet S := measurableSet_Ioi.prod MeasurableSet.univ
    let g : ℝ × ℝ → ℝ := fun q ↦ perHeat M (q.1 - r) q.2 y * opL 1 φ q
    let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.addLeft (r, 0)
    have hp : MeasurePreserving e volume volume := by
      have H := (measurePreserving_add_left (volume : Measure ℝ) r).prod
        (measurePreserving_add_left (volume : Measure ℝ) 0)
      rw [← Measure.volume_eq_prod] at H
      convert H using 1
      funext q
      rfl
    have hpre : e ⁻¹' S = Set.Ioi 0 ×ˢ Set.univ := by
      ext q
      change (r + q.1 ∈ Set.Ioi r ∧ 0 + q.2 ∈ Set.univ) ↔
        q.1 ∈ Set.Ioi 0 ∧ q.2 ∈ Set.univ
      simp only [Set.mem_Ioi, Set.mem_univ, and_true, lt_add_iff_pos_right]
    have hcomp : g ∘ e = fun q : ℝ × ℝ ↦
        perHeat M q.1 q.2 y * opL 1 φ (r + q.1, q.2) := by
      funext q
      change perHeat M (r + q.1 - r) (0 + q.2) y * opL 1 φ (r + q.1, 0 + q.2) = _
      simp only [add_sub_cancel_left, zero_add]
    have hsource := periodic_kernel_identity_Ioi M r y hM hr.le φ hφ hφc
    have hiff := hp.integrableOn_comp_preimage e.measurableEmbedding (f := g) (s := S)
    rw [hpre, hcomp] at hiff
    have hig : IntegrableOn g S := hiff.mp hsource.1
    have hc := hp.setIntegral_preimage_emb e.measurableEmbedding g S
    change (∫ q in e ⁻¹' S, (g ∘ e) q) = ∫ q in S, g q at hc
    rw [hpre, hcomp, hsource.2] at hc
    let A : ℝ × ℝ → ℝ := fun q ↦ opL 1 φ q * heatKerM M q.1 q.2 (r, y)
    have hA : A = S.indicator g := by
      funext q
      by_cases hq : q ∈ S
      · have hz : (r, y) ∈ Set.Ioo 0 q.1 ×ˢ
            Set.Ico (-(Real.pi * M)) (Real.pi * M) := ⟨⟨hr, hq.1⟩, hy⟩
        simp only [A, heatKerM, Set.indicator_of_mem hz, Set.indicator_of_mem hq, g]
        exact mul_comm _ _
      · have hz : (r, y) ∉ Set.Ioo 0 q.1 ×ˢ
            Set.Ico (-(Real.pi * M)) (Real.pi * M) := fun hz ↦ hq ⟨hz.1.2, Set.mem_univ _⟩
        simp only [A, heatKerM, Set.indicator_of_notMem hz, mul_zero,
          Set.indicator_of_notMem hq]
    have hiA : Integrable A := by
      rw [hA]
      exact hig.integrable_indicator hS
    refine ⟨hiA.integrableOn, ?_⟩
    change (∫ q in Set.Ici 0 ×ˢ Set.univ, A q) = _
    have hfull : (∫ q in Set.Ici 0 ×ˢ Set.univ, A q) = ∫ q, A q := by
      symm
      rw [← setIntegral_univ]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (Set.subset_univ _)
      intro q hq
      rw [hA, Set.indicator_of_notMem]
      intro hqS
      exact hq.2 ⟨hr.le.trans hqS.1.le, Set.mem_univ _⟩
    rw [hfull, hA, integral_indicator hS, ← hc]
    exact (Set.indicator_of_mem (show (r, y) ∈ Set.univ ×ˢ
      Set.Ico (-(Real.pi * M)) (Real.pi * M) from ⟨Set.mem_univ _, hy⟩) _).symm
  · have hz (q : ℝ × ℝ) : heatKerM M q.1 q.2 (r, y) = 0 := by
      apply Set.indicator_of_notMem
      exact fun h ↦ hy h.2
    have hzero : (fun q : ℝ × ℝ ↦ opL 1 φ q * heatKerM M q.1 q.2 (r, y)) = 0 := by
      funext q
      simp only [hz, mul_zero, Pi.zero_apply]
    rw [hzero]
    refine ⟨integrableOn_zero, ?_⟩
    change (∫ _ : ℝ × ℝ in Set.Ici 0 ×ˢ Set.univ, (0 : ℝ)) = _
    rw [integral_zero]
    exact (Set.indicator_of_notMem (show (r, y) ∉ Set.univ ×ˢ
      Set.Ico (-(Real.pi * M)) (Real.pi * M) from fun h ↦ hy h.2) _).symm

private theorem memLp_periodized_test (M : ℝ) (hM : 0 < M) (φ : ℝ × ℝ → ℝ)
    (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    MemLp (fundRestrict M (periodizeST M φ)) 2 stMeasure := by
  classical
  have : IsFiniteMeasureOnCompacts stMeasure := by unfold stMeasure; infer_instance
  have hmem (m : ℤ) : MemLp (fun z : ℝ × ℝ ↦
      φ (z.1, z.2 + 2 * Real.pi * m * M)) 2 stMeasure := by
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Homeomorph.addRight (0, 2 * Real.pi * m * M)
    have hc : Continuous (φ ∘ e) := hφ.comp e.continuous
    have hs := hφc.comp_homeomorph e
    have H := hc.memLp_of_hasCompactSupport (p := (2 : ℝ≥0∞)) (μ := stMeasure) hs
    convert H using 1
    funext z
    change φ (z.1, z.2 + 2 * Real.pi * m * M) =
      φ (z.1 + 0, z.2 + 2 * Real.pi * m * M)
    rw [add_zero]
  have hsum (s : Finset ℤ) : MemLp (fun z : ℝ × ℝ ↦
      ∑ m ∈ s, φ (z.1, z.2 + 2 * Real.pi * m * M)) 2 stMeasure := by
    induction s using Finset.induction_on with
    | empty =>
      apply (memLp_congr_ae (f := (0 : ℝ × ℝ → ℝ)) ?_).mp MemLp.zero
      exact Filter.Eventually.of_forall fun z ↦ by
        simp only [Finset.sum_empty, Pi.zero_apply]
    | @insert m s hm ih =>
      apply (memLp_congr_ae (f := (fun z ↦ φ (z.1, z.2 + 2 * Real.pi * m * M)) +
        (fun z ↦ ∑ k ∈ s, φ (z.1, z.2 + 2 * Real.pi * k * M))) ?_).mp
          ((hmem m).add ih)
      exact Filter.Eventually.of_forall fun z ↦ by
        change φ (z.1, z.2 + 2 * Real.pi * m * M) +
          (∑ k ∈ s, φ (z.1, z.2 + 2 * Real.pi * k * M)) = _
        dsimp only
        rw [Finset.sum_insert hm]
  obtain ⟨R, hR, hz⟩ := exists_space_radius φ hφc
  have hP : 0 < 2 * Real.pi * M := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((R + Real.pi * M) / (2 * Real.pi * M))
  have hNP : R + Real.pi * M < N * (2 * Real.pi * M) := (div_lt_iff₀ hP).mp hN
  let s : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hfinite (z : ℝ × ℝ) (hy : z.2 ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)) :
      periodizeST M φ z = ∑ m ∈ s, φ (z.1, z.2 + 2 * Real.pi * m * M) := by
    apply tsum_eq_sum
    intro m hm
    apply hz z.1
    have hlarge : (N : ℤ) < |m| := by
      apply lt_of_not_ge
      intro h
      exact hm (by simpa only [s, Finset.mem_Icc] using abs_le.mp h)
    have hcast : (N : ℝ) < |(m : ℝ)| := by exact_mod_cast hlarge
    have hyabs : |z.2| ≤ Real.pi * M := abs_le.mpr ⟨hy.1, hy.2.le⟩
    have htri : |2 * Real.pi * m * M| ≤
        |z.2 + 2 * Real.pi * m * M| + |z.2| := by
      have h := norm_sub_le (z.2 + 2 * Real.pi * m * M) z.2
      simpa only [Real.norm_eq_abs, add_sub_cancel_left] using h
    have hprod : |2 * Real.pi * m * M| = (2 * Real.pi * M) * |(m : ℝ)| := by
      rw [show 2 * Real.pi * m * M = (2 * Real.pi * M) * m by ring,
        abs_mul, abs_of_pos hP]
    rw [hprod] at htri
    nlinarith
  have heq : fundRestrict M (periodizeST M φ) =
      fundRestrict M (fun z ↦ ∑ m ∈ s, φ (z.1, z.2 + 2 * Real.pi * m * M)) := by
    funext z
    by_cases hz : z ∈ Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
    · simpa only [fundRestrict, Set.indicator_of_mem hz] using hfinite z hz.2
    · simp only [fundRestrict, Set.indicator_of_notMem hz]
  rw [heq]
  exact (hsum s).indicator (MeasurableSet.univ.prod measurableSet_Ico).nullMeasurableSet

/-- Lemma S3.8: `(∂ₜ + 1 - ∂ₓ²)z = √2 ζ_M`, `z(0) = 0`, in the sense of distributions. -/
theorem IsIsonormalPair.linearObject_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (fun ω ↦ ∫ q in Set.Ici (0 : ℝ) ×ˢ Set.univ, linearObject M W ω q * (opL 1 φ q : ℂ)) =ᵐ[P]
      fun ω ↦ (Real.sqrt 2 : ℂ) * perNoise M W (periodizeST M φ) 0 ω := by
  classical
  obtain ⟨T, a, n, hT, hs, ht⟩ := compact_test_box M hM (opL 1 φ)
    (hasCompactSupport_opL 1 φ hφc)
  let K := Set.Icc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * M))
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  let : CompactSpace K := isCompact_iff_compactSpace.mp hKc
  let m : Measure K := volume.comap Subtype.val
  let : IsFiniteMeasureOnCompacts m := IsFiniteMeasureOnCompacts.comap' volume
    continuous_subtype_val (MeasurableEmbedding.subtype_coe hKm)
  have : IsFiniteMeasure m := inferInstance
  have hKsub : K ⊆ Set.Ici 0 ×ˢ Set.univ := fun q hq ↦ ⟨hq.1.1, Set.mem_univ _⟩
  have hz (q : ℝ × ℝ) (hq : q ∈ (Set.Ici 0 ×ˢ Set.univ) \ K) : opL 1 φ q = 0 := by
    by_cases hx : q.2 ∈ Set.Icc a (a + n * (2 * Real.pi * M))
    · exact ht q.1 (lt_of_not_ge fun h ↦ hq.2 ⟨⟨hq.1.1, h⟩, hx⟩) q.2
    · exact hs q.1 q.2 hx
  have ha : Measurable (fun q : K ↦ opL 1 φ q) :=
    (contDiff_opL 1 φ hφ).continuous.measurable.comp measurable_subtype_coe
  obtain ⟨C, hC⟩ := bound_smooth_test (opL 1 φ) (contDiff_opL 1 φ hφ).continuous
    (hasCompactSupport_opL 1 φ hφc)
  have hab : ∃ C, ∀ q : K, |opL 1 φ q| ≤ C :=
    ⟨C, fun q ↦ (by simpa only [Real.norm_eq_abs] using hC q)⟩
  have havg := linearObject_wiener_average hW m (Subtype.val : K → ℝ × ℝ)
    continuous_subtype_val (fun q ↦ q.property.1.1) M hM (fun q ↦ opL 1 φ q) ha hab
  let B : ℝ × ℝ → ℝ := fun z ↦
    ∫ q : K, opL 1 φ q * heatKerM M q.1.1 q.1.2 z ∂m
  have hmean : B =ᵐ[stMeasure] fundRestrict M (periodizeST M φ) := by
    apply (ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)).mpr
    apply Filter.Eventually.of_forall
    intro z hz'
    change (∫ q : K, opL 1 φ q * heatKerM M q.1.1 q.1.2 z ∂m) = _
    rw [show m = volume.comap (Subtype.val : K → ℝ × ℝ) from rfl,
      integral_subtype_comap hKm (fun q : ℝ × ℝ ↦ opL 1 φ q * heatKerM M q.1 q.2 z)]
    have hfull : (∫ q in Set.Ici 0 ×ˢ Set.univ, opL 1 φ q * heatKerM M q.1 q.2 z) =
        ∫ q in K, opL 1 φ q * heatKerM M q.1 q.2 z := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ici.prod MeasurableSet.univ) hKsub
      intro q hq
      rw [hz q hq, zero_mul]
    rw [← hfull]
    exact (averaged_heatKerM M z.1 z.2 hM hz'.1 φ hφ hφc).2
  have hmemR := memLp_periodized_test M hM φ hφ.continuous hφc
  have hmemB : MemLp B 2 stMeasure := (memLp_congr_ae hmean).mpr hmemR
  have hn₀ := hW.congr_ae false B (fundRestrict M (periodizeST M φ)) hmemB hmemR hmean
  have hn₁ := hW.congr_ae true B (fundRestrict M (periodizeST M φ)) hmemB hmemR hmean
  filter_upwards [havg, hn₀, hn₁] with ω hω h₀ h₁
  have hleft : (∫ q in Set.Ici 0 ×ˢ Set.univ,
      linearObject M W ω q * (opL 1 φ q : ℂ)) =
        ∫ q : K, (opL 1 φ q : ℂ) * linearObject M W ω q ∂m := by
    rw [show m = volume.comap (Subtype.val : K → ℝ × ℝ) from rfl,
      integral_subtype_comap hKm (fun q : ℝ × ℝ ↦ (opL 1 φ q : ℂ) * linearObject M W ω q)]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      (measurableSet_Ici.prod MeasurableSet.univ) hKsub
        (fun q hq ↦ by rw [hz q hq, Complex.ofReal_zero, mul_zero])]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun q ↦ mul_comm _ _
  rw [hleft, hω]
  change (Real.sqrt 2 : ℂ) * cnoise W B 0 ω = _
  congr 1
  have hzero : fundRestrict M (0 : ℝ × ℝ → ℝ) = 0 := by
    funext z
    by_cases hz : z ∈ Set.univ ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
    · simp only [fundRestrict, Set.indicator_of_mem hz, Pi.zero_apply]
    · simp only [fundRestrict, Set.indicator_of_notMem hz, Pi.zero_apply]
  change cnoise W B 0 ω = cnoise W (fundRestrict M (periodizeST M φ)) (fundRestrict M 0) ω
  rw [hzero]
  apply Complex.ext
  · simp only [cnoise, h₀]
  · simp only [cnoise, h₁]

private def heatWeight (b t x : ℝ) : ℝ := Real.exp (-b * t) * gaussKer t x

private theorem heatWeight_nonneg (b t x : ℝ) : 0 ≤ heatWeight b t x := by
  unfold heatWeight gaussKer
  split_ifs <;> positivity

private theorem heatWeight_zero (b t x : ℝ) (ht : t ≤ 0) : heatWeight b t x = 0 := by
  simp only [heatWeight, gaussKer, ite_eq_right (not_lt.mpr ht), mul_zero]

private theorem heatWeight_mass (b t x : ℝ) :
    Integrable (fun y ↦ heatWeight b t (x - y)) ∧
      (∫ y, heatWeight b t (x - y)) = if 0 < t then Real.exp (-b * t) else 0 := by
  by_cases ht : 0 < t
  · have hmass := (gaussKer_spec t t ht ht).2.1
    have hi : Integrable (gaussKer t) := by
      by_contra hn
      rw [integral_undef hn] at hmass
      norm_num at hmass
    have heven : (fun y ↦ gaussKer t (x - y)) = fun y ↦ gaussKer t (y - x) := by
      funext y
      simp only [gaussKer, ite_eq_left ht]
      congr 1
      congr 1
      ring
    have hshift : Integrable (fun y ↦ gaussKer t (x - y)) := by
      rw [heven]
      exact hi.comp_sub_right x
    refine ⟨hshift.const_mul _, ?_⟩
    simp only [heatWeight, ite_eq_left ht, integral_const_mul, heven]
    rw [integral_sub_right_eq_self, hmass, mul_one]
  · have hz : (fun y ↦ heatWeight b t (x - y)) = 0 := by
      funext y
      exact heatWeight_zero b t (x - y) (le_of_not_gt ht)
    rw [hz]
    refine ⟨integrable_zero ℝ ℝ volume, ?_⟩
    change (∫ _ : ℝ, (0 : ℝ)) = _
    simp only [integral_zero, ite_eq_right ht]

private theorem measurable_heatWeight (b : ℝ) :
    Measurable (fun q : ℝ × ℝ ↦ heatWeight b q.1 q.2) := by
  unfold heatWeight gaussKer
  apply Measurable.mul (by fun_prop)
  exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
    (by fun_prop) measurable_const

private theorem integrable_heatWeight_source (b T t x : ℝ) (ht : t ≤ T)
    (σ : Measure ℝ) [IsFiniteMeasure σ] (hσ : ∀ᵐ s ∂σ, 0 ≤ s) :
    Integrable (fun z : ℝ × ℝ ↦ heatWeight b (t - z.1) (x - z.2)) (σ.prod volume) ∧
      (∫ z : ℝ × ℝ, ‖heatWeight b (t - z.1) (x - z.2)‖ ∂(σ.prod volume)) ≤
        Real.exp (|b| * max T 0) * σ.real Set.univ := by
  let F : ℝ × ℝ → ℝ := fun z ↦ heatWeight b (t - z.1) (x - z.2)
  let g : ℝ → ℝ := fun s ↦ if 0 < t - s then Real.exp (-b * (t - s)) else 0
  have hm : Measurable F := (measurable_heatWeight b).comp
    (by fun_prop : Measurable (fun z : ℝ × ℝ ↦ (t - z.1, x - z.2)))
  have hgm : Measurable g := Measurable.ite
    (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
      (by fun_prop) measurable_const
  have hgBound : ∀ᵐ s ∂σ, ‖g s‖ ≤ Real.exp (|b| * max T 0) := by
    filter_upwards [hσ] with s hs
    dsimp [g]
    split_ifs with hts
    · rw [abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc
        -b * (t - s) ≤ |b| * (t - s) :=
          mul_le_mul_of_nonneg_right (neg_le_abs b) hts.le
        _ ≤ |b| * max T 0 := mul_le_mul_of_nonneg_left
          (by linarith [le_max_left T 0]) (abs_nonneg b)
    · simpa only [abs_zero] using (Real.exp_pos (|b| * max T 0)).le
  have hgi : Integrable g σ := (integrable_const (Real.exp (|b| * max T 0))).mono'
    hgm.aestronglyMeasurable hgBound
  have hnorm (s : ℝ) : (∫ y, ‖F (s, y)‖) = g s := by
    have heq (y : ℝ) : ‖F (s, y)‖ = heatWeight b (t - s) (x - y) :=
      Real.norm_of_nonneg (heatWeight_nonneg _ _ _)
    simp_rw [heq]
    exact (heatWeight_mass b (t - s) x).2
  have hi : Integrable F (σ.prod volume) := (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨Filter.Eventually.of_forall fun s ↦ (heatWeight_mass b (t - s) x).1,
      by simpa only [hnorm] using hgi⟩
  refine ⟨hi, ?_⟩
  rw [integral_prod _ hi.norm]
  simp_rw [hnorm]
  calc
    (∫ s, g s ∂σ) ≤ ∫ _ : ℝ, Real.exp (|b| * max T 0) ∂σ :=
      integral_mono_ae hgi (integrable_const _) (hgBound.mono fun s hs ↦
        (le_abs_self (g s)).trans hs)
    _ = _ := by rw [integral_const, smul_eq_mul, mul_comm]

private theorem integrable_heatWeight_product (b T : ℝ) (μ : Measure (ℝ × ℝ))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ q ∂μ, q.1 ≤ T) (σ : Measure ℝ)
    [IsFiniteMeasure σ] (hσ : ∀ᵐ s ∂σ, 0 ≤ s) :
    Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      heatWeight b (p.1.1 - p.2.1) (p.1.2 - p.2.2)) (μ.prod (σ.prod volume)) := by
  have hm : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      heatWeight b (p.1.1 - p.2.1) (p.1.2 - p.2.2)) :=
    (measurable_heatWeight b).comp
      (by fun_prop : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (p.1.1 - p.2.1, p.1.2 - p.2.2)))
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [hμ] with q hq
    exact (integrable_heatWeight_source b T q.1 q.2 hq σ hσ).1
  · have hmI := (hm.stronglyMeasurable.norm.integral_prod_right'
      (ν := σ.prod volume)).aestronglyMeasurable (μ := μ)
    apply (integrable_const (Real.exp (|b| * max T 0) * σ.real Set.univ)).mono' hmI
    filter_upwards [hμ] with q hq
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (integrable_heatWeight_source b T q.1 q.2 hq σ hσ).2

private theorem adjoint_heatWeight_integral (b r y : ℝ) (hr : 0 ≤ r)
    (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ)
    (hi : IntegrableOn (fun q : ℝ × ℝ ↦
      heatWeight b (q.1 - r) (q.2 - y) * opL b φ q) (Set.Ici 0 ×ˢ Set.univ)) :
    (∫ q in Set.Ici 0 ×ˢ Set.univ,
      heatWeight b (q.1 - r) (q.2 - y) * opL b φ q) = φ (r, y) := by
  let S : Set (ℝ × ℝ) := Set.Ioi r ×ˢ Set.univ
  let g : ℝ × ℝ → ℝ := fun q ↦ heatWeight b (q.1 - r) (q.2 - y) * opL b φ q
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := MeasurableEquiv.addLeft (r, 0)
  have hp : MeasurePreserving e volume volume := by
    have H := (measurePreserving_add_left (volume : Measure ℝ) r).prod
      (measurePreserving_add_left (volume : Measure ℝ) 0)
    rw [← Measure.volume_eq_prod] at H
    convert H using 1
    funext q
    rfl
  have hpre : e ⁻¹' S = Set.Ioi 0 ×ˢ Set.univ := by
    ext q
    change (r + q.1 ∈ Set.Ioi r ∧ 0 + q.2 ∈ Set.univ) ↔
      q.1 ∈ Set.Ioi 0 ∧ q.2 ∈ Set.univ
    simp only [Set.mem_Ioi, Set.mem_univ, and_true, lt_add_iff_pos_right]
  have hcomp : g ∘ e = fun q : ℝ × ℝ ↦ heatWeight b q.1 (q.2 - y) *
      opL b φ (r + q.1, q.2) := by
    funext q
    change heatWeight b (r + q.1 - r) (0 + q.2 - y) *
      opL b φ (r + q.1, 0 + q.2) = _
    simp only [add_sub_cancel_left, zero_add]
  have hsub : S ⊆ Set.Ici 0 ×ˢ Set.univ := fun q hq ↦ ⟨hr.trans hq.1.le, Set.mem_univ _⟩
  have hiS : IntegrableOn g S := hi.mono_set hsub
  have hi' := (hp.integrableOn_comp_preimage e.measurableEmbedding).mpr hiS
  rw [hpre, hcomp] at hi'
  have hc := hp.setIntegral_preimage_emb e.measurableEmbedding g S
  change (∫ q in e ⁻¹' S, (g ∘ e) q) = ∫ q in S, g q at hc
  rw [hpre, hcomp] at hc
  calc
    (∫ q in Set.Ici 0 ×ˢ Set.univ, g q) = ∫ q in S, g q := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        (measurableSet_Ici.prod MeasurableSet.univ) hsub
      intro q hq
      have hqr : q.1 ≤ r := le_of_not_gt fun h ↦ hq.2 ⟨h, Set.mem_univ _⟩
      simp only [g, heatWeight_zero b (q.1 - r) (q.2 - y) (sub_nonpos.mpr hqr), zero_mul]
    _ = ∫ q in Set.Ioi 0 ×ˢ Set.univ,
        heatWeight b q.1 (q.2 - y) * opL b φ (r + q.1, q.2) := hc.symm
    _ = φ (r, y) := by
      rw [Measure.volume_eq_prod ℝ ℝ] at hi' ⊢
      rw [setIntegral_prod _ hi']
      simpa only [heatWeight, setIntegral_univ, mul_assoc] using kernel_identity b r y hr φ hφ hφc

private theorem bounded_source_pairing (b : ℝ) (σ : Measure ℝ) [IsFiniteMeasure σ]
    (hσ : ∀ᵐ s ∂σ, 0 ≤ s) (F : ℝ × ℝ → ℂ) (hF : Measurable F)
    (hFb : ∃ C, ∀ z, ‖F z‖ ≤ C) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ q in Set.Ici 0 ×ˢ Set.univ,
      (∫ z : ℝ × ℝ, heatWeight b (q.1 - z.1) (q.2 - z.2) • F z ∂(σ.prod volume)) *
        (opL b φ q : ℂ)) = ∫ z : ℝ × ℝ, F z * (φ z : ℂ) ∂(σ.prod volume) := by
  obtain ⟨T, a, n, hT, hs, ht⟩ := compact_test_box 1 zero_lt_one (opL b φ)
    (hasCompactSupport_opL b φ hφc)
  let A : Set (ℝ × ℝ) := Set.Ici 0 ×ˢ Set.univ
  let K := Set.Icc 0 T ×ˢ Set.Icc a (a + n * (2 * Real.pi * 1))
  let μ : Measure (ℝ × ℝ) := volume.restrict A
  let ν : Measure (ℝ × ℝ) := σ.prod volume
  have hAm : MeasurableSet A := measurableSet_Ici.prod MeasurableSet.univ
  have hKm : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKc : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKfinite : IsFiniteMeasure (volume.restrict K) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact hKc.measure_lt_top
  let R : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p ↦
    heatWeight b (p.1.1 - p.2.1) (p.1.2 - p.2.2) * opL b φ p.1
  have hRmeas : Measurable R := ((measurable_heatWeight b).comp
    (by fun_prop : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
      (p.1.1 - p.2.1, p.1.2 - p.2.2)))).mul
        ((contDiff_opL b φ hφ).continuous.measurable.comp measurable_fst)
  obtain ⟨D, hD⟩ := bound_smooth_test (opL b φ) (contDiff_opL b φ hφ).continuous
    (hasCompactSupport_opL b φ hφc)
  have hk := integrable_heatWeight_product b T (volume.restrict K)
    ((ae_restrict_mem hKm).mono fun q hq ↦ hq.1.2) σ hσ
  have hiRK : IntegrableOn R (K ×ˢ Set.univ) (volume.prod ν) := by
    rw [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ]
    exact hk.mul_bdd
      ((contDiff_opL b φ hφ).continuous.measurable.comp measurable_fst).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ hD p.1)
  have hz (q : ℝ × ℝ) (hq : q ∈ A \ K) : opL b φ q = 0 := by
    by_cases hx : q.2 ∈ Set.Icc a (a + n * (2 * Real.pi * 1))
    · exact ht q.1 (lt_of_not_ge fun h ↦ hq.2 ⟨⟨hq.1.1, h⟩, hx⟩) q.2
    · exact hs q.1 q.2 hx
  have hiRA : IntegrableOn R (A ×ˢ Set.univ) (volume.prod ν) := by
    apply IntegrableOn.of_forall_sdiff_eq_zero hiRK (hAm.prod MeasurableSet.univ)
    intro p hp
    have hq : p.1 ∈ A \ K := ⟨hp.1.1, fun h ↦ hp.2 ⟨h, Set.mem_univ _⟩⟩
    simp only [R, hz p.1 hq, mul_zero]
  have hiR : Integrable R (μ.prod ν) := by
    simpa only [IntegrableOn, ← Measure.prod_restrict, Measure.restrict_univ] using hiRA
  obtain ⟨C, hC⟩ := hFb
  have hi : Integrable (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦ R p • F p.2) (μ.prod ν) :=
    hiR.smul_bdd C (hF.comp measurable_snd).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ hC p.2)
  have hspos : ∀ᵐ z ∂ν, 0 ≤ z.1 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le measurable_const measurable_fst)).mpr
    exact hσ.mono fun s hs ↦ Filter.Eventually.of_forall fun _ ↦ hs
  calc
    (∫ q in A,
        (∫ z, heatWeight b (q.1 - z.1) (q.2 - z.2) • F z ∂ν) * (opL b φ q : ℂ)) =
        ∫ q, ∫ z, R (q, z) • F z ∂ν ∂μ := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro q
      dsimp only
      rw [← integral_mul_const]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      simp only [R, Complex.real_smul, Complex.ofReal_mul]
      ring
    _ = ∫ z, ∫ q, R (q, z) • F z ∂μ ∂ν := integral_integral_swap hi
    _ = ∫ z, F z * (φ z : ℂ) ∂ν := by
      apply integral_congr_ae
      filter_upwards [hiR.prod_left_ae, hspos] with z hzint hzpos
      rw [integral_smul_const]
      have hAdj := adjoint_heatWeight_integral b z.1 z.2 hzpos φ hφ hφc hzint
      change (∫ q in A, heatWeight b (q.1 - z.1) (q.2 - z.2) * opL b φ q) • F z = _
      rw [hAdj, Complex.real_smul, mul_comm]

private theorem integral_dirac_prod_eval (r : ℝ) (f : ℝ × ℝ → ℂ) :
    (∫ z, f z ∂((Measure.dirac r).prod volume)) = ∫ y, f (r, y) := by
  rw [Measure.dirac_prod]
  exact (measurableEmbedding_prodMk_left r).integral_map _

private theorem ae_pos_time : ∀ᵐ q : ℝ × ℝ ∂volume.restrict (Set.Ici 0 ×ˢ Set.univ),
    0 < q.1 := by
  rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_lt measurable_const measurable_fst)).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne 0)] with t ht hne
  exact Filter.Eventually.of_forall fun _ ↦ lt_of_le_of_ne ht hne.symm

private theorem heatSG_pairing (b : ℝ) (f : ℝ → ℂ) (hf : IsBUC f) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (∫ q in Set.Ici 0 ×ˢ Set.univ, heatSG b q.1 f q.2 * (opL b φ q : ℂ)) =
      ∫ x, f x * (φ (0, x) : ℂ) := by
  have hσ : ∀ᵐ s ∂Measure.dirac (0 : ℝ), 0 ≤ s := by
    exact (ae_dirac_iff (measurableSet_le measurable_const measurable_id)).mpr le_rfl
  have H := bounded_source_pairing b (Measure.dirac 0) hσ (fun z ↦ f z.2)
    (hf.2.continuous.measurable.comp measurable_snd)
    (by obtain ⟨C, hC⟩ := hf.1; exact ⟨C, fun z ↦ hC z.2⟩) φ hφ hφc
  simp_rw [integral_dirac_prod_eval] at H
  calc
    (∫ q in Set.Ici 0 ×ˢ Set.univ, heatSG b q.1 f q.2 * (opL b φ q : ℂ)) =
        ∫ q in Set.Ici 0 ×ˢ Set.univ,
          (∫ y, heatWeight b (q.1 - 0) (q.2 - y) • f y) * (opL b φ q : ℂ) := by
      apply integral_congr_ae
      filter_upwards [ae_pos_time] with q hq
      simp only [heatSG, ite_eq_left hq, heatWeight, sub_zero]
    _ = _ := H

private theorem opL_zero_after (b T : ℝ) (φ : ℝ × ℝ → ℝ)
    (hφT : ∀ q : ℝ × ℝ, T ≤ q.1 → φ q = 0) (q : ℝ × ℝ) (hq : T < q.1) :
    opL b φ q = 0 := by
  have hs : tsupport φ ⊆ Set.Iic T ×ˢ Set.univ := by
    apply closure_minimal ?_ (isClosed_Iic.prod isClosed_univ)
    intro z hz
    exact ⟨(lt_of_not_ge fun h ↦ (Function.mem_support.mp hz) (hφT z h)).le,
      Set.mem_univ _⟩
  have hnot : q ∉ tsupport φ := fun h ↦ (not_le_of_gt hq) (hs h).1
  have ht : partialT φ q = 0 := image_eq_zero_of_notMem_tsupport
    (fun h ↦ hnot (tsupport_partialT_subset φ h))
  have hxx : partialXX φ q = 0 := image_eq_zero_of_notMem_tsupport
    (fun h ↦ hnot (tsupport_partialXX_subset φ h))
  change -partialT φ q - partialXX φ q + b * φ q = 0
  rw [ht, hxx, hφT q hq.le]
  ring

private theorem restrict_pairing_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (f : ℝ × ℝ → E) (hz : ∀ q : ℝ × ℝ, T < q.1 → f q = 0) :
    (∫ q in Set.Ici 0 ×ˢ Set.univ, f q) = ∫ q in Set.Icc 0 T ×ˢ Set.univ, f q := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (measurableSet_Ici.prod MeasurableSet.univ)
    (show Set.Icc 0 T ×ˢ Set.univ ⊆ Set.Ici 0 ×ˢ Set.univ from
      fun q hq ↦ ⟨hq.1.1, Set.mem_univ _⟩)
  intro q hq
  exact hz q (lt_of_not_ge fun h ↦ hq.2 ⟨⟨hq.1.1, h⟩, Set.mem_univ _⟩)

private theorem heatWeight_integral_duhamel (b T t x : ℝ) (ht : t ∈ Set.Icc 0 T)
    (F : ℝ × ℝ → ℂ) (hF : Measurable F) (hFb : ∃ C, ∀ z, ‖F z‖ ≤ C)
    (G : ℝ → ℝ → ℂ) (hFG : ∀ s ∈ Set.Icc 0 T, ∀ y, F (s, y) = G s y) :
    (∫ z : ℝ × ℝ, heatWeight b (t - z.1) (x - z.2) • F z
      ∂((volume.restrict (Set.Icc 0 T)).prod volume)) = duhamelD b G t x := by
  let σ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hσ : ∀ᵐ s ∂σ, 0 ≤ s := (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hs.1
  have hk := (integrable_heatWeight_source b t t x le_rfl σ hσ).1
  obtain ⟨C, hC⟩ := hFb
  have hi := hk.smul_bdd C hF.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  change Integrable (fun z : ℝ × ℝ ↦ heatWeight b (t - z.1) (x - z.2) • F z)
    (σ.prod volume) at hi
  change (∫ z : ℝ × ℝ, heatWeight b (t - z.1) (x - z.2) • F z ∂(σ.prod volume)) = _
  rw [integral_prod _ hi]
  have hreplace : (∫ s in Set.Icc 0 T, ∫ y, heatWeight b (t - s) (x - y) • F (s, y)) =
      ∫ s in Set.Icc 0 T, ∫ y, heatWeight b (t - s) (x - y) • G s y := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    simp only [hFG s hs]
  rw [hreplace]
  let J : ℝ → ℂ := fun s ↦ ∫ y, heatWeight b (t - s) (x - y) • G s y
  have hJzero (s : ℝ) (hs : t ≤ s) : J s = 0 := by
    change (∫ y, heatWeight b (t - s) (x - y) • G s y) = 0
    simp only [heatWeight_zero b (t - s) (x - _) (sub_nonpos.mpr hs),
      zero_smul, integral_zero]
  calc
    (∫ s in Set.Icc 0 T, J s) = ∫ s in Set.Icc 0 t, J s := by
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
        (show Set.Icc 0 t ⊆ Set.Icc 0 T from Set.Icc_subset_Icc_right ht.2)
      intro s hs
      apply hJzero s
      exact (lt_of_not_ge fun h ↦ hs.2 ⟨hs.1.1, h⟩).le
    _ = ∫ s in Set.Ioc 0 t, J s := integral_Icc_eq_integral_Ioc
    _ = ∫ s in Set.Ioc 0 t, heatSG b (t - s) (G s) x := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne t)] with s hs hne
      have hst : 0 < t - s := sub_pos.mpr (lt_of_le_of_ne hs.2 hne)
      simp only [J, heatSG, ite_eq_left hst, heatWeight]
    _ = duhamelD b G t x := (intervalIntegral.integral_of_le ht.1).symm

private theorem duhamel_pairing (b T : ℝ) (hT : 0 < T) (G : ℝ → ℝ → ℂ)
    (hG : IsBUCOn T G) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ)
    (hφT : ∀ q : ℝ × ℝ, T ≤ q.1 → φ q = 0) :
    (∫ q in Set.Icc 0 T ×ˢ Set.univ, duhamelD b G q.1 q.2 * (opL b φ q : ℂ)) =
      ∫ q in Set.Icc 0 T ×ˢ Set.univ, G q.1 q.2 * (φ q : ℂ) := by
  let F : ℝ × ℝ → ℂ := fun z ↦ G (max 0 (min z.1 T)) z.2
  have hclamp (s : ℝ) : max 0 (min s T) ∈ Set.Icc 0 T :=
    ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
  have hFm : Measurable F :=
    (hG.2.continuousOn.comp_continuous
      (by fun_prop : Continuous (fun z : ℝ × ℝ ↦ (max 0 (min z.1 T), z.2)))
        (fun z ↦ ⟨hclamp z.1, Set.mem_univ _⟩)).measurable
  obtain ⟨C, hC⟩ := hG.1
  have hFb : ∃ C, ∀ z, ‖F z‖ ≤ C := ⟨C, fun z ↦ hC _ (hclamp z.1) z.2⟩
  have hFG (s : ℝ) (hs : s ∈ Set.Icc 0 T) (y : ℝ) : F (s, y) = G s y := by
    simp only [F, min_eq_left hs.2, max_eq_right hs.1]
  let σ : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hσ : ∀ᵐ s ∂σ, 0 ≤ s := (ae_restrict_mem measurableSet_Icc).mono fun s hs ↦ hs.1
  have H := bounded_source_pairing b σ hσ F hFm hFb φ hφ hφc
  rw [restrict_pairing_time T _ (fun q hq ↦ by
    rw [opL_zero_after b T φ hφT q hq, Complex.ofReal_zero, mul_zero])] at H
  calc
    (∫ q in Set.Icc 0 T ×ˢ Set.univ, duhamelD b G q.1 q.2 * (opL b φ q : ℂ)) =
        ∫ q in Set.Icc 0 T ×ˢ Set.univ,
          (∫ z, heatWeight b (q.1 - z.1) (q.2 - z.2) • F z ∂(σ.prod volume)) *
            (opL b φ q : ℂ) := by
      apply setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ)
      intro q hq
      dsimp only
      change duhamelD b G q.1 q.2 * (opL b φ q : ℂ) =
        (∫ z : ℝ × ℝ, heatWeight b (q.1 - z.1) (q.2 - z.2) • F z
          ∂((volume.restrict (Set.Icc 0 T)).prod volume)) * (opL b φ q : ℂ)
      rw [heatWeight_integral_duhamel b T q.1 q.2 hq.1 F hFm hFb G hFG]
    _ = ∫ z, F z * (φ z : ℂ) ∂(σ.prod volume) := H
    _ = ∫ q in Set.Icc 0 T ×ˢ Set.univ, G q.1 q.2 * (φ q : ℂ) := by
      rw [show σ.prod volume = volume.restrict (Set.Icc 0 T ×ˢ Set.univ) by
        rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]]
      apply setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ)
      exact fun q hq ↦ congrArg (fun v : ℂ ↦ v * (φ q : ℂ)) (hFG q.1 hq.1 q.2)

private theorem integrableOn_buc_mul_test (T : ℝ) (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G)
    (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hfc : HasCompactSupport f) :
    IntegrableOn (fun q : ℝ × ℝ ↦ G q.1 q.2 * (f q : ℂ)) (Set.Icc 0 T ×ˢ Set.univ) := by
  obtain ⟨R, hR, hz⟩ := exists_space_radius f hfc
  let K := Set.Icc 0 T ×ˢ Set.Icc (-R) R
  have hsub : K ⊆ Set.Icc 0 T ×ˢ Set.univ := fun q hq ↦ ⟨hq.1, Set.mem_univ _⟩
  have hc : ContinuousOn (fun q : ℝ × ℝ ↦ G q.1 q.2 * (f q : ℂ)) K :=
    (hG.2.continuousOn.mono hsub).mul (Complex.continuous_ofReal.comp hf).continuousOn
  have hi := hc.integrableOn_compact (μ := volume) (isCompact_Icc.prod isCompact_Icc)
  apply IntegrableOn.of_forall_sdiff_eq_zero hi (measurableSet_Icc.prod MeasurableSet.univ)
  intro q hq
  have hlarge : R ≤ |q.2| := by
    apply le_of_not_gt
    intro h
    exact hq.2 ⟨hq.1.1, ⟨(abs_lt.mp h).1.le, (abs_lt.mp h).2.le⟩⟩
  rw [hz q.1 q.2 hlarge, Complex.ofReal_zero, mul_zero]

/-- Lemma S4.7 (weak formulation of `v = S_b(·)φ₀ + 𝒟_bG`). -/
theorem weak_formulation (b T : ℝ) (hT : 0 < T) (φ₀ : ℝ → ℂ) (hφ₀ : IsBUC φ₀) (G : ℝ → ℝ → ℂ)
    (hG : IsBUCOn T G) (φ : ℝ × ℝ → ℝ) (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ)
    (hφc : HasCompactSupport φ) (hφT : ∀ q : ℝ × ℝ, T ≤ q.1 → φ q = 0) :
    ∫ q in Set.Icc 0 T ×ˢ Set.univ, (heatSG b q.1 φ₀ q.2 + duhamelD b G q.1 q.2) * (opL b φ q : ℂ) =
      (∫ x, φ₀ x * (φ (0, x) : ℂ)) + ∫ q in Set.Icc 0 T ×ˢ Set.univ, G q.1 q.2 * (φ q : ℂ) := by
  have hiS := integrableOn_buc_mul_test T (fun t x ↦ heatSG b t φ₀ x)
    (hφ₀.isBUCOn_heatSG b T) (opL b φ) (contDiff_opL b φ hφ).continuous
      (hasCompactSupport_opL b φ hφc)
  have hiD := integrableOn_buc_mul_test T (fun t x ↦ duhamelD b G t x)
    (isBUCOn_duhamelD hG b) (opL b φ) (contDiff_opL b φ hφ).continuous
      (hasCompactSupport_opL b φ hφc)
  have hS := heatSG_pairing b φ₀ hφ₀ φ hφ hφc
  rw [restrict_pairing_time T _ (fun q hq ↦ by
    rw [opL_zero_after b T φ hφT q hq, Complex.ofReal_zero, mul_zero])] at hS
  calc
    (∫ q in Set.Icc 0 T ×ˢ Set.univ,
        (heatSG b q.1 φ₀ q.2 + duhamelD b G q.1 q.2) * (opL b φ q : ℂ)) =
        (∫ q in Set.Icc 0 T ×ˢ Set.univ, heatSG b q.1 φ₀ q.2 * (opL b φ q : ℂ)) +
          ∫ q in Set.Icc 0 T ×ˢ Set.univ, duhamelD b G q.1 q.2 * (opL b φ q : ℂ) := by
      simp_rw [add_mul]
      exact integral_add hiS hiD
    _ = _ := by rw [hS, duhamel_pairing b T hT G hG φ hφ hφc hφT]

private theorem isBUCOn_periodic_field (P T : ℝ) (hP : 0 < P) (u : ℝ → ℝ → ℂ)
    (hu : Continuous (fun q : ℝ × ℝ ↦ u q.1 q.2))
    (hper : ∀ t, Function.Periodic (u t) P) : IsBUCOn T u := by
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := P))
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
    have hq0 : q.2 - d ∈ Set.Ico 0 P := by simpa only [zero_add] using hn.1
    have hdist : dist (q.1, q.2 - d) (r.1, r.2 - d) = dist q r := by
      simp only [Prod.dist_eq, dist_sub_right]
    have hxy : |q.2 - r.2| < 1 :=
      (le_max_right (dist q.1 r.1) (dist q.2 r.2)).trans_lt
        (hqr.trans_le (min_le_right _ _))
    have hr0 : r.2 - d ∈ Set.Icc (-1) (P + 1) := by
      rw [abs_lt] at hxy
      constructor <;> linarith [hq0.1, hq0.2]
    have he := hd (q.1, q.2 - d) ⟨hq.1, by constructor <;> linarith [hq0.1, hq0.2]⟩
      (r.1, r.2 - d) ⟨hr.1, hr0⟩ (hdist ▸ hqr.trans_le (min_le_left _ _))
    simpa only [d, (hper q.1).sub_zsmul_eq n, (hper r.1).sub_zsmul_eq n] using he

private theorem isBUCOn_slice_real_time {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsBUCOn T u)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : IsBUC (u t) := by
  refine ⟨⟨hu.1.choose, hu.1.choose_spec t ht⟩, ?_⟩
  apply uniformContinuousOn_univ.mp
  exact hu.2.comp (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
    (fun x _ ↦ ⟨ht, Set.mem_univ x⟩)

private theorem heatSG_neg_complex (b t : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    heatSG b t (fun y ↦ -f y) x = -heatSG b t f x := by
  unfold heatSG
  split_ifs <;> simp only [smul_neg, integral_neg]

private theorem duhamelD_neg_complex (b : ℝ) (G : ℝ → ℝ → ℂ) (t x : ℝ) :
    duhamelD b (fun s y ↦ -G s y) t x = -duhamelD b G t x := by
  unfold duhamelD
  simp_rw [heatSG_neg_complex]
  exact intervalIntegral.integral_neg

/-- Lemma S6.2(e): `ψ` solves (eq-psiL) with `β = 0` in the sense of distributions (for each test
function, almost surely). -/
theorem IsIsonormalPair.sheSol_weak {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ} (hW : IsIsonormalPair P W) (p M : ℝ) (hp : 1 < p)
    (hM : 0 < M) (Φ : Ω → C(ℝ, ℂ)) (hΦper : ∀ ω, Φ ω ∈ perSet M) (φ : ℝ × ℝ → ℝ)
    (hφ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ) (hφc : HasCompactSupport φ) :
    (fun ω ↦ ∫ q in Set.Ici (0 : ℝ) ×ˢ Set.univ, sheSol p M W Φ ω q * (opL 1 φ q : ℂ)) =ᵐ[P]
      fun ω ↦ (∫ x, Φ ω x * (φ (0, x) : ℂ)) -
        (∫ q in Set.Ici (0 : ℝ) ×ˢ Set.univ, nlsNonlin p (sheSol p M W Φ ω q) * (φ q : ℂ)) +
          (Real.sqrt 2 : ℂ) * perNoise M W (periodizeST M φ) 0 ω := by
  obtain ⟨T, hT, hzT⟩ := exists_time_radius φ hφc
  have hφT (q : ℝ × ℝ) (hq : T ≤ q.1) : φ q = 0 :=
    hzT q.1 (hq.trans (le_abs_self _)) q.2
  filter_upwards [hW.linearObject_weak M hM φ hφ hφc] with ω hlin
  let z := linearObject M W ω
  let ψ := sheSol p M W Φ ω
  have hz : z ∈ linSpace M := linearObject_mem_linSpace M W ω
  have hψeq : ψ = shePsi p (Φ ω) z := by
    change shePsiExt p M (Φ ω) z = _
    rw [shePsiExt, ite_eq_left ⟨hΦper ω, hz⟩]
  have hspec := shePsi_spec p M hp hM (Φ ω) (hΦper ω) z hz
  rw [← hψeq] at hspec
  have hP : 0 < 2 * Real.pi * M := by positivity
  have hψb : IsBUCOn T (fun t x ↦ ψ (t, x)) :=
    isBUCOn_periodic_field _ T hP _ ψ.continuous hspec.1.2
  have hzb : IsBUCOn T (fun t x ↦ z (t, x)) :=
    isBUCOn_periodic_field _ T hP _ z.continuous hz.2.1
  have hφ₀b : IsBUC ⇑(Φ ω) := by
    have hb := isBUCOn_periodic_field _ 0 hP (fun _ x ↦ Φ ω x)
      ((Φ ω).continuous.comp continuous_snd) (fun _ ↦ hΦper ω)
    exact isBUCOn_slice_real_time hb ⟨le_rfl, le_rfl⟩
  let N : ℝ → ℝ → ℂ := fun t x ↦ nlsNonlin p (ψ (t, x))
  have hNb : IsBUCOn T N := isBUCOn_nlsNonlin_comp p T hp _ hψb
  have hGN : IsBUCOn T (fun t x ↦ -N t x) := by
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC⟩ := hNb.1
      exact ⟨C, fun t ht x ↦ by simpa only [norm_neg] using hC t ht x⟩
    · apply Metric.uniformContinuousOn_iff.mpr
      intro ε hε
      obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp hNb.2 ε hε
      refine ⟨δ, hδ, fun q hq r hr hqr ↦ ?_⟩
      simpa only [dist_neg_neg] using hd q hq r hr hqr
  have hweak := weak_formulation 1 T hT (Φ ω) hφ₀b (fun t x ↦ -N t x)
    hGN φ hφ hφc hφT
  have hiψ := integrableOn_buc_mul_test T _ hψb (opL 1 φ)
    (contDiff_opL 1 φ hφ).continuous (hasCompactSupport_opL 1 φ hφc)
  have hiz := integrableOn_buc_mul_test T _ hzb (opL 1 φ)
    (contDiff_opL 1 φ hφ).continuous (hasCompactSupport_opL 1 φ hφc)
  have heq : (∫ q in Set.Icc 0 T ×ˢ Set.univ,
      (heatSG 1 q.1 (Φ ω) q.2 + duhamelD 1 (fun t x ↦ -N t x) q.1 q.2) *
        (opL 1 φ q : ℂ)) =
      (∫ q in Set.Icc 0 T ×ˢ Set.univ, ψ q * (opL 1 φ q : ℂ)) -
        ∫ q in Set.Icc 0 T ×ˢ Set.univ, z q * (opL 1 φ q : ℂ) := by
    rw [← integral_sub hiψ hiz]
    apply setIntegral_congr_fun (measurableSet_Icc.prod MeasurableSet.univ)
    intro q hq
    dsimp only
    rw [duhamelD_neg_complex]
    have hm := hspec.2.2 q.1 hq.1.1 q.2
    change ψ q = heatSG 1 q.1 (Φ ω) q.2 + z q - duhamelD 1 N q.1 q.2 at hm
    rw [hm]
    ring
  rw [heq] at hweak
  have hneg : (∫ q in Set.Icc 0 T ×ˢ Set.univ, (-N q.1 q.2) * (φ q : ℂ)) =
      -(∫ q in Set.Icc 0 T ×ˢ Set.univ, N q.1 q.2 * (φ q : ℂ)) := by
    simp_rw [neg_mul]
    exact integral_neg _
  rw [hneg, ← sub_eq_add_neg] at hweak
  have hres := sub_eq_iff_eq_add.mp hweak
  have hψtime := restrict_pairing_time T (fun q : ℝ × ℝ ↦ ψ q * (opL 1 φ q : ℂ))
    (fun q hq ↦ by rw [opL_zero_after 1 T φ hφT q hq, Complex.ofReal_zero, mul_zero])
  have hztime := restrict_pairing_time T (fun q : ℝ × ℝ ↦ z q * (opL 1 φ q : ℂ))
    (fun q hq ↦ by rw [opL_zero_after 1 T φ hφT q hq, Complex.ofReal_zero, mul_zero])
  have hNtime := restrict_pairing_time T (fun q : ℝ × ℝ ↦ N q.1 q.2 * (φ q : ℂ))
    (fun q hq ↦ by rw [hφT q hq.le, Complex.ofReal_zero, mul_zero])
  change (∫ q in Set.Ici 0 ×ˢ Set.univ, ψ q * (opL 1 φ q : ℂ)) = _
  rw [hψtime, hres, ← hztime, ← hNtime]
  exact congrArg (fun v : ℂ ↦
    (∫ x, Φ ω x * (φ (0, x) : ℂ)) -
      (∫ q in Set.Ici 0 ×ˢ Set.univ, N q.1 q.2 * (φ q : ℂ)) + v) hlin

end InfiniteVolume.Stochastic
