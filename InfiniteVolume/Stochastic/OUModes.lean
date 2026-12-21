module

public import InfiniteVolume.Stochastic.LinearObject
public import InfiniteVolume.Periodic.Fourier

import InfiniteVolume.Stochastic.WienerFubini
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Module
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences
import InfiniteVolume.Stochastic.NoiseWindow

/-!
# Fourier Brownian and Ornstein–Uhlenbeck modes

Proposition S3.9 of `docs/notes/stochastic-heat-langevin.md`: Brownian modes, their OU realization,
and the Fourier coefficients of the linear object.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- The nonnegative dyadic times `𝔻 ∩ [0, ∞)`. -/
def dyadicTime : Set ℝ := {t | 0 ≤ t ∧ t ∈ dyadicRat}

/-- One-parameter extension along dyadic times, clamped at `0`. Junk: an arbitrary fixed value
where there is no limit; masked by `brownGood … ∧ Continuous …` in `ext1`. -/
def dyadicExtend1 (c : dyadicTime → ℂ) (t : ℝ) : ℂ :=
  limUnder (Filter.comap (Subtype.val : dyadicTime → ℝ) (𝓝 (max t 0))) c

/-- The Borel set `U¹` of Prop. S3.9(a). -/
def brownGood (c : dyadicTime → ℂ) : Prop :=
  (∀ n k : ℕ, ∃ m : ℕ, ∀ d d' : dyadicTime, (d : ℝ) ≤ n → (d' : ℝ) ≤ n →
      |(d : ℝ) - d'| ≤ ((m : ℝ) + 1)⁻¹ → ‖c d - c d'‖ ≤ ((k : ℝ) + 1)⁻¹) ∧
    dyadicExtend1 c 0 = 0

/-- `Ext¹` (Prop. S3.9(a)). -/
def ext1 (c : dyadicTime → ℂ) : C(ℝ, ℂ) := by
  classical
  exact if h : brownGood c ∧ Continuous (dyadicExtend1 c) then ⟨dyadicExtend1 c, h.2⟩ else 0

/-- Real (`j = false`) and imaginary (`j = true`) parts of
`b_{n,t}(r, y) = 1_{0<r<t} 1_{[-πM,πM)}(y) conj(e_n(y))`, `n = k/M`. -/
def brownKer (M : ℝ) (k : ℤ) (t : ℝ) (j : Bool) : ℝ × ℝ → ℝ :=
  (Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)).indicator fun z ↦
    if j then (starRingEnd ℂ (Periodic.mode M k z.2)).im
    else (starRingEnd ℂ (Periodic.mode M k z.2)).re

/-- The Brownian mode `β_n = Ext¹((ζ(b_{n,d}))_d)` (Prop. S3.9(a)). -/
def brownMode {Ω : Type*} (M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (k : ℤ) (ω : Ω) : C(ℝ, ℂ) :=
  ext1 fun d ↦ cnoise W (brownKer M k d false) (brownKer M k d true) ω

/-- The Ornstein–Uhlenbeck mode
`z_n(t) = √2 (β_n(t) - λ_n ∫_0^t e^{-λ_n(t-u)} β_n(u) du)`, `λ_n = jp (k/M)²` (Prop. S3.9(b)). -/
def ouMode {Ω : Type*} (M : ℝ) (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (k : ℤ) (ω : Ω) (t : ℝ) : ℂ :=
  (Real.sqrt 2 : ℂ) * (brownMode M W k ω t - (jp (k / M) ^ 2 : ℝ) *
    ∫ u in (0 : ℝ)..t, (Real.exp (-(jp (k / M) ^ 2) * (t - u)) : ℂ) * brownMode M W k ω u)

/-- Real (`false`) or imaginary (`true`) part. -/
def reIm (j : Bool) (z : ℂ) : ℝ := if j then z.im else z.re

private theorem brownMode_zero {Ω : Type*} (M : ℝ)
    (W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ) (k : ℤ) (ω : Ω) : brownMode M W k ω 0 = 0 := by
  unfold brownMode ext1
  split_ifs with h
  · exact h.1.2
  · rfl

private theorem continuous_brownProfile (M : ℝ) (k : ℤ) (j : Bool) :
    Continuous (fun z : ℝ × ℝ => if j then (starRingEnd ℂ (Periodic.mode M k z.2)).im
      else (starRingEnd ℂ (Periodic.mode M k z.2)).re) := by
  cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

private theorem brownProfile_norm_le (M : ℝ) (k : ℤ) (j : Bool) (z : ℝ × ℝ) :
    ‖if j then (starRingEnd ℂ (Periodic.mode M k z.2)).im
      else (starRingEnd ℂ (Periodic.mode M k z.2)).re‖ ≤ ‖Periodic.modeB M k‖ := by
  have hb : ‖starRingEnd ℂ (Periodic.mode M k z.2)‖ ≤ ‖Periodic.modeB M k‖ := by
    rw [Complex.norm_conj]
    exact (Periodic.modeB M k).norm_coe_le_norm _
  cases j
  · exact (Complex.abs_re_le_norm _).trans hb
  · exact (Complex.abs_im_le_norm _).trans hb

private theorem memLp_brownKer (M : ℝ) (k : ℤ) (t : ℝ) (j : Bool) :
    MemLp (brownKer M k t j) 2 stMeasure := by
  let S := Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  have hs : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ico
  have hfin : stMeasure S < ∞ := by
    have hsub : S ⊆ Set.Icc 0 t ×ˢ Set.Icc (-(Real.pi * M)) (Real.pi * M) :=
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ico_subset_Icc_self
    have hv : volume S < ∞ :=
      (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
    exact (Measure.restrict_apply_le _ _).trans_lt hv
  let _ : IsFiniteMeasure (stMeasure.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hfin⟩
  apply (memLp_indicator_iff_restrict hs.nullMeasurableSet).2
  apply MemLp.of_bound (continuous_brownProfile M k j).aestronglyMeasurable ‖Periodic.modeB M k‖
  exact Filter.Eventually.of_forall (brownProfile_norm_le M k j)

private theorem dyadicTime_countable : dyadicTime.Countable := by
  apply (Set.countable_range (fun p : ℕ × ℤ => (p.2 : ℝ) / 2 ^ p.1)).mono
  intro t ht
  obtain ⟨m, i, hi⟩ := ht.2
  exact ⟨(m, i), hi.symm⟩

private def dyadicHalf (d : dyadicTime) : Set.Ici (0 : ℝ) := ⟨d.1, d.2.1⟩

private theorem isometry_dyadicHalf : Isometry dyadicHalf := fun _ _ => rfl

private theorem denseRange_dyadicHalf : DenseRange dyadicHalf := by
  intro t
  let d : ℕ → dyadicTime := fun n => ⟨(⌊(t : ℝ) * 2 ^ n⌋₊ : ℝ) / 2 ^ n,
    ⟨by positivity, n, (⌊(t : ℝ) * 2 ^ n⌋₊ : ℤ), by simp only [Int.cast_natCast]⟩⟩
  have hd : Tendsto (fun n => dyadicHalf (d n)) atTop (𝓝 t) := by
    apply tendsto_subtype_rng.mpr
    exact (tendsto_nat_floor_mul_div_atTop t.2).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  exact mem_closure_of_tendsto hd (Filter.Eventually.of_forall fun n => ⟨d n, rfl⟩)

private theorem uniformContinuousOn_brownGood {c : dyadicTime → ℂ}
    (h : ∀ n k : ℕ, ∃ m : ℕ, ∀ d d' : dyadicTime, (d : ℝ) ≤ n → (d' : ℝ) ≤ n →
      |(d : ℝ) - d'| ≤ ((m : ℝ) + 1)⁻¹ → ‖c d - c d'‖ ≤ ((k : ℝ) + 1)⁻¹) (n : ℕ) :
    UniformContinuousOn c {d | (d : ℝ) ≤ n} := by
  rw [Metric.uniformContinuousOn_iff]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨m, hm⟩ := h n k
  refine ⟨((m : ℝ) + 1)⁻¹, by positivity, ?_⟩
  intro d hd d' hd' hdist
  rw [dist_eq_norm]
  exact (hm d d' hd hd' (by simpa only [Subtype.dist_eq, Real.dist_eq] using hdist.le)).trans_lt
    (by simpa only [one_div] using hk)

private theorem continuous_dyadicExtend1_of_uc {c : dyadicTime → ℂ}
    (h : ∀ n : ℕ, UniformContinuousOn c {d | (d : ℝ) ≤ n}) : Continuous (dyadicExtend1 c) := by
  let di := isometry_dyadicHalf.isUniformInducing.isDenseInducing denseRange_dyadicHalf
  have hC (x : Set.Ici (0 : ℝ)) : Cauchy (Filter.map c (Filter.comap dyadicHalf (𝓝 x))) := by
    have hc : Cauchy (Filter.comap dyadicHalf (𝓝 x)) :=
      cauchy_nhds.comap' (le_of_eq isometry_dyadicHalf.isUniformInducing.comap_uniformity)
        (di.comap_nhds_neBot x)
    obtain ⟨n, hn⟩ := exists_nat_gt (x : ℝ)
    apply hc.map_of_le (h n)
    apply Filter.le_principal_iff.mpr
    apply Filter.mem_comap.mpr
    refine ⟨{y : Set.Ici (0 : ℝ) | (y : ℝ) < n}, ?_, ?_⟩
    · exact continuous_subtype_val.continuousAt.preimage_mem_nhds (Iio_mem_nhds hn)
    · intro d hd
      exact (show (d : ℝ) < n from hd).le
  have hc := di.continuous_extend_of_cauchy hC
  have heq : dyadicExtend1 c = fun t => di.extend c ⟨max t 0, le_max_right t 0⟩ := by
    funext t
    dsimp only [dyadicExtend1, IsDenseInducing.extend]
    rw [nhds_subtype, Filter.comap_comap]
    rfl
  rw [heq]
  exact hc.comp ((continuous_id.max continuous_const).subtype_mk _)

private theorem dyadicExtend1_eq_at {c : dyadicTime → ℂ}
    (h : ∀ n : ℕ, UniformContinuousOn c {d | (d : ℝ) ≤ n}) (d : dyadicTime) :
    dyadicExtend1 c d = c d := by
  have hc : Continuous c := by
    apply continuous_iff_continuousAt.mpr
    intro d
    obtain ⟨n, hn⟩ := exists_nat_gt (d : ℝ)
    apply (h n).continuousOn.continuousAt
    exact Filter.mem_of_superset
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (Iio_mem_nhds hn))
      (fun _ hx => hx.le)
  let di := isometry_dyadicHalf.isUniformInducing.isDenseInducing denseRange_dyadicHalf
  have heq : dyadicExtend1 c d = di.extend c (dyadicHalf d) := by
    dsimp only [dyadicExtend1, IsDenseInducing.extend]
    rw [max_eq_left d.2.1, nhds_subtype, Filter.comap_comap]
    rfl
  rw [heq]
  exact di.extend_eq hc d

private theorem measurable_dyadicExtend1_eval (t : ℝ) :
    Measurable (fun c : dyadicTime → ℂ => dyadicExtend1 c t) := by
  let _ : Countable dyadicTime := dyadicTime_countable.to_subtype
  exact (StronglyMeasurable.limUnder
    (l := Filter.comap (Subtype.val : dyadicTime → ℝ) (𝓝 (max t 0)))
    (fun d => (measurable_pi_apply d).stronglyMeasurable)).measurable

private theorem measurableSet_brownGood : MeasurableSet {c : dyadicTime → ℂ | brownGood c} := by
  let _ : Countable dyadicTime := dyadicTime_countable.to_subtype
  have huc : MeasurableSet {c : dyadicTime → ℂ | ∀ n k : ℕ, ∃ m : ℕ,
      ∀ d d' : dyadicTime, (d : ℝ) ≤ n → (d' : ℝ) ≤ n →
        |(d : ℝ) - d'| ≤ ((m : ℝ) + 1)⁻¹ → ‖c d - c d'‖ ≤ ((k : ℝ) + 1)⁻¹} := by
    suffices hs : MeasurableSet (⋂ n : ℕ, ⋂ k : ℕ, ⋃ m : ℕ, ⋂ d : dyadicTime, ⋂ d' : dyadicTime,
        {c : dyadicTime → ℂ | (d : ℝ) ≤ n → (d' : ℝ) ≤ n →
          |(d : ℝ) - d'| ≤ ((m : ℝ) + 1)⁻¹ → ‖c d - c d'‖ ≤ ((k : ℝ) + 1)⁻¹}) by
      simpa only [Set.ofPred_forall, Set.ofPred_exists] using hs
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun d => MeasurableSet.iInter fun d' =>
        (MeasurableSet.const _).imp ((MeasurableSet.const _).imp ((MeasurableSet.const _).imp
          (measurableSet_le (((measurable_pi_apply d).sub (measurable_pi_apply d')).norm)
            measurable_const)))
  exact huc.inter (measurableSet_eq_fun (measurable_dyadicExtend1_eval 0) measurable_const)

private theorem measurable_ext1_eval (t : ℝ) :
    Measurable (fun c : dyadicTime → ℂ => ext1 c t) := by
  classical
  have heq (c : dyadicTime → ℂ) : ext1 c t = if brownGood c then dyadicExtend1 c t else 0 := by
    by_cases hc : brownGood c
    · have hcont := continuous_dyadicExtend1_of_uc (uniformContinuousOn_brownGood hc.1)
      rw [ite_eq_left hc, ext1, dite_eq_left ⟨hc, hcont⟩]
      rfl
    · rw [ite_eq_right hc, ext1, dite_eq_right (fun h => hc h.1)]
      rfl
  simp_rw [heq]
  exact Measurable.ite measurableSet_brownGood (measurable_dyadicExtend1_eval t) measurable_const

private theorem support_brownKer (M : ℝ) (k : ℤ) (t : ℝ) (j : Bool) :
    Function.support (brownKer M k t j) ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := by
  intro z hz
  by_cases hs : z ∈ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  · exact ⟨hs.1.1, Set.mem_univ _⟩
  · exact False.elim (hz (Set.indicator_of_notMem hs _))

private theorem integral_mode_inner (M : ℝ) (hM : 0 < M) (k k' : ℤ) :
    (∫ y in Set.Ico (-(Real.pi * M)) (Real.pi * M),
      starRingEnd ℂ (Periodic.mode M k y) * Periodic.mode M k' y) =
        if k = k' then 1 else 0 := by
  let f : ℝ → ℂ := fun y => Periodic.mode M k' y * starRingEnd ℂ (Periodic.mode M k y)
  have hp : Function.Periodic f (2 * Real.pi * M) := by
    intro y
    dsimp only [f]
    rw [(Periodic.periodic_mode M hM k') y, (Periodic.periodic_mode M hM k) y]
  have he : -(Real.pi * M) + 2 * Real.pi * M = Real.pi * M := by ring
  calc
    _ = ∫ y in -(Real.pi * M)..Real.pi * M, f y := by
      rw [integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos])]
      apply intervalIntegral.integral_congr
      intro y _
      exact mul_comm _ _
    _ = ∫ y in (0 : ℝ)..2 * Real.pi * M, f y := by
      simpa only [he, zero_add] using hp.intervalIntegral_add_eq (-(Real.pi * M)) 0
    _ = _ := Periodic.coeff_mode M hM k k'

private def brownComplex (M : ℝ) (k : ℤ) (t : ℝ) : ℝ × ℝ → ℂ :=
  (Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)).indicator
    (fun z => starRingEnd ℂ (Periodic.mode M k z.2))

private theorem brownKer_eq_reIm (M : ℝ) (k : ℤ) (t : ℝ) (j : Bool) (z : ℝ × ℝ) :
    brownKer M k t j z = reIm j (brownComplex M k t z) := by
  by_cases hz : z ∈ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  · simp only [brownKer, brownComplex, Set.indicator_of_mem hz, reIm]
  · cases j <;> simp only [brownKer, brownComplex, Set.indicator_of_notMem hz, reIm,
      Bool.false_eq_true, ite_false, ite_true, Complex.zero_re, Complex.zero_im]

private theorem integral_brownComplex_mul (M : ℝ) (hM : 0 < M) (k k' : ℤ) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ z, brownComplex M k s z * starRingEnd ℂ (brownComplex M k' t z) ∂stMeasure) =
      ((min s t : ℝ) : ℂ) * (if k = k' then 1 else 0) := by
  let S := Set.Ioo 0 (min s t) ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ico
  have heq : (fun z => brownComplex M k s z * starRingEnd ℂ (brownComplex M k' t z)) =
      S.indicator (fun z => starRingEnd ℂ (Periodic.mode M k z.2) * Periodic.mode M k' z.2) := by
    funext z
    by_cases hzs : z.1 ∈ Set.Ioo 0 s <;> by_cases hzt : z.1 ∈ Set.Ioo 0 t <;>
      by_cases hzb : z.2 ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M) <;>
      simp_all only [brownComplex, S, Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, lt_min_iff,
        and_true, true_and, and_false, ite_true, ite_false,
        map_zero, mul_zero, zero_mul, Complex.conj_conj]
    split_ifs with h
    · exact (hzs ⟨h.1, h.2.1⟩).elim
    · rfl
  rw [heq, integral_indicator hS]
  have hsub : S ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ := fun z hz => ⟨hz.1.1, Set.mem_univ _⟩
  rw [stMeasure, Measure.restrict_restrict_of_subset hsub]
  have hp : (fun z : ℝ × ℝ => starRingEnd ℂ (Periodic.mode M k z.2) * Periodic.mode M k' z.2) =
      fun z => (1 : ℂ) * (starRingEnd ℂ (Periodic.mode M k z.2) * Periodic.mode M k' z.2) := by
    funext z
    rw [one_mul]
  rw [hp]
  change (∫ z in Set.Ioo (0 : ℝ) (min s t) ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M),
    (1 : ℂ) * (starRingEnd ℂ (Periodic.mode M k z.2) * Periodic.mode M k' z.2)
    ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul (fun _ : ℝ => (1 : ℂ))
    (fun y => starRingEnd ℂ (Periodic.mode M k y) * Periodic.mode M k' y)
    (Set.Ioo 0 (min s t)) (Set.Ico (-(Real.pi * M)) (Real.pi * M)),
    integral_mode_inner M hM k k']
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (le_min hs ht), intervalIntegral.integral_const]
  simp only [sub_zero, Complex.real_smul, mul_one]

private theorem memLp_brownComplex (M : ℝ) (k : ℤ) (t : ℝ) :
    MemLp (brownComplex M k t) 2 stMeasure := by
  apply memLp_re_im_iff.mp
  constructor
  · have heq : (fun z => RCLike.re (brownComplex M k t z)) = brownKer M k t false := by
      funext z
      exact (brownKer_eq_reIm M k t false z).symm
    rw [heq]
    exact memLp_brownKer M k t false
  · have heq : (fun z => RCLike.im (brownComplex M k t z)) = brownKer M k t true := by
      funext z
      exact (brownKer_eq_reIm M k t true z).symm
    rw [heq]
    exact memLp_brownKer M k t true

private theorem integrable_brownComplex_mul (M : ℝ) (k k' : ℤ) (s t : ℝ) :
    Integrable (fun z => brownComplex M k s z * starRingEnd ℂ (brownComplex M k' t z))
      stMeasure := by
  have hi := (memLp_brownComplex M k s).integrable_mul (memLp_brownComplex M k' t).star
  have heq : brownComplex M k s * star (brownComplex M k' t) =
      fun z => brownComplex M k s z * starRingEnd ℂ (brownComplex M k' t z) := by
    funext z
    rfl
  rw [← heq]
  exact hi

private theorem dyadic_div_pow {t : ℝ} (ht : t ∈ dyadicRat) (n : ℕ) :
    t / (2 : ℝ) ^ n ∈ dyadicRat := by
  obtain ⟨m, i, rfl⟩ := ht
  exact ⟨m + n, i, by rw [pow_add, div_div]⟩

private theorem dyadic_point_grid {t : ℝ} (ht : t ∈ dyadicRat) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (t, (0 : ℝ)) ∈ parabolicGrid 0 0 := by
  obtain ⟨n, i, rfl⟩ := ht
  have hden : 0 < (2 : ℝ) ^ n := by positivity
  have hi0 : (0 : ℤ) ≤ i := by
    have hi := (le_div_iff₀ hden).mp ht0
    simp only [zero_mul] at hi
    exact_mod_cast hi
  have hiNat : (i.toNat : ℝ) = (i : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hi0
  have hi : i.toNat ≤ 2 ^ n := by
    have hb := (div_le_iff₀ hden).mp ht1
    simp only [one_mul] at hb
    rw [← hiNat] at hb
    exact_mod_cast hb
  have hbound : i.toNat * 2 ^ n ≤ 4 ^ n := by
    calc
      _ ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul_right _ hi
      _ = _ := by rw [← mul_pow]; norm_num
  have hp : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have heq : (i : ℝ) / 2 ^ n = ((i.toNat * 2 ^ n : ℕ) : ℝ) / 4 ^ n := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hiNat, hp]
    apply (div_eq_div_iff (by positivity) (by positivity)).2
    ring
  refine ⟨n, i.toNat * 2 ^ n, 0, hbound, by positivity, ?_⟩
  simp only [zero_add, Nat.cast_zero, zero_div]
  exact Prod.ext heq rfl

private theorem grid_time_bounds (d : ℝ × ℝ) (hd : d ∈ parabolicGrid 0 0) :
    0 ≤ d.1 ∧ d.1 ≤ 1 := by
  obtain ⟨m, i, j, hi, _hj, rfl⟩ := hd
  have hi' : (i : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast hi
  exact ⟨by positivity, by
    simpa only [zero_add] using (div_le_one (by positivity : (0 : ℝ) < 4 ^ m)).2 hi'⟩

section OUModes

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {W : Bool → (ℝ × ℝ → ℝ) → Ω → ℝ}

private theorem measurable_noise_window (j : Bool) (f : ℝ × ℝ → ℝ)
    (hf : MemLp f 2 stMeasure) (hs : Function.support f ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ) :
    Measurable[windowSigma P W (Set.Ioi 0)] (W j f) := by
  apply measurable_iff_comap_le.mpr
  exact le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le f
    (le_iSup_of_le ⟨hf, hs⟩ le_rfl)))

private theorem measurable_brownMode_window (M : ℝ) (k : ℤ) (t : ℝ) :
    Measurable[windowSigma P W (Set.Ioi 0)] (fun ω => brownMode M W k ω t) := by
  have hc (d : dyadicTime) : Measurable[windowSigma P W (Set.Ioi 0)]
      (cnoise W (brownKer M k d false) (brownKer M k d true)) := by
    have hm (j j' : Bool) := measurable_noise_window (P := P) (W := W) j
      (brownKer M k d j') (memLp_brownKer M k d j') (support_brownKer M k d j')
    have heq : cnoise W (brownKer M k d false) (brownKer M k d true) = fun ω =>
        ((W false (brownKer M k d false) ω - W true (brownKer M k d true) ω : ℝ) : ℂ) +
        ((W true (brownKer M k d false) ω + W false (brownKer M k d true) ω : ℝ) : ℂ) *
          Complex.I := by
      funext ω
      exact (Complex.re_add_im _).symm
    rw [heq]
    exact (Complex.continuous_ofReal.measurable.comp ((hm false false).sub (hm true true))).add
      ((Complex.continuous_ofReal.measurable.comp
        ((hm true false).add (hm false true))).mul_const _)
  let _ : MeasurableSpace Ω := windowSigma P W (Set.Ioi 0)
  exact (measurable_ext1_eval t).comp (Measurable.of_eval hc)

private theorem cnoise_gaussian {ι : Type*} (hW : IsIsonormalPair P W)
    (f g : ι → ℝ × ℝ → ℝ) (hf : ∀ i, MemLp (f i) 2 stMeasure)
    (hg : ∀ i, MemLp (g i) 2 stMeasure) :
    IsGaussianProcess (fun q : ι × Bool => fun ω => reIm q.2 (cnoise W (f q.1) (g q.1) ω)) P := by
  classical
  apply hW.isGaussianProcess.of_isGaussianProcess
  intro q
  let a : Bool × {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure} := (q.2, ⟨f q.1, hf q.1⟩)
  let b : Bool × {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure} := (!q.2, ⟨g q.1, hg q.1⟩)
  let I : Finset (Bool × {h : ℝ × ℝ → ℝ // MemLp h 2 stMeasure}) := {a, b}
  let A : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨a, by simp only [I, Finset.mem_insert,
    Finset.mem_singleton, true_or, eq_self]⟩
  let B : (I → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ⟨b, by simp only [I, Finset.mem_insert,
    Finset.mem_singleton, or_true, eq_self]⟩
  refine ⟨I, if q.2 then A + B else A - B, ?_⟩
  intro ω
  rcases q with ⟨i, j⟩
  cases j <;> rfl

private theorem integrable_noise (hW : IsIsonormalPair P W) (j : Bool) (f : ℝ × ℝ → ℝ)
    (hf : MemLp f 2 stMeasure) : Integrable (W j f) P :=
  (hW.isGaussianProcess.hasGaussianLaw_eval (j, ⟨f, hf⟩)).integrable

private theorem integral_cnoise_zero (hW : IsIsonormalPair P W) (f g : ℝ × ℝ → ℝ)
    (hf : MemLp f 2 stMeasure) (hg : MemLp g 2 stMeasure) : ∫ ω, cnoise W f g ω ∂P = 0 := by
  have h0f := integrable_noise hW false f hf
  have h1f := integrable_noise hW true f hf
  have h0g := integrable_noise hW false g hg
  have h1g := integrable_noise hW true g hg
  have hi : Integrable (cnoise W f g) P :=
    Integrable.re_im_iff.mp ⟨h0f.sub h1g, h1f.add h0g⟩
  apply Complex.ext
  · change RCLike.re (∫ ω, cnoise W f g ω ∂P) = 0
    rw [← integral_re hi]
    change (∫ ω, W false f ω - W true g ω ∂P) = 0
    rw [integral_sub h0f h1g, hW.integral_eq_zero false f hf,
      hW.integral_eq_zero true g hg, sub_self]
  · change RCLike.im (∫ ω, cnoise W f g ω ∂P) = 0
    rw [← integral_im hi]
    change (∫ ω, W true f ω + W false g ω ∂P) = 0
    rw [integral_add h1f h0g, hW.integral_eq_zero true f hf,
      hW.integral_eq_zero false g hg, add_zero]

private theorem raw_brown_covariance (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k k' : ℤ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    (∫ ω, cnoise W (brownKer M k s false) (brownKer M k s true) ω *
      starRingEnd ℂ (cnoise W (brownKer M k' t false) (brownKer M k' t true) ω) ∂P) =
        2 * (((min s t : ℝ) : ℂ) * (if k = k' then 1 else 0)) ∧
      (∫ ω, cnoise W (brownKer M k s false) (brownKer M k s true) ω *
        cnoise W (brownKer M k' t false) (brownKer M k' t true) ω ∂P) = 0 := by
  have h := hW.integral_cnoise_mul (brownKer M k s false) (brownKer M k s true)
    (brownKer M k' t false) (brownKer M k' t true) (memLp_brownKer M k s false)
    (memLp_brownKer M k s true) (memLp_brownKer M k' t false) (memLp_brownKer M k' t true)
  have hi := integrable_brownComplex_mul M k k' s t
  have heq : (⟨∫ z, brownKer M k s false z * brownKer M k' t false z +
        brownKer M k s true z * brownKer M k' t true z ∂stMeasure,
      ∫ z, brownKer M k s true z * brownKer M k' t false z -
        brownKer M k s false z * brownKer M k' t true z ∂stMeasure⟩ : ℂ) =
        ∫ z, brownComplex M k s z * starRingEnd ℂ (brownComplex M k' t z) ∂stMeasure := by
    apply Complex.ext
    · change _ = RCLike.re (∫ z, brownComplex M k s z *
        starRingEnd ℂ (brownComplex M k' t z) ∂stMeasure)
      rw [← integral_re hi]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      simp only [brownKer_eq_reIm, reIm, Bool.false_eq_true, ite_false, ite_true]
      change _ = (brownComplex M k s z * starRingEnd ℂ (brownComplex M k' t z)).re
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    · change _ = RCLike.im (∫ z, brownComplex M k s z *
        starRingEnd ℂ (brownComplex M k' t z) ∂stMeasure)
      rw [← integral_im hi]
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      simp only [brownKer_eq_reIm, reIm, Bool.false_eq_true, ite_false, ite_true]
      change _ = (brownComplex M k s z * starRingEnd ℂ (brownComplex M k' t z)).im
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
      ring
  rw [heq, integral_brownComplex_mul M hM k k' s t hs ht] at h
  exact h

private theorem integral_reIm_mul_of_cov (X Y : Ω → ℂ) (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (R : ℝ)
    (hcov : (∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P) = (2 * R : ℝ))
    (hpseudo : (∫ ω, X ω * Y ω ∂P) = 0) (j j' : Bool) :
    (∫ ω, reIm j (X ω) * reIm j' (Y ω) ∂P) = if j = j' then R else 0 := by
  have h00 : Integrable (fun ω => (X ω).re * (Y ω).re) P := by
    simpa only [Pi.mul_def, RCLike.re_to_complex, RCLike.im_to_complex] using
      hX.re.integrable_mul hY.re
  have h01 : Integrable (fun ω => (X ω).re * (Y ω).im) P := by
    simpa only [Pi.mul_def, RCLike.re_to_complex, RCLike.im_to_complex] using
      hX.re.integrable_mul hY.im
  have h10 : Integrable (fun ω => (X ω).im * (Y ω).re) P := by
    simpa only [Pi.mul_def, RCLike.re_to_complex, RCLike.im_to_complex] using
      hX.im.integrable_mul hY.re
  have h11 : Integrable (fun ω => (X ω).im * (Y ω).im) P := by
    simpa only [Pi.mul_def, RCLike.re_to_complex, RCLike.im_to_complex] using
      hX.im.integrable_mul hY.im
  have hi : Integrable (fun ω => X ω * Y ω) P := by
    simpa only [Pi.mul_def] using hX.integrable_mul hY
  have hic : Integrable (fun ω => X ω * starRingEnd ℂ (Y ω)) P := by
    simpa only [Pi.mul_def, Pi.star_apply, starRingEnd_apply] using hX.integrable_mul hY.star
  have hsum : (∫ ω, (X ω).re * (Y ω).re ∂P) + (∫ ω, (X ω).im * (Y ω).im ∂P) = 2 * R := by
    rw [← integral_add h00 h11]
    calc
      _ = ∫ ω, RCLike.re (X ω * starRingEnd ℂ (Y ω)) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          change _ = (X ω * starRingEnd ℂ (Y ω)).re
          simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
          ring
      _ = _ := by rw [integral_re hic, hcov]; rfl
  have hdiff : (∫ ω, (X ω).re * (Y ω).re ∂P) - (∫ ω, (X ω).im * (Y ω).im ∂P) = 0 := by
    rw [← integral_sub h00 h11]
    calc
      _ = ∫ ω, RCLike.re (X ω * Y ω) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          simp only [RCLike.re_to_complex, Complex.mul_re]
      _ = _ := by rw [integral_re hi, hpseudo]; rfl
  have hcross : (∫ ω, (X ω).im * (Y ω).re ∂P) - (∫ ω, (X ω).re * (Y ω).im ∂P) = 0 := by
    rw [← integral_sub h10 h01]
    calc
      _ = ∫ ω, RCLike.im (X ω * starRingEnd ℂ (Y ω)) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          change _ = (X ω * starRingEnd ℂ (Y ω)).im
          simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im]
          ring
      _ = _ := by rw [integral_im hic, hcov]; rfl
  have hcross' : (∫ ω, (X ω).re * (Y ω).im ∂P) + (∫ ω, (X ω).im * (Y ω).re ∂P) = 0 := by
    rw [← integral_add h01 h10]
    calc
      _ = ∫ ω, RCLike.im (X ω * Y ω) ∂P := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun ω => by
          simp only [RCLike.im_to_complex, Complex.mul_im]
      _ = _ := by rw [integral_im hi, hpseudo]; rfl
  cases j <;> cases j' <;>
    simp only [reIm, Bool.false_eq_true, ite_false, ite_true, reduceCtorEq]
  all_goals linarith

private theorem memLp_cnoise (hW : IsIsonormalPair P W) (f g : ℝ × ℝ → ℝ)
    (hf : MemLp f 2 stMeasure) (hg : MemLp g 2 stMeasure) : MemLp (cnoise W f g) 2 P := by
  have hG := cnoise_gaussian hW (fun _ : Unit => f) (fun _ => g) (fun _ => hf) (fun _ => hg)
  apply memLp_re_im_iff.mp
  constructor
  · exact (hG.hasGaussianLaw_eval ((), false)).memLp (p := 2) (by norm_num)
  · exact (hG.hasGaussianLaw_eval ((), true)).memLp (p := 2) (by norm_num)

private theorem raw_brown_real_covariance (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k k' : ℤ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (j j' : Bool) :
    (∫ ω, reIm j (cnoise W (brownKer M k s false) (brownKer M k s true) ω) *
      reIm j' (cnoise W (brownKer M k' t false) (brownKer M k' t true) ω) ∂P) =
        if k = k' ∧ j = j' then min s t else 0 := by
  have h := raw_brown_covariance hW M hM k k' s t hs ht
  let R : ℝ := if k = k' then min s t else 0
  have hc : (∫ ω, cnoise W (brownKer M k s false) (brownKer M k s true) ω *
      starRingEnd ℂ (cnoise W (brownKer M k' t false) (brownKer M k' t true) ω) ∂P) =
        (2 * R : ℝ) := by
    rw [h.1]
    by_cases hk : k = k' <;> simp only [R, hk, ite_true, ite_false, mul_one, mul_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_zero]
  have he := integral_reIm_mul_of_cov _ _
    (memLp_cnoise hW _ _ (memLp_brownKer M k s false) (memLp_brownKer M k s true))
    (memLp_cnoise hW _ _ (memLp_brownKer M k' t false) (memLp_brownKer M k' t true)) R hc h.2 j j'
  rw [he]
  by_cases hk : k = k' <;> by_cases hj : j = j' <;>
    simp only [R, hk, hj, ite_true, ite_false, and_self, false_and, and_false]

private theorem integral_norm_sq_of_cov (X : Ω → ℂ) (r : ℝ)
    (h : (∫ ω, X ω * starRingEnd ℂ (X ω) ∂P) = r) : ∫ ω, ‖X ω‖ ^ 2 ∂P = r := by
  have heq : (fun ω => ((‖X ω‖ ^ 2 : ℝ) : ℂ)) =
      fun ω => X ω * starRingEnd ℂ (X ω) := by
    funext ω
    simpa only [Complex.ofReal_pow] using (Complex.mul_conj' (X ω)).symm
  rw [← heq, integral_complex_ofReal] at h
  exact_mod_cast h

private theorem integrable_mul_conj {X Y : Ω → ℂ} (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    Integrable (fun ω => X ω * starRingEnd ℂ (Y ω)) P := by
  simpa only [Pi.mul_def, Pi.star_apply, starRingEnd_apply] using hX.integrable_mul hY.star

private theorem integral_norm_sub_sq_of_cov (X Y : Ω → ℂ) (hX : MemLp X 2 P)
    (hY : MemLp Y 2 P) (a b c : ℝ)
    (hxx : (∫ ω, X ω * starRingEnd ℂ (X ω) ∂P) = a)
    (hyy : (∫ ω, Y ω * starRingEnd ℂ (Y ω) ∂P) = b)
    (hxy : (∫ ω, X ω * starRingEnd ℂ (Y ω) ∂P) = c)
    (hyx : (∫ ω, Y ω * starRingEnd ℂ (X ω) ∂P) = c) :
    ∫ ω, ‖X ω - Y ω‖ ^ 2 ∂P = a + b - 2 * c := by
  apply integral_norm_sq_of_cov (fun ω => X ω - Y ω)
  have heq : (fun ω => (X ω - Y ω) * starRingEnd ℂ (X ω - Y ω)) = fun ω =>
      (X ω * starRingEnd ℂ (X ω) + Y ω * starRingEnd ℂ (Y ω)) -
        (X ω * starRingEnd ℂ (Y ω) + Y ω * starRingEnd ℂ (X ω)) := by
    funext ω
    rw [map_sub]
    ring
  have hi₁ : Integrable (fun ω => X ω * starRingEnd ℂ (X ω) +
      Y ω * starRingEnd ℂ (Y ω)) P := by
    simpa only [Pi.add_def] using (integrable_mul_conj hX hX).add (integrable_mul_conj hY hY)
  have hi₂ : Integrable (fun ω => X ω * starRingEnd ℂ (Y ω) +
      Y ω * starRingEnd ℂ (X ω)) P := by
    simpa only [Pi.add_def] using (integrable_mul_conj hX hY).add (integrable_mul_conj hY hX)
  rw [heq, integral_sub hi₁ hi₂,
    integral_add (integrable_mul_conj hX hX) (integrable_mul_conj hY hY),
    integral_add (integrable_mul_conj hX hY) (integrable_mul_conj hY hX), hxx, hyy, hxy, hyx]
  push_cast
  ring

private theorem raw_brown_norm_sq (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, ‖cnoise W (brownKer M k t false) (brownKer M k t true) ω‖ ^ 2 ∂P = 2 * t := by
  apply integral_norm_sq_of_cov
  simpa only [min_self, ite_true, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    (raw_brown_covariance hW M hM k k t t ht ht).1

private theorem raw_brown_increment_sq (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ ω, ‖cnoise W (brownKer M k s false) (brownKer M k s true) ω -
      cnoise W (brownKer M k t false) (brownKer M k t true) ω‖ ^ 2 ∂P = 2 * |s - t| := by
  have hcov (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
      (∫ ω, cnoise W (brownKer M k s false) (brownKer M k s true) ω *
        starRingEnd ℂ (cnoise W (brownKer M k t false) (brownKer M k t true) ω) ∂P) =
          (2 * min s t : ℝ) := by
    simpa only [ite_true, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      (raw_brown_covariance hW M hM k k s t hs ht).1
  rw [integral_norm_sub_sq_of_cov _ _
    (memLp_cnoise hW _ _ (memLp_brownKer M k s false) (memLp_brownKer M k s true))
    (memLp_cnoise hW _ _ (memLp_brownKer M k t false) (memLp_brownKer M k t true))
    (2 * s) (2 * t) (2 * min s t) (by simpa only [min_self] using hcov s s hs hs)
    (by simpa only [min_self] using hcov t t ht ht) (hcov s t hs ht)
    (by simpa only [min_comm] using hcov t s ht hs)]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

private theorem measurable_raw_brown_window (M : ℝ) (k : ℤ) (t : ℝ) :
    Measurable[windowSigma P W (Set.Ioi 0)]
      (cnoise W (brownKer M k t false) (brownKer M k t true)) := by
  have hm (j j' : Bool) := measurable_noise_window (P := P) (W := W) j
    (brownKer M k t j') (memLp_brownKer M k t j') (support_brownKer M k t j')
  have heq : cnoise W (brownKer M k t false) (brownKer M k t true) = fun ω =>
      ((W false (brownKer M k t false) ω - W true (brownKer M k t true) ω : ℝ) : ℂ) +
      ((W true (brownKer M k t false) ω + W false (brownKer M k t true) ω : ℝ) : ℂ) *
        Complex.I := by
    funext ω
    exact (Complex.re_add_im _).symm
  rw [heq]
  exact (Complex.continuous_ofReal.measurable.comp ((hm false false).sub (hm true true))).add
    ((Complex.continuous_ofReal.measurable.comp ((hm true false).add (hm false true))).mul_const _)

private theorem raw_brown_complexGaussian (hW : IsIsonormalPair P W) (M : ℝ) :
    IsComplexGaussianFamily P (fun q : ℤ × ℝ =>
      cnoise W (brownKer M q.1 q.2 false) (brownKer M q.1 q.2 true)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact cnoise_gaussian hW (fun q : ℤ × ℝ => brownKer M q.1 q.2 false)
      (fun q => brownKer M q.1 q.2 true) (fun q => memLp_brownKer M q.1 q.2 false)
      (fun q => memLp_brownKer M q.1 q.2 true)
  · intro q
    exact (measurable_raw_brown_window (P := P) (W := W) M q.1 q.2).mono
      (hW.windowSigma_le _) le_rfl
  · intro q
    exact integral_cnoise_zero hW _ _ (memLp_brownKer M q.1 q.2 false)
      (memLp_brownKer M q.1 q.2 true)

private theorem raw_brown_ae_uc (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (n : ℕ) :
    ∀ᵐ ω ∂P, UniformContinuousOn
      (fun d : dyadicTime => cnoise W (brownKer M k d false) (brownKer M k d true) ω)
      {d | (d : ℝ) ≤ n} := by
  let _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  let N : ℝ := 2 ^ n
  let X : ℝ × ℝ → Ω → ℂ := fun d =>
    cnoise W (brownKer M k (N * d.1) false) (brownKer M k (N * d.1) true)
  have hN : 0 < N := by dsimp [N]; positivity
  have hscale : (n : ℝ) ≤ N := by
    have hb : ∀ j : ℕ, (j : ℝ) ≤ 2 ^ j := by
      intro j
      induction j with
      | zero => norm_num
      | succ j hj =>
        rw [Nat.cast_succ, pow_succ]
        have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
        linarith
    exact hb n
  have hg := raw_brown_complexGaussian hW M
  have hX : IsComplexGaussianFamily P (fun d : parabolicGrid 0 0 => X d) := by
    refine ⟨?_, ?_, ?_⟩
    · exact hg.1.comp_right (fun q : parabolicGrid 0 0 × Bool => ((k, N * q.1.1.1), q.2))
    · intro d
      exact hg.2.1 (k, N * d.1.1)
    · intro d
      exact hg.2.2 (k, N * d.1.1)
  have h0 : (∫ ω, ‖X (0, 0) ω‖ ^ 2 ∂P) ≤ 2 * N := by
    change (∫ ω, ‖cnoise W (brownKer M k (N * 0) false) (brownKer M k (N * 0) true) ω‖ ^ 2 ∂P) ≤ _
    rw [mul_zero, raw_brown_norm_sq hW M hM k 0 le_rfl, mul_zero]
    positivity
  have hinc (d : ℝ × ℝ) (hd : d ∈ parabolicGrid 0 0) (d' : ℝ × ℝ)
      (hd' : d' ∈ parabolicGrid 0 0) :
      (∫ ω, ‖X d ω - X d' ω‖ ^ 2 ∂P) ≤
        2 * N * (|d.1 - d'.1| ^ (1 / 2 : ℝ) + |d.2 - d'.2|) := by
    obtain ⟨hd0, hd1⟩ := grid_time_bounds d hd
    obtain ⟨hd'0, hd'1⟩ := grid_time_bounds d' hd'
    change (∫ ω, ‖cnoise W (brownKer M k (N * d.1) false) (brownKer M k (N * d.1) true) ω -
      cnoise W (brownKer M k (N * d'.1) false) (brownKer M k (N * d'.1) true) ω‖ ^ 2 ∂P) ≤ _
    rw [raw_brown_increment_sq hW M hM k _ _ (mul_nonneg hN.le hd0) (mul_nonneg hN.le hd'0),
      show N * d.1 - N * d'.1 = N * (d.1 - d'.1) by ring, abs_mul, abs_of_pos hN]
    have hab : |d.1 - d'.1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hhalf : |d.1 - d'.1| ≤ |d.1 - d'.1| ^ (1 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge'
        (abs_nonneg (d.1 - d'.1)) hab (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
    nlinarith [abs_nonneg (d.2 - d'.2)]
  have hu := (gaussian_chaining P 0 0 (2 * N) le_rfl (by positivity) X hX h0 hinc).2.2
  have hlin : UniformContinuous (fun x : ℝ => x / N) := by
    simpa only [Pi.smul_def, smul_eq_mul, id_eq, div_eq_mul_inv, mul_comm] using
      (uniformContinuous_id.const_smul (N⁻¹ : ℝ) :
        UniformContinuous (fun x : ℝ => N⁻¹ • x))
  have hmap : UniformContinuous (fun d : dyadicTime => ((d : ℝ) / N, (0 : ℝ))) :=
    (hlin.comp uniformContinuous_subtype_val).prodMk uniformContinuous_const
  have hgrid (d : dyadicTime) (hd : (d : ℝ) ≤ n) : ((d : ℝ) / N, (0 : ℝ)) ∈ parabolicGrid 0 0 :=
    dyadic_point_grid (dyadic_div_pow d.2.2 n) (div_nonneg d.2.1 hN.le)
      ((div_le_one hN).2 (hd.trans hscale))
  filter_upwards [hu] with ω hω
  have hsmap : Set.MapsTo (fun d : dyadicTime => ((d : ℝ) / N, (0 : ℝ)))
      {d | (d : ℝ) ≤ n} (parabolicGrid 0 0) := fun d hd => hgrid d hd
  have hc : UniformContinuousOn (fun d : dyadicTime => X ((d : ℝ) / N, 0) ω)
      {d | (d : ℝ) ≤ n} := hω.comp hmap.uniformContinuousOn hsmap
  have heq (d : dyadicTime) : N * ((d : ℝ) / N) = (d : ℝ) := by field_simp
  simpa only [Function.comp_def, X, heq] using hc

private theorem noise_zero_ae (hW : IsIsonormalPair P W) (j : Bool) :
    W j (0 : ℝ × ℝ → ℝ) =ᵐ[P] 0 := by
  have h := hW.linear_ae j 0 0 (0 : ℝ × ℝ → ℝ) 0 MemLp.zero MemLp.zero
  have hker : (fun _ : ℝ × ℝ => (0 : ℝ)) = 0 := by funext z; simp only [Pi.zero_apply]
  have hval : (fun _ : Ω => (0 : ℝ)) = 0 := by funext ω; simp only [Pi.zero_apply]
  simpa only [zero_mul, zero_add, hker, hval] using h

private theorem raw_brown_zero_ae (hW : IsIsonormalPair P W) (M : ℝ) (k : ℤ) :
    cnoise W (brownKer M k 0 false) (brownKer M k 0 true) =ᵐ[P] 0 := by
  have hk (j : Bool) : brownKer M k 0 j = 0 := by
    funext z
    simp only [brownKer, Set.Ioo_self, Set.empty_prod, Set.indicator_empty, Pi.zero_apply]
  rw [hk false, hk true]
  filter_upwards [noise_zero_ae hW false, noise_zero_ae hW true] with ω h0 h1
  apply Complex.ext <;>
    simp only [cnoise, h0, h1, Pi.zero_apply, sub_self, add_zero, Complex.zero_re, Complex.zero_im]

private theorem ae_brown_extension (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) (k : ℤ) :
    ∀ᵐ ω ∂P, brownGood (fun d => cnoise W (brownKer M k d false) (brownKer M k d true) ω) ∧
      Continuous (dyadicExtend1
        (fun d => cnoise W (brownKer M k d false) (brownKer M k d true) ω)) ∧
      ∀ d : dyadicTime, brownMode M W k ω d =
        cnoise W (brownKer M k d false) (brownKer M k d true) ω := by
  have hu := ae_all_iff.mpr (fun n : ℕ => raw_brown_ae_uc hW M hM k n)
  filter_upwards [hu, raw_brown_zero_ae hW M k] with ω hu hzero
  let c : dyadicTime → ℂ := fun d => cnoise W (brownKer M k d false) (brownKer M k d true) ω
  have huc : ∀ n : ℕ, UniformContinuousOn c {d | (d : ℝ) ≤ n} := hu
  have hc : Continuous (dyadicExtend1 c) := continuous_dyadicExtend1_of_uc huc
  have hgood : brownGood c := by
    refine ⟨?_, ?_⟩
    · intro n k
      obtain ⟨δ, hδ0, hδ⟩ := Metric.uniformContinuousOn_iff.mp (huc n) (((k : ℝ) + 1)⁻¹)
        (by positivity)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ0
      refine ⟨m, ?_⟩
      intro d d' hd hd' hdd
      have hdist : dist d d' < δ := by
        rw [Subtype.dist_eq, Real.dist_eq]
        exact hdd.trans_lt (by simpa only [one_div] using hm)
      have hnorm := hδ d hd d' hd' hdist
      rw [dist_eq_norm] at hnorm
      exact hnorm.le
    · let d0 : dyadicTime := ⟨0, ⟨le_rfl, 0, 0, by norm_num⟩⟩
      have heq := dyadicExtend1_eq_at huc d0
      exact heq.trans hzero
  refine ⟨hgood, hc, ?_⟩
  intro d
  change ext1 c d = c d
  rw [ext1, dite_eq_left ⟨hgood, hc⟩]
  exact dyadicExtend1_eq_at huc d

private theorem eLpNorm_two_integral (X : Ω → ℂ) (hX : MemLp X 2 P) :
    eLpNorm X 2 P = (ENNReal.ofReal (∫ ω, ‖X ω‖ ^ 2 ∂P)) ^ (1 / 2 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
    hX.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal
    (hX.integrable_norm_pow (p := 2) (by norm_num))
    (Eventually.of_forall fun ω => sq_nonneg ‖X ω‖)]
  apply lintegral_congr
  intro ω
  rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _) 2]

private theorem brownMode_ae_raw (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    (fun ω => brownMode M W k ω t) =ᵐ[P]
      cnoise W (brownKer M k t false) (brownKer M k t true) := by
  let _ := hW.isProbabilityMeasure
  obtain ⟨u, hu, hut⟩ := mem_closure_iff_seq_limit.mp (denseRange_dyadicHalf ⟨t, ht⟩)
  choose d hd using hu
  have hdt : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 t) := by
    have h := continuous_subtype_val.tendsto (⟨t, ht⟩ : Set.Ici (0 : ℝ))
    simpa only [Function.comp_def, ← hd, dyadicHalf] using h.comp hut
  let X (n : ℕ) := cnoise W (brownKer M k (d n) false) (brownKer M k (d n) true)
  let Y := cnoise W (brownKer M k t false) (brownKer M k t true)
  have hX (n : ℕ) : MemLp (X n) 2 P :=
    memLp_cnoise hW _ _ (memLp_brownKer M k (d n) false)
      (memLp_brownKer M k (d n) true)
  have hY : MemLp Y 2 P :=
    memLp_cnoise hW _ _ (memLp_brownKer M k t false) (memLp_brownKer M k t true)
  have hnorm (n : ℕ) : eLpNorm (X n - Y) 2 P =
      (ENNReal.ofReal (2 * |(d n : ℝ) - t|)) ^ (1 / 2 : ℝ) := by
    rw [eLpNorm_two_integral _ ((hX n).sub hY)]
    congr 2
    exact raw_brown_increment_sq hW M hM k (d n) t (d n).2.1 ht
  have hv : Tendsto (fun n => ENNReal.ofReal (2 * |(d n : ℝ) - t|)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, abs_zero, mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds (x := (2 : ℝ))).mul
          (hdt.sub (tendsto_const_nhds (x := t))).abs)
  have hconv : TendstoInMeasure P X atTop Y := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    simp_rw [hnorm]
    simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
      hv.ennrpow_const (1 / 2 : ℝ)
  have hmeas (s : ℝ) : Measurable (fun ω => brownMode M W k ω s) :=
    (measurable_brownMode_window (P := P) (W := W) M k s).mono
      (hW.windowSigma_le _) le_rfl
  have hbconv : TendstoInMeasure P (fun n ω => brownMode M W k ω (d n)) atTop
      (fun ω => brownMode M W k ω t) :=
    tendstoInMeasure_of_tendsto_ae (fun n => (hmeas (d n)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => (brownMode M W k ω).continuous.continuousAt.tendsto.comp hdt)
  have heq (n : ℕ) : (fun ω => brownMode M W k ω (d n)) =ᵐ[P] X n := by
    filter_upwards [ae_brown_extension hW M hM k] with ω hω
    exact hω.2.2 (d n)
  exact tendstoInMeasure_ae_unique (hbconv.congr_left heq) hconv

omit [MeasurableSpace Ω] in
private theorem brownMode_clamp (M : ℝ) (k : ℤ) (ω : Ω) (t : ℝ) :
    brownMode M W k ω t = brownMode M W k ω (max t 0) := by
  unfold brownMode ext1
  split_ifs
  · simp only [ContinuousMap.coe_mk, dyadicExtend1, max_assoc, max_self]
  · rfl

private theorem brownMode_ae_raw_clamp (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (t : ℝ) : (fun ω => brownMode M W k ω t) =ᵐ[P]
      cnoise W (brownKer M k (max t 0) false) (brownKer M k (max t 0) true) := by
  have heq : (fun ω => brownMode M W k ω t) =
      (fun ω => brownMode M W k ω (max t 0)) := funext fun ω => brownMode_clamp M k ω t
  rw [heq]
  exact brownMode_ae_raw hW M hM k (max t 0) (le_max_right _ _)

/-- Prop. S3.9(a) ([R2]): continuous Brownian modes, `β_n(ω, 0) = 0` for every `ω`,
`β_n(t) = ζ(b_{n,t})` a.s., noise-measurable, jointly centred Gaussian with covariance
`(s ∧ t) δ`. -/
theorem IsIsonormalPair.brownMode_spec (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    (∀ k ω, brownMode M W k ω 0 = 0) ∧
      (∀ k t, 0 ≤ t → (fun ω ↦ brownMode M W k ω t) =ᵐ[P]
        cnoise W (brownKer M k t false) (brownKer M k t true)) ∧
      (∀ k t, Measurable[windowSigma P W (Set.Ioi 0)] fun ω ↦ brownMode M W k ω t) ∧
      IsGaussianProcess (fun q : ℤ × ℝ × Bool ↦ fun ω ↦ reIm q.2.2 (brownMode M W q.1 ω q.2.1)) P ∧
      (∀ q : ℤ × ℝ × Bool, ∫ ω, reIm q.2.2 (brownMode M W q.1 ω q.2.1) ∂P = 0) ∧
      ∀ k k' s t (j j' : Bool), 0 ≤ s → 0 ≤ t →
        ∫ ω, reIm j (brownMode M W k ω s) * reIm j' (brownMode M W k' ω t) ∂P =
          if k = k' ∧ j = j' then min s t else 0 := by
  let _ := hW.isProbabilityMeasure
  refine ⟨brownMode_zero M W, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t ht
    exact brownMode_ae_raw hW M hM k t ht
  · intro k t
    exact measurable_brownMode_window M k t
  · have hg := (raw_brown_complexGaussian hW M).1.comp_right
      (fun q : ℤ × ℝ × Bool => ((q.1, max q.2.1 0), q.2.2))
    apply hg.congr
    intro q
    filter_upwards [brownMode_ae_raw_clamp hW M hM q.1 q.2.1] with ω hω
    change reIm q.2.2 _ = reIm q.2.2 _
    rw [hω]
  · intro q
    have heq : (∫ ω, reIm q.2.2 (brownMode M W q.1 ω q.2.1) ∂P) =
        ∫ ω, reIm q.2.2 (cnoise W (brownKer M q.1 (max q.2.1 0) false)
          (brownKer M q.1 (max q.2.1 0) true) ω) ∂P := by
      apply integral_congr_ae
      filter_upwards [brownMode_ae_raw_clamp hW M hM q.1 q.2.1] with ω hω
      rw [hω]
    rw [heq]
    have hi := memLp_cnoise hW _ _ (memLp_brownKer M q.1 (max q.2.1 0) false)
      (memLp_brownKer M q.1 (max q.2.1 0) true)
    have hm := (raw_brown_complexGaussian hW M).2.2 (q.1, max q.2.1 0)
    rcases q with ⟨k, t, j⟩
    cases j
    · change (∫ ω, RCLike.re (cnoise W _ _ ω) ∂P) = 0
      rw [integral_re (hi.integrable (by norm_num)), hm]
      rfl
    · change (∫ ω, RCLike.im (cnoise W _ _ ω) ∂P) = 0
      rw [integral_im (hi.integrable (by norm_num)), hm]
      rfl
  · intro k k' s t j j' hs ht
    calc
      _ = ∫ ω, reIm j (cnoise W (brownKer M k s false) (brownKer M k s true) ω) *
          reIm j' (cnoise W (brownKer M k' t false) (brownKer M k' t true) ω) ∂P := by
        apply integral_congr_ae
        filter_upwards [brownMode_ae_raw hW M hM k s hs,
          brownMode_ae_raw hW M hM k' t ht] with ω hω hω'
        rw [hω, hω']
      _ = _ := raw_brown_real_covariance hW M hM k k' s t hs ht j j'

private theorem brownComplex_increment_sq (M : ℝ) (hM : 0 < M) (k : ℤ)
    (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    ∫ z, ‖brownComplex M k s z - brownComplex M k t z‖ ^ 2 ∂stMeasure = |s - t| := by
  have hcov (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      (∫ z, brownComplex M k a z * starRingEnd ℂ (brownComplex M k b z)
        ∂stMeasure) = ((min a b : ℝ) : ℂ) := by
    simpa only [ite_true, mul_one] using integral_brownComplex_mul M hM k k a b ha hb
  rw [integral_norm_sub_sq_of_cov _ _ (memLp_brownComplex M k s)
    (memLp_brownComplex M k t) s t (min s t)
    (by simpa only [min_self] using hcov s s hs hs)
    (by simpa only [min_self] using hcov t t ht ht) (hcov s t hs ht)
    (by simpa only [min_comm] using hcov t s ht hs)]
  rcases le_total s t with h | h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
    ring

omit [MeasurableSpace Ω] in
private theorem continuous_brownKer (M : ℝ) (hM : 0 < M) (k : ℤ) (j : Bool) :
    Continuous fun t : Set.Ici (0 : ℝ) =>
      (memLp_brownKer M k t j).toLp (brownKer M k t j) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hsq : Tendsto (fun s : Set.Ici (0 : ℝ) =>
      ‖(memLp_brownKer M k s j).toLp (brownKer M k s j) -
        (memLp_brownKer M k t j).toLp (brownKer M k t j)‖ ^ 2) (𝓝 t) (𝓝 0) := by
    apply squeeze_zero (fun _ => sq_nonneg _)
      (fun s => ?_) (show Tendsto (fun s : Set.Ici (0 : ℝ) => |(s : ℝ) - t|)
        (𝓝 t) (𝓝 0) from by
          simpa only [sub_self, abs_zero] using
            ((continuous_subtype_val.tendsto t).sub_const (t : ℝ)).abs)
    rw [← MemLp.toLp_sub, norm_sq_eq_re_inner (𝕜 := ℝ), L2.inner_def]
    simp only [RCLike.re_to_real]
    have heq : (∫ z, inner ℝ
        (((memLp_brownKer M k s j).sub (memLp_brownKer M k t j)).toLp
          (brownKer M k s j - brownKer M k t j) z)
        (((memLp_brownKer M k s j).sub (memLp_brownKer M k t j)).toLp
          (brownKer M k s j - brownKer M k t j) z) ∂stMeasure) =
        ∫ z, (brownKer M k s j z - brownKer M k t j z) ^ 2 ∂stMeasure := by
      apply integral_congr_ae
      filter_upwards [((memLp_brownKer M k s j).sub
        (memLp_brownKer M k t j)).coeFn_toLp] with z hz
      simp only [hz, Pi.sub_apply, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    rw [heq, ← brownComplex_increment_sq M hM k s t s.2 t.2]
    apply integral_mono
    · exact ((memLp_brownKer M k s j).sub (memLp_brownKer M k t j)).integrable_sq
    · exact ((memLp_brownComplex M k s).sub
        (memLp_brownComplex M k t)).integrable_norm_pow (by norm_num)
    · intro z
      dsimp only
      rw [brownKer_eq_reIm, brownKer_eq_reIm]
      cases j
      · change ((brownComplex M k s z).re - (brownComplex M k t z).re) ^ 2 ≤ _
        rw [← Complex.sub_re]
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2
          (Complex.abs_re_le_norm (brownComplex M k s z - brownComplex M k t z))
      · change ((brownComplex M k s z).im - (brownComplex M k t z).im) ^ 2 ≤ _
        rw [← Complex.sub_im]
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).2
          (Complex.abs_im_le_norm (brownComplex M k s z - brownComplex M k t z))
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hh

private theorem integral_exp_backwards (l t r : ℝ) :
    l * (∫ u in r..t, Real.exp (-l * (t - u))) = 1 - Real.exp (-l * (t - r)) := by
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (-l * (t - v)))
      (l * Real.exp (-l * (t - u))) u := by
    convert (((hasDerivAt_const u t).sub (hasDerivAt_id u)).const_mul (-l)).exp using 1 <;>
      dsimp only [Pi.sub_apply, id_eq]; ring
  have hi : IntervalIntegrable (fun u : ℝ => l * Real.exp (-l * (t - u))) volume r t :=
    (by fun_prop : Continuous (fun u : ℝ => l * Real.exp (-l * (t - u)))).intervalIntegrable _ _
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) hi
  simpa only [intervalIntegral.integral_const_mul, sub_self, mul_zero, Real.exp_zero] using he

private theorem integral_brownKer_time (M : ℝ) (k : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (j : Bool) (l : ℝ) (z : ℝ × ℝ) :
    l * (∫ u in (0 : ℝ)..t, Real.exp (-l * (t - u)) * brownKer M k u j z) =
      (1 - Real.exp (-l * (t - z.1))) * brownKer M k t j z := by
  let B : ℝ := if j then (starRingEnd ℂ (Periodic.mode M k z.2)).im
    else (starRingEnd ℂ (Periodic.mode M k z.2)).re
  by_cases hy : z.2 ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  · by_cases hr : 0 < z.1
    · by_cases hrt : z.1 < t
      · have heq : (fun u => Real.exp (-l * (t - u)) * brownKer M k u j z) =
            (Set.Ioi z.1).indicator (fun u => Real.exp (-l * (t - u)) * B) := by
          funext u
          simp only [brownKer, Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, hr, hy,
            true_and, and_true, B, Set.mem_Ioi]
          split_ifs <;> simp only [mul_zero]
        rw [heq, intervalIntegral.integral_of_le ht, integral_indicator measurableSet_Ioi,
          Measure.restrict_restrict measurableSet_Ioi]
        have hs : Set.Ioi z.1 ∩ Set.Ioc 0 t = Set.Ioc z.1 t := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
          constructor <;> intro h
          · exact ⟨h.1, h.2.2⟩
          · exact ⟨h.1, hr.trans h.1, h.2⟩
        rw [hs, ← intervalIntegral.integral_of_le hrt.le,
          intervalIntegral.integral_mul_const, ← mul_assoc, integral_exp_backwards]
        simp only [brownKer, Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, hr, hrt, hy,
          and_self, ite_true, B]
      · have heq : (∫ u in (0 : ℝ)..t, Real.exp (-l * (t - u)) * brownKer M k u j z) = 0 := by
          apply intervalIntegral.integral_zero_ae
          apply Eventually.of_forall
          intro u hu
          rw [Set.uIoc_of_le ht] at hu
          have hu' : ¬ z.1 < u := not_lt.mpr (hu.2.trans (le_of_not_gt hrt))
          simp only [brownKer, Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, hu',
            and_false, false_and, ite_false, mul_zero]
        rw [heq]
        simp only [brownKer, Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, hrt,
          and_false, false_and, ite_false, mul_zero]
    · have hk (u : ℝ) : brownKer M k u j z = 0 := by
        simp only [brownKer, Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, hr,
          false_and, ite_false]
      simp only [hk, mul_zero, intervalIntegral.integral_zero]
  · have hk (u : ℝ) : brownKer M k u j z = 0 := by
      simp only [brownKer, Set.indicator_apply, Set.mem_prod, hy, and_false, ite_false]
    simp only [hk, mul_zero, intervalIntegral.integral_zero]

private def dampKer (M : ℝ) (k : ℤ) (t l : ℝ) (j : Bool) (z : ℝ × ℝ) : ℝ :=
  Real.exp (-l * (t - z.1)) * brownKer M k t j z

private theorem measurable_brownKer (M : ℝ) (k : ℤ) (t : ℝ) (j : Bool) :
    Measurable (brownKer M k t j) :=
  (continuous_brownProfile M k j).measurable.indicator
    (measurableSet_Ioo.prod measurableSet_Ico)

private theorem memLp_dampKer (M : ℝ) (k : ℤ) (t l : ℝ) (hl : 0 ≤ l) (j : Bool) :
    MemLp (dampKer M k t l j) 2 stMeasure := by
  have hm : Measurable (dampKer M k t l j) :=
    (by fun_prop : Measurable (fun z : ℝ × ℝ => Real.exp (-l * (t - z.1)))).mul
      (measurable_brownKer M k t j)
  apply (memLp_brownKer M k t j).of_le hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro z
  dsimp only [dampKer]
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  by_cases hz : z ∈ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  · have he : Real.exp (-l * (t - z.1)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl)
        (sub_nonneg.mpr hz.1.2.le))
    exact mul_le_of_le_one_left (norm_nonneg _) he
  · simp only [brownKer, Set.indicator_of_notMem hz, norm_zero, mul_zero, le_refl]

private theorem measurable_uncurry_brownKer (M : ℝ) (k : ℤ) (j : Bool) :
    Measurable (fun q : ℝ × (ℝ × ℝ) => brownKer M k q.1 j q.2) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {q | (0 < q.2.1 ∧ q.2.1 < q.1) ∧
    q.2.2 ∈ Set.Ico (-(Real.pi * M)) (Real.pi * M)}
  have hs : MeasurableSet S :=
    ((measurableSet_lt measurable_const measurable_snd.fst).inter
      (measurableSet_lt measurable_snd.fst measurable_fst)).inter
      (measurable_snd.snd measurableSet_Ico)
  have heq : (fun q : ℝ × (ℝ × ℝ) => brownKer M k q.1 j q.2) =
      S.indicator (fun q => if j then (starRingEnd ℂ (Periodic.mode M k q.2.2)).im
        else (starRingEnd ℂ (Periodic.mode M k q.2.2)).re) := by
    funext q
    simp only [brownKer, Set.indicator_apply, Set.mem_prod, Set.mem_Ioo, S,
      Set.mem_ofPred_eq, and_assoc]
  rw [heq]
  exact ((continuous_brownProfile M k j).measurable.comp measurable_snd).indicator hs

private theorem cnoise_linear (hW : IsIsonormalPair P W) (a b : ℝ)
    (f₁ f₂ g₁ g₂ : ℝ × ℝ → ℝ) (hf₁ : MemLp f₁ 2 stMeasure)
    (hf₂ : MemLp f₂ 2 stMeasure) (hg₁ : MemLp g₁ 2 stMeasure)
    (hg₂ : MemLp g₂ 2 stMeasure) :
    cnoise W (fun z => a * f₁ z + b * g₁ z) (fun z => a * f₂ z + b * g₂ z) =ᵐ[P]
      fun ω => (a : ℂ) * cnoise W f₁ f₂ ω + (b : ℂ) * cnoise W g₁ g₂ ω := by
  filter_upwards [hW.linear_ae false a b f₁ g₁ hf₁ hg₁,
    hW.linear_ae true a b f₁ g₁ hf₁ hg₁,
    hW.linear_ae false a b f₂ g₂ hf₂ hg₂,
    hW.linear_ae true a b f₂ g₂ hf₂ hg₂] with ω h₁ h₂ h₃ h₄
  apply Complex.ext <;>
    simp only [cnoise, h₁, h₂, h₃, h₄, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
      zero_mul, sub_zero, add_zero] <;> ring

private theorem integral_subtype_interval {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : ℝ) (ht : 0 ≤ t) (f : ℝ → E) :
    (∫ u : Set.Icc (0 : ℝ) t, f u ∂(Measure.comap Subtype.val volume)) =
      ∫ u in (0 : ℝ)..t, f u := by
  rw [integral_subtype_comap measurableSet_Icc f, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le ht]

private theorem brown_time_fubini (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) (l : ℝ) (hl : 0 ≤ l) :
    (fun ω => ∫ u in (0 : ℝ)..t, (Real.exp (-l * (t - u)) : ℂ) *
      brownMode M W k ω u) =ᵐ[P]
      cnoise W (fun z => ∫ u in (0 : ℝ)..t,
        Real.exp (-l * (t - u)) * brownKer M k u false z)
      (fun z => ∫ u in (0 : ℝ)..t,
        Real.exp (-l * (t - u)) * brownKer M k u true z) := by
  let E := Set.Icc (0 : ℝ) t
  let _ : MeasureSpace E := Measure.Subtype.measureSpace
  let _ : IsFiniteMeasure (volume : Measure E) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  let i : E → Set.Ici (0 : ℝ) := fun u => ⟨u.1, u.2.1⟩
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have hc (j : Bool) : Continuous fun u : E =>
      (memLp_brownKer M k u j).toLp (brownKer M k u j) :=
    (continuous_brownKer M hM k j).comp hi
  have hj (j : Bool) : Measurable (fun q : E × (ℝ × ℝ) => brownKer M k q.1 j q.2) :=
    (measurable_uncurry_brownKer M k j).comp
      (measurable_subtype_coe.prodMap measurable_id)
  have hY : Measurable (fun q : E × Ω => brownMode M W k q.2 q.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => (brownMode M W k ω).continuous.comp continuous_subtype_val)
      (fun u => (measurable_brownMode_window (P := P) (W := W) M k u).mono
        (hW.windowSigma_le _) le_rfl)
  have ha : Measurable (fun u : E => Real.exp (-l * (t - u))) := by fun_prop
  have hab : ∃ C, ∀ u : E, |Real.exp (-l * (t - u))| ≤ C := by
    refine ⟨1, fun u => ?_⟩
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl)
      (sub_nonneg.mpr u.2.2))
  have hf := (hW.wienerFubini (volume : Measure E)
    (fun u => brownKer M k u false) (fun u => brownKer M k u true)
    (fun u => memLp_brownKer M k u false) (fun u => memLp_brownKer M k u true)
    (hc false) (hc true) (hj false) (hj true)
    (fun u ω => brownMode M W k ω u) hY (fun u => brownMode_ae_raw hW M hM k u u.2.1)
    (fun u => Real.exp (-l * (t - u))) ha hab).2
  change (fun ω => ∫ u : Set.Icc (0 : ℝ) t,
    (Real.exp (-l * (t - u)) : ℂ) * brownMode M W k ω u
      ∂(Measure.comap Subtype.val volume)) =ᵐ[P]
    cnoise W (fun z => ∫ u : Set.Icc (0 : ℝ) t,
      Real.exp (-l * (t - u)) * brownKer M k u false z
        ∂(Measure.comap Subtype.val volume))
      (fun z => ∫ u : Set.Icc (0 : ℝ) t,
        Real.exp (-l * (t - u)) * brownKer M k u true z
          ∂(Measure.comap Subtype.val volume)) at hf
  have heqC : (fun ω => ∫ u : Set.Icc (0 : ℝ) t,
      (Real.exp (-l * (t - u)) : ℂ) * brownMode M W k ω u
        ∂(Measure.comap Subtype.val volume)) = fun ω =>
      ∫ u in (0 : ℝ)..t, (Real.exp (-l * (t - u)) : ℂ) * brownMode M W k ω u := by
    funext ω
    exact integral_subtype_interval t ht
      (fun u => (Real.exp (-l * (t - u)) : ℂ) * brownMode M W k ω u)
  have heqR (j : Bool) : (fun z => ∫ u : Set.Icc (0 : ℝ) t,
      Real.exp (-l * (t - u)) * brownKer M k u j z
        ∂(Measure.comap Subtype.val volume)) = fun z =>
      ∫ u in (0 : ℝ)..t, Real.exp (-l * (t - u)) * brownKer M k u j z := by
    funext z
    exact integral_subtype_interval t ht
      (fun u => Real.exp (-l * (t - u)) * brownKer M k u j z)
  rw [heqC, heqR false, heqR true] at hf
  exact hf

private theorem memLp_integral_brownKer_time (M : ℝ) (k : ℤ) (t : ℝ) (ht : 0 ≤ t)
    (l : ℝ) (hl : 0 < l) (j : Bool) :
    MemLp (fun z => ∫ u in (0 : ℝ)..t,
      Real.exp (-l * (t - u)) * brownKer M k u j z) 2 stMeasure := by
  have heq : (fun z => ∫ u in (0 : ℝ)..t,
      Real.exp (-l * (t - u)) * brownKer M k u j z) =
      fun z => l⁻¹ * (brownKer M k t j z - dampKer M k t l j z) := by
    funext z
    have hh := integral_brownKer_time M k t ht j l z
    dsimp only [dampKer]
    apply (mul_left_cancel₀ hl.ne')
    rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul, hh]
    ring
  rw [heq]
  exact ((memLp_brownKer M k t j).sub (memLp_dampKer M k t l hl.le j)).const_mul _

private theorem ouMode_ae_noise (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    (fun ω => ouMode M W k ω t) =ᵐ[P]
      fun ω => (Real.sqrt 2 : ℂ) * cnoise W
        (dampKer M k t (jp (k / M) ^ 2) false)
        (dampKer M k t (jp (k / M) ^ 2) true) ω := by
  let l := jp (k / M) ^ 2
  have hl : 0 < l := by
    dsimp only [l, jp]
    rw [Real.sq_sqrt (by positivity)]
    positivity
  let H (j : Bool) : ℝ × ℝ → ℝ := fun z => ∫ u in (0 : ℝ)..t,
    Real.exp (-l * (t - u)) * brownKer M k u j z
  have hm (j : Bool) : MemLp (H j) 2 stMeasure :=
    memLp_integral_brownKer_time M k t ht l hl j
  have hh := cnoise_linear hW 1 (-l) (brownKer M k t false) (brownKer M k t true)
    (H false) (H true) (memLp_brownKer M k t false) (memLp_brownKer M k t true)
    (hm false) (hm true)
  have hker (j : Bool) : (fun z => 1 * brownKer M k t j z + -l * H j z) =
      dampKer M k t l j := by
    funext z
    have hi := integral_brownKer_time M k t ht j l z
    dsimp only [H, dampKer]
    linarith
  rw [hker false, hker true] at hh
  filter_upwards [brownMode_ae_raw hW M hM k t ht,
    brown_time_fubini hW M hM k t ht l hl.le, hh] with ω hb hf hn
  dsimp only [ouMode]
  rw [hb, hf]
  change (Real.sqrt 2 : ℂ) * (cnoise W (brownKer M k t false)
    (brownKer M k t true) ω - (l : ℂ) * cnoise W (H false) (H true) ω) = _
  rw [hn]
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul, sub_eq_add_neg]

private theorem integral_norm_cnoise_sq (hW : IsIsonormalPair P W)
    (f g : ℝ × ℝ → ℝ) (hf : MemLp f 2 stMeasure) (hg : MemLp g 2 stMeasure) :
    ∫ ω, ‖cnoise W f g ω‖ ^ 2 ∂P = 2 * ∫ z, f z ^ 2 + g z ^ 2 ∂stMeasure := by
  apply integral_norm_sq_of_cov
  have hh := (hW.integral_cnoise_mul f g f g hf hg hf hg).1
  simp only [mul_comm (g _) (f _), sub_self, integral_zero, ← sq] at hh
  rw [hh, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1

private theorem integral_mode_norm_sq (M : ℝ) (hM : 0 < M) (k : ℤ) :
    (∫ y in Set.Ico (-(Real.pi * M)) (Real.pi * M), ‖Periodic.mode M k y‖ ^ 2) = 1 := by
  have h := integral_mode_inner M hM k k
  have heq : (fun y => starRingEnd ℂ (Periodic.mode M k y) * Periodic.mode M k y) =
      fun y => ((‖Periodic.mode M k y‖ ^ 2 : ℝ) : ℂ) := by
    funext y
    rw [mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  rw [heq, integral_complex_ofReal] at h
  simp only [ite_true] at h
  exact_mod_cast h

private theorem integral_dampKer_sq (M : ℝ) (hM : 0 < M) (k : ℤ)
    (t : ℝ) (ht : 0 ≤ t) (l : ℝ) :
    (∫ z, dampKer M k t l false z ^ 2 + dampKer M k t l true z ^ 2 ∂stMeasure) =
      ∫ r in (0 : ℝ)..t, Real.exp (-(2 * l) * (t - r)) := by
  let S := Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  have hS : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ico
  have heq : (fun z => dampKer M k t l false z ^ 2 + dampKer M k t l true z ^ 2) =
      S.indicator (fun z => Real.exp (-(2 * l) * (t - z.1)) *
        ‖Periodic.mode M k z.2‖ ^ 2) := by
    funext z
    by_cases hz : z ∈ S
    · simp only [dampKer, brownKer, Set.indicator_apply, hz, S, ite_true,
        Bool.false_eq_true, ite_false, Complex.conj_re, Complex.conj_im,
        Complex.sq_norm, Complex.normSq_apply]
      have he : Real.exp (-(2 * l) * (t - z.1)) = Real.exp (-l * (t - z.1)) ^ 2 := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [he]
      ring
    · simp only [dampKer, brownKer, Set.indicator_apply, hz, S, ite_false, mul_zero,
        zero_pow (by norm_num : 2 ≠ 0), add_zero]
  rw [heq, integral_indicator hS, stMeasure,
    Measure.restrict_restrict_of_subset (show S ⊆ Set.Ioi (0 : ℝ) ×ˢ Set.univ from
      fun z hz => ⟨hz.1.1, Set.mem_univ _⟩)]
  change (∫ z in S, Real.exp (-(2 * l) * (t - z.1)) * ‖Periodic.mode M k z.2‖ ^ 2
    ∂(volume.prod volume)) = _
  rw [setIntegral_prod_mul (fun r => Real.exp (-(2 * l) * (t - r)))
    (fun y => ‖Periodic.mode M k y‖ ^ 2) (Set.Ioo 0 t)
    (Set.Ico (-(Real.pi * M)) (Real.pi * M)), integral_mode_norm_sq M hM k, mul_one,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht]

/-- Prop. S3.9(c): `𝔼|z_n(t)|² = 2(1 - e^{-2λ_n t})/λ_n ↑ 2/λ_n`. -/
theorem IsIsonormalPair.integral_norm_ouMode_sq (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    ∫ ω, ‖ouMode M W k ω t‖ ^ 2 ∂P =
      2 * (1 - Real.exp (-2 * jp (k / M) ^ 2 * t)) / jp (k / M) ^ 2 := by
  let l := jp (k / M) ^ 2
  have hl : 0 < l := by
    dsimp only [l, jp]
    rw [Real.sq_sqrt (by positivity)]
    positivity
  calc
    _ = ∫ ω, 2 * ‖cnoise W (dampKer M k t l false) (dampKer M k t l true) ω‖ ^ 2 ∂P := by
      apply integral_congr_ae
      filter_upwards [ouMode_ae_noise hW M hM k t ht] with ω hω
      rw [hω, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    _ = 4 * ∫ r in (0 : ℝ)..t, Real.exp (-(2 * l) * (t - r)) := by
      rw [integral_const_mul, integral_norm_cnoise_sq hW _ _
        (memLp_dampKer M k t l hl.le false) (memLp_dampKer M k t l hl.le true),
        integral_dampKer_sq M hM k t ht l]
      ring
    _ = 2 * (1 - Real.exp (-2 * jp (k / M) ^ 2 * t)) / jp (k / M) ^ 2 := by
      have he := integral_exp_backwards (2 * l) t 0
      rw [sub_zero] at he
      change 4 * _ = 2 * (1 - Real.exp (-2 * l * t)) / l
      rw [show -2 * l * t = -(2 * l) * t by ring]
      apply (eq_div_iff hl.ne').2
      nlinarith

private theorem measurable_heatKerM_space (M t : ℝ) :
    Measurable (fun q : ℝ × (ℝ × ℝ) => heatKerM M t q.1 q.2) := by
  have hper : Measurable (fun q : ℝ × ℝ × ℝ => perHeat M q.1 q.2.1 q.2.2) := by
    unfold perHeat qKer gaussKer
    apply Measurable.tsum
    intro m
    apply Measurable.mul (by fun_prop)
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst)
      (by fun_prop) measurable_const
  have hs : MeasurableSet {q : ℝ × (ℝ × ℝ) |
      q.2 ∈ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)} :=
    measurable_snd (measurableSet_Ioo.prod measurableSet_Ico)
  have heq : (fun q : ℝ × (ℝ × ℝ) => heatKerM M t q.1 q.2) =
      Set.indicator {q | q.2 ∈ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)}
        (fun q => perHeat M (t - q.2.1) q.1 q.2.2) := by
    funext q
    simp only [heatKerM, Set.indicator_apply, Set.mem_ofPred_eq]
  rw [heq]
  exact (hper.comp ((measurable_const.sub measurable_snd.fst).prodMk
    (measurable_fst.prodMk measurable_snd.snd))).indicator hs

private theorem integral_heat_mode (M : ℝ) (hM : 0 < M) (k : ℤ)
    (v : ℝ) (hv : 0 < v) (y : ℝ) (j : Bool) :
    (∫ x in -(Real.pi * M)..Real.pi * M,
      reIm j (starRingEnd ℂ (Periodic.mode M k x)) * perHeat M v x y) =
      Real.exp (-v * jp (k / M) ^ 2) * reIm j (starRingEnd ℂ (Periodic.mode M k y)) := by
  have hc : Continuous (fun x => perHeat M v x y) :=
    (perHeat_spec M hM).1.continuousOn.comp_continuous
      (show Continuous (fun x : ℝ => (v, x, y)) by fun_prop)
      (fun _ => ⟨hv, Set.mem_univ _⟩)
  have hi : IntervalIntegrable (fun x => (perHeat M v x y : ℂ) *
      starRingEnd ℂ (Periodic.mode M k x)) volume (-(Real.pi * M)) (Real.pi * M) :=
    ((Complex.continuous_ofReal.comp hc).mul (by fun_prop)).intervalIntegrable _ _
  have he : (∫ x in -(Real.pi * M)..Real.pi * M, (perHeat M v x y : ℂ) *
      starRingEnd ℂ (Periodic.mode M k x)) =
      (Real.exp (-v * jp (k / M) ^ 2) : ℂ) *
        starRingEnd ℂ (Periodic.mode M k y) := by
    calc
      _ = ∫ x in -(Real.pi * M)..Real.pi * M, (perHeat M v y x : ℂ) *
          starRingEnd ℂ (Periodic.mode M k x) := by
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        rw [(perHeat_spec M hM).2.2.1 v x y]
      _ = _ := (perHeat_fourier M v y hM hv).1 k
  cases j
  · have hh := congrArg (fun z : ℂ => Complex.reCLM z) he
    rw [← Complex.reCLM.intervalIntegral_comp_comm hi] at hh
    simpa only [reIm, Bool.false_eq_true, ite_false, RCLike.re_to_complex, Complex.reCLM_apply,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_comm] using hh
  · have hh := congrArg (fun z : ℂ => Complex.imCLM z) he
    rw [← Complex.imCLM.intervalIntegral_comp_comm hi] at hh
    simpa only [reIm, ite_true, RCLike.im_to_complex, Complex.imCLM_apply, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, mul_comm] using hh

private theorem spatial_integral_heatKerM (M : ℝ) (hM : 0 < M) (k : ℤ)
    (t : ℝ) (j : Bool) (z : ℝ × ℝ) :
    (∫ x : Set.Icc (-(Real.pi * M)) (Real.pi * M),
      reIm j (starRingEnd ℂ (Periodic.mode M k x)) * heatKerM M t x z
        ∂(Measure.comap Subtype.val volume)) =
      dampKer M k t (jp (k / M) ^ 2) j z := by
  rw [integral_subtype_comap (μ := volume) measurableSet_Icc
    (fun x : ℝ => reIm j (starRingEnd ℂ (Periodic.mode M k x)) * heatKerM M t x z),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos] : -(Real.pi * M) ≤ Real.pi * M)]
  by_cases hz : z ∈ Set.Ioo 0 t ×ˢ Set.Ico (-(Real.pi * M)) (Real.pi * M)
  · have heq : (fun x => reIm j (starRingEnd ℂ (Periodic.mode M k x)) * heatKerM M t x z) =
        fun x => reIm j (starRingEnd ℂ (Periodic.mode M k x)) * perHeat M (t - z.1) x z.2 := by
      funext x
      rw [heatKerM, Set.indicator_of_mem hz]
    rw [heq, integral_heat_mode M hM k (t - z.1) (sub_pos.mpr hz.1.2)]
    simp only [dampKer, brownKer, Set.indicator_of_mem hz, reIm]
    congr 1
    congr 1
    ring
  · have heq : (fun x => reIm j (starRingEnd ℂ (Periodic.mode M k x)) * heatKerM M t x z) = 0 := by
      funext x
      simp only [heatKerM, Set.indicator_of_notMem hz, mul_zero, Pi.zero_apply]
    rw [heq]
    simp only [dampKer, brownKer, Set.indicator_of_notMem hz, mul_zero]
    change (∫ _ in -(Real.pi * M)..Real.pi * M, (0 : ℝ)) = 0
    exact intervalIntegral.integral_zero

private theorem spatial_fubini (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) (j : Bool) :
    (fun ω => ∫ x : Set.Icc (-(Real.pi * M)) (Real.pi * M),
      (reIm j (starRingEnd ℂ (Periodic.mode M k x)) : ℂ) *
        ((Real.sqrt 2 : ℂ)⁻¹ * linearObject M W ω (t, x))
          ∂(Measure.comap Subtype.val volume)) =ᵐ[P]
      cnoise W (dampKer M k t (jp (k / M) ^ 2) j) 0 := by
  let E := Set.Icc (-(Real.pi * M)) (Real.pi * M)
  let _ : MeasureSpace E := Measure.Subtype.measureSpace
  let _ : IsFiniteMeasure (volume : Measure E) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  let Y (x : E) (ω : Ω) := (Real.sqrt 2 : ℂ)⁻¹ * linearObject M W ω (t, x)
  have hm : Measurable (linearObject M W) :=
    (hW.measurable_linearObject M hM).1.mono (hW.windowSigma_le _) le_rfl
  have hY : Measurable (Function.uncurry Y) :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => continuous_const.mul ((linearObject M W ω).continuous.comp (by fun_prop)))
      (fun x => measurable_const.mul ((continuous_eval_const (t, (x : ℝ))).measurable.comp hm))
  have hYe (x : E) : Y x =ᵐ[P] cnoise W (heatKerM M t x) 0 := by
    filter_upwards [hW.linearObject_ae_eq M hM (t, x),
      hW.rnoise_ae_eq_cnoise (heatKerM M t x) (memLp_heatKerM M t x hM)] with ω hω hr
    dsimp only [Y]
    rw [hω, max_eq_left ht, hr, ← mul_assoc, inv_mul_cancel₀ (by
      exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'), one_mul]
  have hc : Continuous fun x : E =>
      (memLp_heatKerM M t x hM).toLp (heatKerM M t x) :=
    (continuous_heatKerM M hM).comp
      (show Continuous (fun x : E => (t, (x : ℝ))) by fun_prop)
  have hz : Continuous fun _ : E => (MemLp.zero : MemLp (0 : ℝ × ℝ → ℝ) 2 stMeasure).toLp 0 :=
    continuous_const
  have hj : Measurable (fun q : E × (ℝ × ℝ) => heatKerM M t q.1 q.2) := by
    have hmapp : Measurable (fun q : E × (ℝ × ℝ) => ((q.1 : ℝ), q.2)) :=
      measurable_fst.subtype_val.prodMk measurable_snd
    simpa only [Function.comp_def] using (measurable_heatKerM_space M t).comp hmapp
  have ha : Measurable (fun x : E => reIm j (starRingEnd ℂ (Periodic.mode M k x))) := by
    cases j <;> dsimp only [reIm] <;> fun_prop
  have hab : ∃ C, ∀ x : E, |reIm j (starRingEnd ℂ (Periodic.mode M k x))| ≤ C := by
    refine ⟨‖Periodic.modeB M k‖, fun x => ?_⟩
    exact brownProfile_norm_le M k j (0, x)
  have hf := (hW.wienerFubini (volume : Measure E) (fun x => heatKerM M t x)
    (fun _ => 0) (fun x => memLp_heatKerM M t x hM) (fun _ => MemLp.zero)
    hc hz hj measurable_const Y hY hYe
    (fun x => reIm j (starRingEnd ℂ (Periodic.mode M k x))) ha hab).2
  change (fun ω => ∫ x : E, (reIm j (starRingEnd ℂ (Periodic.mode M k x)) : ℂ) *
      ((Real.sqrt 2 : ℂ)⁻¹ * linearObject M W ω (t, x))
        ∂(Measure.comap Subtype.val volume)) =ᵐ[P]
    cnoise W (fun z => ∫ x : E, reIm j (starRingEnd ℂ (Periodic.mode M k x)) *
      heatKerM M t x z ∂(Measure.comap Subtype.val volume))
      (fun z => ∫ x : E, reIm j (starRingEnd ℂ (Periodic.mode M k x)) *
        (0 : ℝ) ∂(Measure.comap Subtype.val volume)) at hf
  have heq : (fun z => ∫ x : E, reIm j (starRingEnd ℂ (Periodic.mode M k x)) *
      heatKerM M t x z ∂(Measure.comap Subtype.val volume)) =
      dampKer M k t (jp (k / M) ^ 2) j := by
    funext z
    exact spatial_integral_heatKerM M hM k t j z
  simpa only [heq, mul_zero, integral_zero, Pi.zero_def] using hf

private theorem coeff_centered (M : ℝ) (hM : 0 < M) (k : ℤ)
    (f : ℝ → ℂ) (hf : Function.Periodic f (2 * Real.pi * M)) :
    Periodic.coeff M k f =
      ∫ x : Set.Icc (-(Real.pi * M)) (Real.pi * M),
        f x * starRingEnd ℂ (Periodic.mode M k x) ∂(Measure.comap Subtype.val volume) := by
  rw [integral_subtype_comap (μ := volume) measurableSet_Icc
    (fun x : ℝ => f x * starRingEnd ℂ (Periodic.mode M k x)),
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by nlinarith [Real.pi_pos] : -(Real.pi * M) ≤ Real.pi * M)]
  have hp : Function.Periodic (fun x => f x * starRingEnd ℂ (Periodic.mode M k x))
      (2 * Real.pi * M) := by
    intro x
    dsimp only
    rw [hf x, Periodic.periodic_mode M hM k x]
  have he : -(Real.pi * M) + 2 * Real.pi * M = Real.pi * M := by ring
  change (∫ x in (0 : ℝ)..2 * Real.pi * M, f x * starRingEnd ℂ (Periodic.mode M k x)) = _
  simpa only [he, zero_add] using (hp.intervalIntegral_add_eq (-(Real.pi * M)) 0).symm

private theorem coeff_linearObject_ae_noise (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M)
    (k : ℤ) (t : ℝ) (ht : 0 ≤ t) :
    (fun ω => Periodic.coeff M k (fun x => linearObject M W ω (t, x))) =ᵐ[P]
      fun ω => (Real.sqrt 2 : ℂ) * cnoise W
        (dampKer M k t (jp (k / M) ^ 2) false)
        (dampKer M k t (jp (k / M) ^ 2) true) ω := by
  filter_upwards [spatial_fubini hW M hM k t ht false,
    spatial_fubini hW M hM k t ht true, noise_zero_ae hW false,
    noise_zero_ae hW true] with ω hf hg hz₀ hz₁
  let E := Set.Icc (-(Real.pi * M)) (Real.pi * M)
  let _ : MeasureSpace E := Measure.Subtype.measureSpace
  let _ : IsFiniteMeasure (volume : Measure E) := ⟨by
    rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
    exact isCompact_Icc.measure_lt_top⟩
  let m : Measure E := Measure.comap Subtype.val volume
  let F (x : E) := linearObject M W ω (t, x)
  let A (x : E) := starRingEnd ℂ (Periodic.mode M k x)
  let c : ℂ := (Real.sqrt 2 : ℂ)⁻¹
  have hF : Continuous F := (linearObject M W ω).continuous.comp (by fun_prop)
  have hA : Continuous A := by fun_prop
  have hI₁ : Integrable (fun x : E => ((A x).re : ℂ) * (c * F x)) m := by
    exact ((Complex.continuous_ofReal.comp (Complex.continuous_re.comp hA)).mul
      (continuous_const.mul hF)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hI₂ : Integrable (fun x : E => ((A x).im : ℂ) * (c * F x)) m := by
    exact ((Complex.continuous_ofReal.comp (Complex.continuous_im.comp hA)).mul
      (continuous_const.mul hF)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hsum : c * (∫ x : E, F x * A x ∂m) =
      (∫ x : E, ((A x).re : ℂ) * (c * F x) ∂m) +
        Complex.I * ∫ x : E, ((A x).im : ℂ) * (c * F x) ∂m := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hI₁ (hI₂.const_mul _)]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    dsimp only
    calc
      _ = c * (F x * (((A x).re : ℂ) + ((A x).im : ℂ) * Complex.I)) :=
        congrArg (fun z : ℂ => c * (F x * z)) (Complex.re_add_im (A x)).symm
      _ = _ := by ring
  change (∫ x : E, ((A x).re : ℂ) * (c * F x) ∂m) = _ at hf
  change (∫ x : E, ((A x).im : ℂ) * (c * F x) ∂m) = _ at hg
  rw [hf, hg] at hsum
  have hnoise : cnoise W (dampKer M k t (jp (k / M) ^ 2) false) 0 ω +
      Complex.I * cnoise W (dampKer M k t (jp (k / M) ^ 2) true) 0 ω =
      cnoise W (dampKer M k t (jp (k / M) ^ 2) false)
        (dampKer M k t (jp (k / M) ^ 2) true) ω := by
    apply Complex.ext <;>
      simp only [cnoise, hz₀, hz₁, Pi.zero_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul,
        one_mul, add_zero, zero_add, sub_eq_add_neg, neg_zero]
  rw [hnoise] at hsum
  rw [coeff_centered M hM k (fun x => linearObject M W ω (t, x))
    (by intro x; exact (linearObject_mem_linSpace M W ω).2.1 t x)]
  change (∫ x : E, F x * A x ∂m) = _
  have he := congrArg (fun z : ℂ => (Real.sqrt 2 : ℂ) * z) hsum
  dsimp only [c] at he
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [← mul_assoc, mul_inv_cancel₀ hsqrt, one_mul] at he
  exact he

omit [MeasurableSpace Ω] in
private theorem continuous_ouMode (M : ℝ) (k : ℤ) (ω : Ω) :
    Continuous (ouMode M W k ω) := by
  have hi : Continuous (fun t : ℝ => ∫ u in (0 : ℝ)..t,
      (Real.exp (-(jp (k / M) ^ 2) * (t - u)) : ℂ) * brownMode M W k ω u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by fun_prop) continuous_id
  exact continuous_const.mul ((brownMode M W k ω).continuous.sub (continuous_const.mul hi))

omit [MeasurableSpace Ω] in
private theorem continuous_coeff_linearObject (M : ℝ) (k : ℤ) (ω : Ω) :
    Continuous (fun t => Periodic.coeff M k (fun x => linearObject M W ω (t, x))) := by
  unfold Periodic.coeff
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (by fun_prop) 0 (2 * Real.pi * M)

/-- Prop. S3.9(b) ([R3]): almost surely, for all `t ≥ 0` and `k`, the Fourier coefficients of
`z(t)` are the OU modes. -/
theorem IsIsonormalPair.coeff_linearObject (hW : IsIsonormalPair P W) (M : ℝ) (hM : 0 < M) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ∀ k : ℤ,
      Periodic.coeff M k (fun x ↦ linearObject M W ω (t, x)) = ouMode M W k ω t := by
  let _ : Countable dyadicTime := dyadicTime_countable.to_subtype
  have hd : ∀ᵐ ω ∂P, ∀ d : dyadicTime, ∀ k : ℤ,
      Periodic.coeff M k (fun x => linearObject M W ω (d, x)) = ouMode M W k ω d := by
    apply ae_all_iff.mpr
    intro d
    apply ae_all_iff.mpr
    intro k
    exact (coeff_linearObject_ae_noise hW M hM k d d.2.1).trans
      (ouMode_ae_noise hW M hM k d d.2.1).symm
  filter_upwards [hd] with ω hω
  intro t ht k
  have heq := denseRange_dyadicHalf.equalizer
    ((continuous_coeff_linearObject (W := W) M k ω).comp continuous_subtype_val)
    ((continuous_ouMode (W := W) M k ω).comp continuous_subtype_val)
    (by funext d; exact hω d k)
  exact congrFun heq (⟨t, ht⟩ : Set.Ici (0 : ℝ))

end OUModes

end InfiniteVolume.Stochastic
