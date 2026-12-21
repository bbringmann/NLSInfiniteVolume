module

public import InfiniteVolume.Periodic.Fourier
public import InfiniteVolume.Periodic.Sobolev

import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The periodic space `Y(I)`

The explicit-representative predicate and norm of Definition 3.4, with uniqueness, linearity,
restriction, gluing, completeness, and patching on arbitrary intervals. Bundled `Lp` spaces
appear only locally in the completeness proof.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- Definition 3.4 with an explicit `C`-representative: `w` is a `C`-representative of `u` on
`I` (`u ∈ C(I; H^σ)`, `w ∈ L⁸(I; C(𝕋_L))` Bochner, `w(t) = u(t)` in `L²` for a.e. `t ∈ I`,
compared through the Fourier coefficients). -/
def IsYRep (L : ℝ) (I : Set ℝ) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ) : Prop :=
  ContinuousOn u I ∧ (∀ t, Function.Periodic (w t) (2 * Real.pi * L)) ∧
    AEStronglyMeasurable w (volume.restrict I) ∧ eLpNorm w 8 (volume.restrict I) < ⊤ ∧
    ∀ᵐ t ∂(volume.restrict I), ∀ k : ℤ, coeff L k (w t) = hcoeff L (u t) k

/-- `‖u‖_{Y(I)} = sup_{t ∈ I} ‖u(t)‖_{H^σ} + ‖ũ‖_{L⁸(I; C(𝕋_L))}` (Definition 3.4). -/
noncomputable def yNorm (I : Set ℝ) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ) : ℝ≥0∞ :=
  (⨆ t ∈ I, ‖u t‖ₑ) + eLpNorm w 8 (volume.restrict I)

end InfiniteVolume.Periodic

end

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace InfiniteVolume.Periodic

/-- The continuous representative is determined almost everywhere by its coefficients. -/
theorem IsYRep.ae_eq {L : ℝ} (hL : 0 < L) {I : Set ℝ} {u : ℝ → Hsig}
    {w w' : ℝ → ℝ →ᵇ ℂ} (hw : IsYRep L I u w) (hw' : IsYRep L I u w') :
    w =ᵐ[volume.restrict I] w' := by
  filter_upwards [hw.2.2.2.2, hw'.2.2.2.2] with t ht ht'
  apply DFunLike.coe_injective
  exact eq_of_coeff_eq L hL _ _ (w t).continuous (w' t).continuous
    (hw.2.1 t) (hw'.2.1 t) (fun k ↦ (ht k).trans (ht' k).symm)

/-- A continuous path into bounded continuous functions supplies a representative. -/
theorem isYRep_of_continuousOn (L a b : ℝ) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ)
    (hu : ContinuousOn u (Set.Icc a b)) (hw : ContinuousOn w (Set.Icc a b))
    (hper : ∀ t, Function.Periodic (w t) (2 * Real.pi * L))
    (hcomp : ∀ t ∈ Set.Icc a b, ∀ k, coeff L k (w t) = hcoeff L (u t) k) :
    IsYRep L (Set.Icc a b) u w := by
  have hm : AEStronglyMeasurable w (volume.restrict (Set.Icc a b)) :=
    hw.aestronglyMeasurable_of_isCompact isCompact_Icc measurableSet_Icc
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hw
  have hlp : MemLp w 8 (volume.restrict (Set.Icc a b)) :=
    MemLp.of_bound hm B ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hB t ht)
  exact ⟨hu, hper, hm, hlp, (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hcomp t ht⟩

/-- A degenerate time interval contributes no integral term. -/
theorem yNorm_Icc_self (a : ℝ) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ) :
    yNorm (Set.Icc a a) u w = ‖u a‖ₑ := by
  simp only [yNorm, Set.Icc_self, Measure.restrict_singleton, measure_singleton,
    zero_smul, eLpNorm_measure_zero, add_zero, Set.mem_singleton_iff, iSup_iSup_eq_left]

theorem isYRep_Icc_self (L a : ℝ) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ)
    (hper : ∀ t, Function.Periodic (w t) (2 * Real.pi * L)) :
    IsYRep L (Set.Icc a a) u w := by
  refine ⟨?_, hper, ?_, ?_, ?_⟩
  · simp only [Set.Icc_self, continuousOn_singleton]
  all_goals simp only [Set.Icc_self, Measure.restrict_singleton, measure_singleton,
    zero_smul, aestronglyMeasurable_zero_measure, eLpNorm_measure_zero, ENNReal.zero_lt_top,
    ae_zero, Filter.eventually_bot]

/-- Restriction preserves the same representative. -/
theorem IsYRep.mono {L : ℝ} {I J : Set ℝ} {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (hu : IsYRep L I u w) (hJI : J ⊆ I) : IsYRep L J u w := by
  have hm := Measure.restrict_mono_set volume hJI
  exact ⟨hu.1.mono hJI, hu.2.1, hu.2.2.1.mono_measure hm,
    (eLpNorm_mono_measure w hm).trans_lt hu.2.2.2.1, ae_mono hm hu.2.2.2.2⟩

theorem yNorm_mono {I J : Set ℝ} (hJI : J ⊆ I) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ) :
    yNorm J u w ≤ yNorm I u w := by
  apply add_le_add
  · exact iSup_le fun t ↦ iSup_le fun ht ↦ le_iSup_of_le t (le_iSup_of_le (hJI ht) le_rfl)
  · exact eLpNorm_mono_measure w (Measure.restrict_mono_set volume hJI)

/-- Path congruence on the time interval. -/
theorem IsYRep.congr {L a b : ℝ} {u u' : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (hu : IsYRep L (Set.Icc a b) u w) (h : Set.EqOn u u' (Set.Icc a b)) :
    IsYRep L (Set.Icc a b) u' w := by
  refine ⟨hu.1.congr h.symm, hu.2.1, hu.2.2.1, hu.2.2.2.1, ?_⟩
  filter_upwards [hu.2.2.2.2, ae_restrict_mem measurableSet_Icc] with t ht hmem
  simpa only [h hmem] using ht

theorem yNorm_congr {I : Set ℝ} {u u' : ℝ → Hsig} (h : Set.EqOn u u' I)
    (w : ℝ → ℝ →ᵇ ℂ) : yNorm I u w = yNorm I u' w := by
  unfold yNorm
  congr 1
  apply iSup_congr
  intro t
  exact iSup_congr fun ht ↦ congrArg (fun z : Hsig ↦ ‖z‖ₑ) (h ht)

/-- Almost-everywhere congruence in the representative. -/
theorem IsYRep.congr_ae {L a b : ℝ} {u : ℝ → Hsig} {w w' : ℝ → ℝ →ᵇ ℂ}
    (hw : IsYRep L (Set.Icc a b) u w) (h : w =ᵐ[volume.restrict (Set.Icc a b)] w')
    (hper : ∀ t, Function.Periodic (w' t) (2 * Real.pi * L)) :
    IsYRep L (Set.Icc a b) u w' := by
  refine ⟨hw.1, hper, hw.2.2.1.congr h, ?_, ?_⟩
  · rw [← eLpNorm_congr_ae h]
    exact hw.2.2.2.1
  · filter_upwards [hw.2.2.2.2, h] with t ht heq
    rwa [← heq]

private theorem hcoeff_add_aux (L : ℝ) (f g : Hsig) (k : ℤ) :
    hcoeff L (f + g) k = hcoeff L f k + hcoeff L g k := by
  simp only [hcoeff, lp.coeFn_add, Pi.add_apply, mul_add]

private theorem hcoeff_smul_aux (L : ℝ) (c : ℂ) (f : Hsig) (k : ℤ) :
    hcoeff L (c • f) k = c * hcoeff L f k := by
  simp only [hcoeff, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- Addition of compatible representative pairs. -/
theorem IsYRep.add {L : ℝ} {I : Set ℝ} {u v : ℝ → Hsig} {w w' : ℝ → ℝ →ᵇ ℂ}
    (hu : IsYRep L I u w) (hv : IsYRep L I v w') : IsYRep L I (u + v) (w + w') := by
  have hm := (show MemLp w 8 (volume.restrict I) from hu.2.2.2.1).add
    (show MemLp w' 8 (volume.restrict I) from hv.2.2.2.1)
  refine ⟨hu.1.add hv.1, fun t ↦ (hu.2.1 t).add (hv.2.1 t), hm.aestronglyMeasurable, hm, ?_⟩
  filter_upwards [hu.2.2.2.2, hv.2.2.2.2] with t ht ht'
  intro k
  change coeff L k ((w + w') t) = hcoeff L (u t + v t) k
  rw [hcoeff_add_aux]
  have heq : ((w + w') t : ℝ → ℂ) = (w t : ℝ → ℂ) + w' t := rfl
  rw [heq, coeff_add L k _ _ (w t).continuous (w' t).continuous, ht k, ht' k]

/-- Scalar multiplication of compatible representative pairs. -/
theorem IsYRep.const_smul {L : ℝ} {I : Set ℝ} {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (hu : IsYRep L I u w) (c : ℂ) : IsYRep L I (c • u) (c • w) := by
  have hm := (show MemLp w 8 (volume.restrict I) from hu.2.2.2.1).const_smul c
  refine ⟨hu.1.const_smul c, ?_, hm.aestronglyMeasurable, hm, ?_⟩
  · intro t x
    change c • w t (x + 2 * Real.pi * L) = c • w t x
    rw [hu.2.1 t x]
  · filter_upwards [hu.2.2.2.2] with t ht
    intro k
    change coeff L k ((c • w) t) = hcoeff L (c • u t) k
    rw [hcoeff_smul_aux]
    have heq : ((c • w) t : ℝ → ℂ) = c • (w t : ℝ → ℂ) := rfl
    rw [heq, coeff_const_smul, ht k]

theorem IsYRep.sub {L : ℝ} {I : Set ℝ} {u v : ℝ → Hsig} {w w' : ℝ → ℝ →ᵇ ℂ}
    (hu : IsYRep L I u w) (hv : IsYRep L I v w') : IsYRep L I (u - v) (w - w') := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hu.add (hv.const_smul (-1))

theorem yNorm_add_le {L : ℝ} {I : Set ℝ} {u v : ℝ → Hsig} {w w' : ℝ → ℝ →ᵇ ℂ}
    (hu : IsYRep L I u w) (hv : IsYRep L I v w') :
    yNorm I (u + v) (w + w') ≤ yNorm I u w + yNorm I v w' := by
  have hnorm : (⨆ t ∈ I, ‖(u + v) t‖ₑ) ≤ (⨆ t ∈ I, ‖u t‖ₑ) + ⨆ t ∈ I, ‖v t‖ₑ := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    exact (enorm_add_le _ _).trans (add_le_add
      (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
      (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))
  have hlp : eLpNorm (w + w') 8 (volume.restrict I) ≤
      eLpNorm w 8 (volume.restrict I) + eLpNorm w' 8 (volume.restrict I) :=
    eLpNorm_add_le (by norm_num)
  have _hmeas := hu.2.2.1.add hv.2.2.1
  exact (add_le_add hnorm hlp).trans_eq (by unfold yNorm; ac_rfl)

private theorem continuous_hcoeff_aux (L : ℝ) (k : ℤ) :
    Continuous (fun f : Hsig ↦ hcoeff L f k) := by
  change Continuous (fun f : Hsig ↦ _ * f k)
  exact continuous_const.mul (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).continuous

/-- Finite Fourier support gives a continuous trigonometric representative. -/
theorem isYRep_finiteModes (L : ℝ) (hL : 0 < L) (a b : ℝ) (S : Finset ℤ) (u : ℝ → Hsig)
    (hu : ContinuousOn u (Set.Icc a b))
    (hS : ∀ t ∈ Set.Icc a b, ∀ k ∉ S, hcoeff L (u t) k = 0) :
    IsYRep L (Set.Icc a b) u fun t ↦ synthB L S (hcoeff L (u t)) := by
  apply isYRep_of_continuousOn L a b u _ hu
  · unfold synthB
    apply continuousOn_finsetSum S
    intro k _
    exact ((continuous_hcoeff_aux L k).comp_continuousOn hu).smul continuousOn_const
  · exact fun t ↦ periodic_synthB L hL S _
  · intro t ht k
    rw [coeff_synthB L hL]
    split_ifs with hk
    · rfl
    · exact (hS t ht k hk).symm

/-- Representatives on two compact intervals can be glued without changing the path. -/
theorem IsYRep.union {L a₁ b₁ a₂ b₂ : ℝ} {u : ℝ → Hsig} {w₁ w₂ : ℝ → ℝ →ᵇ ℂ}
    (h₁ : IsYRep L (Set.Icc a₁ b₁) u w₁) (h₂ : IsYRep L (Set.Icc a₂ b₂) u w₂)
    (hne : (Set.Icc a₁ b₁ ∩ Set.Icc a₂ b₂).Nonempty) :
    ∃ w, IsYRep L (Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂) u w ∧
      yNorm (Set.Icc a₁ b₁ ∪ Set.Icc a₂ b₂) u w ≤
        yNorm (Set.Icc a₁ b₁) u w₁ + yNorm (Set.Icc a₂ b₂) u w₂ := by
  classical
  obtain ⟨t₀, ht₀⟩ := hne
  let I := Set.Icc a₁ b₁
  let J := Set.Icc a₂ b₂
  let w := I.indicator w₁ + (J \ I).indicator w₂
  have hI : MeasurableSet I := measurableSet_Icc
  have hJ : MeasurableSet J := measurableSet_Icc
  have hdiff : MeasurableSet (J \ I) := hJ.diff hI
  have hm₁ : MemLp (I.indicator w₁) 8 volume :=
    (memLp_indicator_iff_restrict hI.nullMeasurableSet).mpr h₁.2.2.2.1
  have hm₂ : MemLp ((J \ I).indicator w₂) 8 volume :=
    (memLp_indicator_iff_restrict hdiff.nullMeasurableSet).mpr
      ((eLpNorm_mono_measure w₂ (Measure.restrict_mono_set volume Set.sdiff_subset)).trans_lt
        h₂.2.2.2.1)
  have hm : MemLp w 8 volume := hm₁.add hm₂
  have hlp : eLpNorm w 8 (volume.restrict (I ∪ J)) ≤
      eLpNorm w₁ 8 (volume.restrict I) + eLpNorm w₂ 8 (volume.restrict J) := by
    apply (eLpNorm_mono_measure w Measure.restrict_le_self).trans
    apply (eLpNorm_add_le (by norm_num)).trans
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hI.nullMeasurableSet,
      eLpNorm_indicator_eq_eLpNorm_restrict hdiff.nullMeasurableSet]
    exact add_le_add le_rfl
      (eLpNorm_mono_measure w₂ (Measure.restrict_mono_set volume Set.sdiff_subset))
  have hrep : IsYRep L (I ∪ J) u w := by
    refine ⟨h₁.1.union_of_isClosed h₂.1 isClosed_Icc isClosed_Icc, ?_,
      hm.aestronglyMeasurable.restrict, hlp.trans_lt (ENNReal.add_lt_top.mpr
        ⟨h₁.2.2.2.1, h₂.2.2.2.1⟩), ?_⟩
    · intro t
      by_cases htI : t ∈ I
      · simpa only [w, Pi.add_apply, Set.indicator_of_mem htI,
          Set.indicator_of_notMem (show t ∉ J \ I from fun h ↦ h.2 htI), add_zero]
          using h₁.2.1 t
      · by_cases htJ : t ∈ J
        · simpa only [w, Pi.add_apply, Set.indicator_of_notMem htI,
            Set.indicator_of_mem (show t ∈ J \ I from ⟨htJ, htI⟩), zero_add]
            using h₂.2.1 t
        · change Function.Periodic (fun x ↦ (w t) x) _
          have hz : w t = 0 := by
            simp only [w, Pi.add_apply, Set.indicator_of_notMem htI,
              Set.indicator_of_notMem (show t ∉ J \ I from fun h ↦ htJ h.1), add_zero]
          rw [hz]
          exact fun x ↦ rfl
    · rw [ae_restrict_iff' (hI.union hJ)]
      filter_upwards [(ae_restrict_iff' hI).mp h₁.2.2.2.2,
        (ae_restrict_iff' hJ).mp h₂.2.2.2.2] with t ht₁ ht₂
      intro ht
      by_cases htI : t ∈ I
      · simpa only [w, Pi.add_apply, Set.indicator_of_mem htI,
          Set.indicator_of_notMem (show t ∉ J \ I from fun h ↦ h.2 htI), add_zero]
          using ht₁ htI
      · have htJ : t ∈ J := ht.resolve_left htI
        simpa only [w, Pi.add_apply, Set.indicator_of_notMem htI,
          Set.indicator_of_mem (show t ∈ J \ I from ⟨htJ, htI⟩), zero_add] using ht₂ htJ
  refine ⟨w, hrep, ?_⟩
  have hsup : (⨆ t ∈ I ∪ J, ‖u t‖ₑ) ≤ (⨆ t ∈ I, ‖u t‖ₑ) + ⨆ t ∈ J, ‖u t‖ₑ := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    rcases ht with ht | ht
    · exact le_add_right (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
    · exact le_add_left (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
  have hbound := add_le_add hsup hlp
  exact hbound.trans_eq (by unfold yNorm; ac_rfl)

private theorem continuous_coeff_bounded_aux (L : ℝ) (k : ℤ) :
    Continuous (fun f : ℝ →ᵇ ℂ ↦ coeff L k f) := by
  have hc : Continuous (fun f : ℝ →ᵇ ℂ ↦ f.toContinuousMap) :=
    ContinuousMap.continuous_of_continuous_uncurry _ continuous_eval
  exact (continuous_coeff L k).comp hc

/-- Completeness of compatible pairs, expressed without an exported bundled `Lp` carrier. -/
theorem exists_isYRep_limit {L a b : ℝ} (u : ℕ → ℝ → Hsig) (w : ℕ → ℝ → ℝ →ᵇ ℂ)
    (hrep : ∀ m, IsYRep L (Set.Icc a b) (u m) (w m))
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℕ, ∀ m n, M ≤ m → M ≤ n →
      yNorm (Set.Icc a b) (u m - u n) (w m - w n) < ε) :
    ∃ u' w', IsYRep L (Set.Icc a b) u' w' ∧
      Tendsto (fun m ↦ yNorm (Set.Icc a b) (u m - u') (w m - w')) atTop (𝓝 0) := by
  classical
  have : Fact ((1 : ℝ≥0∞) ≤ 8) := ⟨by norm_num⟩
  let I := Set.Icc a b
  let μ := volume.restrict I
  let U : ℕ → C(I, Hsig) := fun m ↦
    ⟨fun t ↦ u m t, continuousOn_iff_continuous_domRestrict.mp (hrep m).1⟩
  have hm (m : ℕ) : MemLp (w m) 8 μ := (hrep m).2.2.2.1
  let W : ℕ → Lp (ℝ →ᵇ ℂ) 8 μ := fun m ↦ (hm m).toLp (w m)
  have hUdist (m n : ℕ) : edist (U m) (U n) = ⨆ t ∈ I, ‖(u m - u n) t‖ₑ := by
    rw [edist_eq_enorm_sub, ContinuousMap.enorm_eq_iSup_enorm]
    exact iSup_subtype'' I (fun t ↦ ‖u m t - u n t‖ₑ)
  have hWdist (m n : ℕ) : edist (W m) (W n) = eLpNorm (w m - w n) 8 μ :=
    Lp.edist_toLp_toLp (w m) (w n) (hm m) (hm n)
  have hU : CauchySeq U := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := hcauchy ε hε
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    rw [hUdist]
    exact (le_add_right le_rfl).trans_lt (hM m n hm hn)
  have hW : CauchySeq W := by
    apply EMetric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨M, hM⟩ := hcauchy ε hε
    refine ⟨M, fun m hm n hn ↦ ?_⟩
    rw [hWdist]
    exact (le_add_left le_rfl).trans_lt (hM m n hm hn)
  obtain ⟨U', hU'⟩ := cauchySeq_tendsto_of_complete hU
  obtain ⟨W', hW'⟩ := cauchySeq_tendsto_of_complete hW
  let u' : ℝ → Hsig := fun t ↦ if ht : t ∈ I then U' ⟨t, ht⟩ else 0
  have hu' (t : I) : u' t = U' t := dite_eq_left t.2
  have huc : ContinuousOn u' I := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact U'.continuous.congr (fun t ↦ (hu' t).symm)
  have hulim (t : ℝ) (ht : t ∈ I) : Tendsto (fun m ↦ u m t) atTop (𝓝 (u' t)) := by
    have hh := ((continuous_eval_const (⟨t, ht⟩ : I)).tendsto U').comp hU'
    change Tendsto (fun m ↦ u m t) atTop (𝓝 (U' ⟨t, ht⟩)) at hh
    simpa only [u', dite_eq_left ht] using hh
  obtain ⟨ns, hns, hnsconv⟩ := (tendstoInMeasure_of_tendsto_Lp hW').exists_seq_tendsto_ae
  have hwm : ∀ᵐ t ∂μ, ∀ m, W m t = w m t :=
    ae_all_iff.mpr fun m ↦ (hm m).coeFn_toLp
  have hconv : ∀ᵐ t ∂μ, Tendsto (fun m ↦ w (ns m) t) atTop (𝓝 (W' t)) := by
    filter_upwards [hnsconv, hwm] with t ht heq
    simpa only [heq] using ht
  let w' : ℝ → ℝ →ᵇ ℂ := fun t ↦
    if Function.Periodic (W' t) (2 * Real.pi * L) then W' t else 0
  have hper (t : ℝ) : Function.Periodic (w' t) (2 * Real.pi * L) := by
    dsimp only [w']
    split_ifs with h
    · exact h
    · exact fun x ↦ rfl
  have hw'eq : w' =ᵐ[μ] W' := by
    filter_upwards [hconv] with t ht
    have hp : Function.Periodic (W' t) (2 * Real.pi * L) := by
      intro x
      have hx := ((continuous_eval_const x).tendsto (W' t)).comp ht
      have hy := ((continuous_eval_const (x + 2 * Real.pi * L)).tendsto (W' t)).comp ht
      have heq : (fun m ↦ w (ns m) t (x + 2 * Real.pi * L)) =
          fun m ↦ w (ns m) t x := funext fun m ↦ (hrep (ns m)).2.1 t x
      change Tendsto (fun m ↦ w (ns m) t (x + 2 * Real.pi * L)) atTop
        (𝓝 (W' t (x + 2 * Real.pi * L))) at hy
      rw [heq] at hy
      exact tendsto_nhds_unique hy hx
    exact ite_eq_left hp
  have hmem : MemLp w' 8 μ := (Lp.memLp W').ae_eq hw'eq.symm
  have hcompat : ∀ᵐ t ∂μ, ∀ k, coeff L k (w' t) = hcoeff L (u' t) k := by
    filter_upwards [hconv, hw'eq, ae_all_iff.mpr (fun m ↦ (hrep m).2.2.2.2),
      ae_restrict_mem measurableSet_Icc] with t ht heq hcoeffs hmem
    intro k
    have hc := ((continuous_coeff_bounded_aux L k).tendsto (W' t)).comp ht
    have hh := ((continuous_hcoeff_aux L k).tendsto (u' t)).comp
      ((hulim t hmem).comp hns.tendsto_atTop)
    have he : (fun m ↦ coeff L k (w (ns m) t)) =
        fun m ↦ hcoeff L (u (ns m) t) k := funext fun m ↦ hcoeffs (ns m) k
    change Tendsto (fun m ↦ coeff L k (w (ns m) t)) atTop (𝓝 (coeff L k (W' t))) at hc
    rw [he] at hc
    rw [heq]
    exact tendsto_nhds_unique hc hh
  refine ⟨u', w', ⟨huc, hper, hmem.aestronglyMeasurable, hmem, hcompat⟩, ?_⟩
  have hsup : Tendsto (fun m ↦ ⨆ t ∈ I, ‖(u m - u') t‖ₑ) atTop (𝓝 0) := by
    have he (m : ℕ) : (⨆ t ∈ I, ‖(u m - u') t‖ₑ) = edist (U m) U' := by
      rw [edist_eq_enorm_sub, ContinuousMap.enorm_eq_iSup_enorm]
      change (⨆ t ∈ I, ‖u m t - u' t‖ₑ) = (⨆ t : I, ‖u m t - U' t‖ₑ)
      rw [← iSup_subtype'' I (fun t ↦ ‖u m t - u' t‖ₑ)]
      exact iSup_congr fun t ↦ by rw [hu' t]
    simp_rw [he]
    exact tendsto_iff_edist_tendsto_0.mp hU'
  have hlp : Tendsto (fun m ↦ eLpNorm (w m - w') 8 μ) atTop (𝓝 0) := by
    have he (m : ℕ) : eLpNorm (w m - w') 8 μ = edist (W m) W' := by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae (((hm m).coeFn_toLp).symm.sub hw'eq)
    simp_rw [he]
    exact tendsto_iff_edist_tendsto_0.mp hW'
  simpa only [yNorm, add_zero] using hsup.add hlp

/-- Compatible representatives on compact subintervals patch to one global representative. -/
theorem exists_isYRep_of_forall_Icc {L : ℝ} (hL : 0 < L) (J : Set ℝ) (hJ : J.OrdConnected)
    (u : ℝ → Hsig) (h : ∀ a b, Set.Icc a b ⊆ J → ∃ w, IsYRep L (Set.Icc a b) u w) :
    ∃ w, ∀ a b, Set.Icc a b ⊆ J → IsYRep L (Set.Icc a b) u w := by
  classical
  by_cases hne : J.Nonempty
  swap
  · refine ⟨0, fun a b hab ↦ ?_⟩
    have hempty : Set.Icc a b = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      (fun t ht ↦ hne ⟨t, hab ht⟩)
    refine ⟨?_, fun t x ↦ rfl, ?_, ?_, ?_⟩
    all_goals simp only [hempty, continuousOn_empty, Measure.restrict_empty,
      aestronglyMeasurable_zero_measure, eLpNorm_measure_zero, ENNReal.zero_lt_top,
      ae_zero, Filter.eventually_bot]
  obtain ⟨t₀, ht₀⟩ := hne
  have : J.OrdConnected := hJ
  have : Nonempty J := ⟨⟨t₀, ht₀⟩⟩
  obtain ⟨lo, _, hlo⟩ := exists_seq_antitone_tendsto_atTop_atBot J
  obtain ⟨hi, _, hhi⟩ := exists_seq_monotone_tendsto_atTop_atTop J
  let l : ℕ → ℝ := fun n ↦ (min (lo n) ⟨t₀, ht₀⟩ : J)
  let r : ℕ → ℝ := fun n ↦ (max (hi n) ⟨t₀, ht₀⟩ : J)
  let K := fun n ↦ Set.Icc (l n) (r n)
  have hK (n : ℕ) : K n ⊆ J :=
    hJ.out (min (lo n) ⟨t₀, ht₀⟩).2 (max (hi n) ⟨t₀, ht₀⟩).2
  have hcover (a b : ℝ) (ha : a ∈ J) (hb : b ∈ J) : ∃ n, Set.Icc a b ⊆ K n := by
    have hl := hlo.eventually (eventually_le_atBot (⟨a, ha⟩ : J))
    have hr := hhi.eventually (eventually_ge_atTop (⟨b, hb⟩ : J))
    obtain ⟨n, hln, hrn⟩ := (hl.and hr).exists
    refine ⟨n, fun t ht ↦ ⟨?_, ?_⟩⟩
    · exact (show l n ≤ a from (min_le_left _ _).trans hln).trans ht.1
    · exact ht.2.trans (show b ≤ r n from hrn.trans (le_max_left _ _))
  choose v hv using fun n ↦ h (l n) (r n) (hK n)
  let w : ℝ → ℝ →ᵇ ℂ := fun t ↦
    if ht : ∃ n, t ∈ K n then v (Nat.find ht) t else 0
  have hper (t : ℝ) : Function.Periodic (w t) (2 * Real.pi * L) := by
    dsimp only [w]
    split_ifs with ht
    · exact (hv (Nat.find ht)).2.1 t
    · exact fun x ↦ rfl
  have heq (n : ℕ) : v n =ᵐ[volume.restrict (K n)] w := by
    have heqk (k : ℕ) : ∀ᵐ t ∂volume.restrict (K n), t ∈ K k → v n t = v k t := by
      have hh := ((hv n).mono (Set.inter_subset_left : K n ∩ K k ⊆ K n)).ae_eq hL
        ((hv k).mono Set.inter_subset_right)
      have hm : MeasurableSet (K k) := measurableSet_Icc
      apply (ae_restrict_iff' hm).mp
      rw [Measure.restrict_restrict hm, Set.inter_comm]
      exact hh
    filter_upwards [ae_all_iff.mpr heqk, ae_restrict_mem measurableSet_Icc] with t ht htn
    have hex : ∃ k, t ∈ K k := ⟨n, htn⟩
    have hk := Nat.find_spec hex
    simp only [w, dite_eq_left hex]
    exact ht (Nat.find hex) hk
  refine ⟨w, fun a b hab ↦ ?_⟩
  by_cases hle : a ≤ b
  · have ha : a ∈ J := hab ⟨le_rfl, hle⟩
    have hb : b ∈ J := hab ⟨hle, le_rfl⟩
    obtain ⟨n, hn⟩ := hcover a b ha hb
    exact ((hv n).congr_ae (heq n) hper).mono hn
  · apply (isYRep_Icc_self L a u w hper).mono
    intro t ht
    exact False.elim (hle (ht.1.trans ht.2))

end InfiniteVolume.Periodic

end
