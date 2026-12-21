module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prékopa–Leindler inequalities

The one-dimensional Brunn–Minkowski inequality and its functional and Gaussian forms.

Compact approximation extends Brunn–Minkowski to measurable superlevel sets. Layer cake
then gives an arithmetic inequality for functions with supremum one; weighted AM–GM,
normalization, and monotone truncation give the full real-line inequality. Absorbing the
Gaussian density and applying Tonelli inductively gives the finite-dimensional version.
Finally, convexity supplies the pointwise hypothesis for exponential marginals.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal Pointwise

namespace InfiniteVolume

/-- The one-dimensional Brunn–Minkowski inequality for nonempty compact sets. -/
theorem volume_add_volume_le_volume_add {A B : Set ℝ} (hA : IsCompact A) (hB : IsCompact B)
    (hA' : A.Nonempty) (hB' : B.Nonempty) : volume A + volume B ≤ volume (A + B) := by
  let a := sSup A
  let b := sInf B
  let C := (fun x : ℝ ↦ x + b) '' A
  let D := (fun y : ℝ ↦ a + y) '' B
  have ha : a ∈ A := hA.sSup_mem hA'
  have hb : b ∈ B := hB.sInf_mem hB'
  have hD : IsCompact D := hB.image (continuous_const.add continuous_id)
  have hCD : C ∩ D ⊆ {a + b} := by
    rintro z ⟨⟨x, hx, rfl⟩, y, hy, heq⟩
    have hx' : x ≤ a := (hA.isLUB_sSup hA').1 hx
    have hy' : b ≤ y := (hB.isGLB_sInf hB').1 hy
    simp only [Set.mem_singleton_iff]
    linarith only [hx', hy', heq]
  have hnull : volume (C ∩ D) = 0 :=
    measure_mono_null hCD (measure_singleton (a + b))
  have hvolC : volume C = volume A := by
    simp only [C, Set.image_add_right, measure_preimage_add_right]
  have hvolD : volume D = volume B := by
    simp only [D, Set.image_add_left, measure_preimage_add]
  have hsub : C ∪ D ⊆ A + B := by
    rintro z (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact Set.add_mem_add hx hb
    · exact Set.add_mem_add ha hy
  calc
    volume A + volume B = volume (C ∪ D) := by
      have heq := measure_union_add_inter (μ := volume) C hD.measurableSet
      rw [hnull, add_zero, hvolC, hvolD] at heq
      exact heq.symm
    _ ≤ volume (A + B) := measure_mono hsub

private theorem volume_mul_image {c : ℝ} (hc : 0 < c) (A : Set ℝ) :
    volume ((fun x : ℝ ↦ c * x) '' A) = ENNReal.ofReal c * volume A := by
  have hset : (fun x : ℝ ↦ c * x) '' A = (fun x : ℝ ↦ c⁻¹ * x) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa only [Set.mem_preimage, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hy
    · intro hx
      exact ⟨c⁻¹ * x, hx, by dsimp; rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]⟩
  rw [hset, Real.volume_preimage_mul_left (inv_ne_zero hc.ne'), inv_inv, abs_of_pos hc]

private theorem weighted_volume_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {A B C : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hneA : A.Nonempty) (hneB : B.Nonempty)
    (hC : ∀ x ∈ A, ∀ y ∈ B, (1 - t) * x + t * y ∈ C) :
    ENNReal.ofReal (1 - t) * volume A + ENNReal.ofReal t * volume B ≤ volume C := by
  have ht : 0 < 1 - t := sub_pos.mpr ht1
  -- Adding one point makes each compact approximant nonempty, even when its measure is zero.
  have hcompact : ∀ K ⊆ A, IsCompact K → ∀ L ⊆ B, IsCompact L →
      ENNReal.ofReal (1 - t) * volume K + ENNReal.ofReal t * volume L ≤ volume C := by
    intro K hKA hK L hLB hL
    obtain ⟨a, ha⟩ := hneA
    obtain ⟨b, hb⟩ := hneB
    let K' := K ∪ {a}
    let L' := L ∪ {b}
    have hK' : IsCompact K' := hK.union (isCompact_singleton)
    have hL' : IsCompact L' := hL.union (isCompact_singleton)
    have hK'A : K' ⊆ A := Set.union_subset hKA (Set.singleton_subset_iff.mpr ha)
    have hL'B : L' ⊆ B := Set.union_subset hLB (Set.singleton_subset_iff.mpr hb)
    calc
      _ ≤ ENNReal.ofReal (1 - t) * volume K' + ENNReal.ofReal t * volume L' := by
        gcongr
        · exact Set.subset_union_left
        · exact Set.subset_union_left
      _ = volume ((fun x : ℝ ↦ (1 - t) * x) '' K') +
          volume ((fun y : ℝ ↦ t * y) '' L') := by
        rw [volume_mul_image ht, volume_mul_image ht0]
      _ ≤ volume (((fun x : ℝ ↦ (1 - t) * x) '' K') +
          ((fun y : ℝ ↦ t * y) '' L')) :=
        volume_add_volume_le_volume_add
          (hK'.image (continuous_const.mul continuous_id))
          (hL'.image (continuous_const.mul continuous_id))
          ((show K'.Nonempty from ⟨a, Or.inr rfl⟩).image _)
          ((show L'.Nonempty from ⟨b, Or.inr rfl⟩).image _)
      _ ≤ volume C := by
        apply measure_mono
        rintro z ⟨u, ⟨x, hx, rfl⟩, v, ⟨y, hy, rfl⟩, rfl⟩
        exact hC x (hK'A hx) y (hL'B hy)
  -- Subtype indices are nonempty, so addition commutes with these suprema.
  let KA := {K : Set ℝ // K ⊆ A ∧ IsCompact K}
  let KB := {K : Set ℝ // K ⊆ B ∧ IsCompact K}
  have : Nonempty KA := ⟨⟨∅, Set.empty_subset _, isCompact_empty⟩⟩
  have : Nonempty KB := ⟨⟨∅, Set.empty_subset _, isCompact_empty⟩⟩
  have hsup (S : Set ℝ) (hS : MeasurableSet S) :
      volume S = ⨆ K : {K : Set ℝ // K ⊆ S ∧ IsCompact K}, volume K.val := by
    rw [hS.measure_eq_iSup_isCompact volume]
    apply le_antisymm
    · refine iSup_le fun K ↦ iSup_le fun hKS ↦ iSup_le fun hK ↦ ?_
      exact le_iSup_of_le ⟨K, hKS, hK⟩ le_rfl
    · exact iSup_le fun K ↦ le_iSup_of_le K.val
        (le_iSup_of_le K.property.1 (le_iSup_of_le K.property.2 le_rfl))
  rw [hsup A hA, hsup B hB]
  simp only [ENNReal.mul_iSup, ENNReal.iSup_add, ENNReal.add_iSup, iSup_le_iff]
  intro L K
  exact hcompact K.val K.property.1 K.property.2 L.val L.property.1 L.property.2

private theorem layercake_unit {f : ℝ → ℝ} (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    (∫⁻ x, ENNReal.ofReal (f x)) = ∫⁻ s in Set.Ioo 0 1, volume {x | s < f x} := by
  rw [lintegral_eq_lintegral_meas_lt volume (Filter.Eventually.of_forall hf0) hf.aemeasurable]
  have hzero : (∫⁻ s in Set.Ioi (0 : ℝ) \ Set.Iio 1, volume {x | s < f x}) = 0 := by
    calc
      _ = ∫⁻ _s in Set.Ioi (0 : ℝ) \ Set.Iio 1, (0 : ℝ≥0∞) := by
        apply setLIntegral_congr_fun (measurableSet_Ioi.diff measurableSet_Iio)
        intro s hs
        have hset : {x | s < f x} = ∅ := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          exact not_lt.mpr ((hf1 x).trans (le_of_not_gt hs.2))
        change volume {x | s < f x} = 0
        rw [hset, measure_empty]
      _ = 0 := lintegral_zero
  have heq := lintegral_inter_add_sdiff (μ := volume)
    (fun s : ℝ ↦ volume {x | s < f x}) (Set.Ioi 0) (B := Set.Iio 1) measurableSet_Iio
  rw [hzero, add_zero] at heq
  exact heq.symm

private theorem measurable_tail (f : ℝ → ℝ) :
    Measurable (fun s : ℝ ↦ volume {x | s < f x}) := by
  apply Antitone.measurable
  intro s u hsu
  exact measure_mono (fun x hx ↦ lt_of_le_of_lt hsu hx)

private theorem normalized_arithmetic {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x) (hh0 : ∀ x, 0 ≤ h x)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1) (hh1 : ∀ x, h x ≤ 1)
    (hfs : ∀ s < 1, ∃ x, s < f x) (hgs : ∀ s < 1, ∃ x, s < g x)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    ENNReal.ofReal (1 - t) * (∫⁻ x, ENNReal.ofReal (f x)) +
      ENNReal.ofReal t * (∫⁻ x, ENNReal.ofReal (g x)) ≤ ∫⁻ x, ENNReal.ofReal (h x) := by
  have ht : 0 < 1 - t := sub_pos.mpr ht1
  rw [layercake_unit hf hf0 hf1, layercake_unit hg hg0 hg1, layercake_unit hh hh0 hh1]
  calc
    _ = ∫⁻ s in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (1 - t) * volume {x | s < f x} +
          ENNReal.ofReal t * volume {x | s < g x} := by
      rw [lintegral_add_left ((measurable_tail f).const_mul _),
        lintegral_const_mul _ (measurable_tail f), lintegral_const_mul _ (measurable_tail g)]
    _ ≤ _ := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro s hs
      apply weighted_volume_le ht0 ht1 (measurableSet_lt measurable_const hf)
        (measurableSet_lt measurable_const hg) (hfs s hs.2) (hgs s hs.2)
      intro x hx y hy
      have hprod : s < f x ^ (1 - t) * g y ^ t := by
        calc
          s = s ^ (1 - t) * s ^ t := by
            rw [← Real.rpow_add hs.1, sub_add_cancel, Real.rpow_one]
          _ < f x ^ (1 - t) * g y ^ t :=
            mul_lt_mul (Real.rpow_lt_rpow hs.1.le hx ht)
              (Real.rpow_le_rpow hs.1.le hy.le ht0.le)
              (Real.rpow_pos_of_pos hs.1 t) (Real.rpow_nonneg (hf0 x) _)
      exact hprod.trans_le (hfgh x y)

private theorem normalized_ennreal {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ x, g x ≤ 1) (hh1 : ∀ x, h x ≤ 1)
    (hfs : (⨆ x, f x) = 1) (hgs : (⨆ x, g x) = 1)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  have ht : 0 < 1 - t := sub_pos.mpr ht1
  have hfin {k : ℝ → ℝ≥0∞} (hk : ∀ x, k x ≤ 1) (x : ℝ) : k x ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (hk x)
  have hsup {k : ℝ → ℝ≥0∞} (hk : ∀ x, k x ≤ 1) (hks : (⨆ x, k x) = 1)
      (s : ℝ) (hs : s < 1) : ∃ x, s < (k x).toReal := by
    by_cases hs0 : 0 ≤ s
    · have hs' : ENNReal.ofReal s < ⨆ x, k x := by
        rw [hks]
        simpa only [ENNReal.ofReal_one] using
          (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hs
      obtain ⟨x, hx⟩ := lt_iSup_iff.mp hs'
      exact ⟨x, (ENNReal.ofReal_lt_iff_lt_toReal hs0 (hfin hk x)).mp hx⟩
    · exact ⟨0, (lt_of_not_ge hs0).trans_le ENNReal.toReal_nonneg⟩
  have hreal := normalized_arithmetic ht0 ht1 hf.ennreal_toReal hg.ennreal_toReal
    hh.ennreal_toReal (fun _ ↦ ENNReal.toReal_nonneg) (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ ENNReal.toReal_nonneg)
    (fun x ↦ by simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (hf1 x))
    (fun x ↦ by simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (hg1 x))
    (fun x ↦ by simpa only [ENNReal.toReal_one] using
      ENNReal.toReal_mono ENNReal.one_ne_top (hh1 x))
    (hsup hf1 hfs) (hsup hg1 hgs) (fun x y ↦ by
      have hxy := ENNReal.toReal_mono (hfin hh1 _) (hfgh x y)
      simpa only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] using hxy)
  simp only [ENNReal.ofReal_toReal (hfin hf1 _), ENNReal.ofReal_toReal (hfin hg1 _),
    ENNReal.ofReal_toReal (hfin hh1 _)] at hreal
  refine (ENNReal.geom_mean_le_arith_mean2_weighted
    (NNReal.mk (1 - t) ht.le) (NNReal.mk t ht0.le) (∫⁻ x, f x) (∫⁻ x, g x) ?_).trans ?_
  · ext
    exact sub_add_cancel 1 t
  · simpa only [ENNReal.ofReal_eq_coe_nnreal ht.le,
      ENNReal.ofReal_eq_coe_nnreal ht0.le] using hreal

private theorem prekopa_finite_sup {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfs : (⨆ x, f x) ≠ ⊤) (hgs : (⨆ x, g x) ≠ ⊤)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  have ht : 0 < 1 - t := sub_pos.mpr ht1
  -- Normalize by the actual pointwise suprema, not by arbitrary upper bounds.
  let a := ⨆ x, f x
  let b := ⨆ x, g x
  by_cases ha0 : a = 0
  · have hfzero : f = 0 := by
      funext x
      exact le_antisymm ((le_iSup f x).trans_eq ha0) zero_le
    simp only [hfzero, Pi.zero_apply, lintegral_zero, ENNReal.zero_rpow_of_pos ht,
      zero_mul, zero_le]
  by_cases hb0 : b = 0
  · have hgzero : g = 0 := by
      funext x
      exact le_antisymm ((le_iSup g x).trans_eq hb0) zero_le
    simp only [hgzero, Pi.zero_apply, lintegral_zero, ENNReal.zero_rpow_of_pos ht0,
      mul_zero, zero_le]
  let F := fun x ↦ a⁻¹ * f x
  let G := fun x ↦ b⁻¹ * g x
  let c := a ^ (1 - t) * b ^ t
  let H := fun x ↦ min (c⁻¹ * h x) 1
  have hc0 : c ≠ 0 := mul_ne_zero
    ((ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hfs).ne')
    ((ENNReal.rpow_pos (pos_iff_ne_zero.mpr hb0) hgs).ne')
  have hcfin : c ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg ht.le hfs) (ENNReal.rpow_ne_top_of_nonneg ht0.le hgs)
  have hF : Measurable F := hf.const_mul _
  have hG : Measurable G := hg.const_mul _
  have hH : Measurable H := (hh.const_mul _).min measurable_const
  have hF1 : ∀ x, F x ≤ 1 := fun x ↦
    (mul_le_mul_right (le_iSup f x) a⁻¹).trans_eq (ENNReal.inv_mul_cancel ha0 hfs)
  have hG1 : ∀ x, G x ≤ 1 := fun x ↦
    (mul_le_mul_right (le_iSup g x) b⁻¹).trans_eq (ENNReal.inv_mul_cancel hb0 hgs)
  have hH1 : ∀ x, H x ≤ 1 := fun _ ↦ min_le_right _ _
  have hFs : (⨆ x, F x) = 1 := by
    rw [show (⨆ x, F x) = a⁻¹ * a from (ENNReal.mul_iSup _ _).symm]
    exact ENNReal.inv_mul_cancel ha0 hfs
  have hGs : (⨆ x, G x) = 1 := by
    rw [show (⨆ x, G x) = b⁻¹ * b from (ENNReal.mul_iSup _ _).symm]
    exact ENNReal.inv_mul_cancel hb0 hgs
  have hfactor (u v : ℝ≥0∞) :
      (a⁻¹ * u) ^ (1 - t) * (b⁻¹ * v) ^ t = c⁻¹ * (u ^ (1 - t) * v ^ t) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.mul_rpow_of_nonneg _ _ ht0.le,
      ENNReal.inv_rpow, ENNReal.inv_rpow]
    dsimp only [c]
    rw [ENNReal.mul_inv (Or.inr (ENNReal.rpow_ne_top_of_nonneg ht0.le hgs))
      (Or.inl (ENNReal.rpow_ne_top_of_nonneg ht.le hfs))]
    ac_rfl
  have hnorm := normalized_ennreal ht0 ht1 hF hG hH hF1 hG1 hH1 hFs hGs
    (fun x y ↦ le_min (by
      change (a⁻¹ * f x) ^ (1 - t) * (b⁻¹ * g y) ^ t ≤ c⁻¹ * h _
      rw [hfactor]
      exact mul_le_mul_right (hfgh x y) c⁻¹) (by
      calc
        F x ^ (1 - t) * G y ^ t ≤ (1 : ℝ≥0∞) ^ (1 - t) * 1 ^ t :=
          mul_le_mul' (ENNReal.rpow_le_rpow (hF1 x) ht.le)
            (ENNReal.rpow_le_rpow (hG1 y) ht0.le)
        _ = 1 := by rw [ENNReal.one_rpow, ENNReal.one_rpow, mul_one]))
  have hnorm' : c⁻¹ * ((∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t) ≤
      c⁻¹ * ∫⁻ x, h x := by
    calc
      _ = (∫⁻ x, F x) ^ (1 - t) * (∫⁻ x, G x) ^ t := by
        dsimp only [F, G]
        rw [lintegral_const_mul _ hf, lintegral_const_mul _ hg, hfactor]
      _ ≤ ∫⁻ x, H x := hnorm
      _ ≤ ∫⁻ x, c⁻¹ * h x := lintegral_mono fun _ ↦ min_le_left _ _
      _ = _ := lintegral_const_mul _ hh
  exact (ENNReal.inv_mul_le_iff hc0 hcfin).mp hnorm' |>.trans_eq
    (ENNReal.mul_inv_cancel_left hc0 hcfin)

/-- The Prékopa–Leindler inequality on the real line. -/
theorem prekopa_leindler_real {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {f g h : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫⁻ x, f x) ^ (1 - t) * (∫⁻ x, g x) ^ t ≤ ∫⁻ x, h x := by
  have ht : 0 < 1 - t := sub_pos.mpr ht1
  have htrunc {k : ℝ → ℝ≥0∞} (hk : Measurable k) :
      (∫⁻ x, k x) = ⨆ m : ℕ, ∫⁻ x, min (k x) m := by
    rw [← lintegral_iSup (fun m : ℕ ↦ hk.min measurable_const)
      (fun i j hij x ↦ min_le_min_left _ (by exact_mod_cast hij))]
    congr 1
    funext x
    symm
    change (⨆ m : ℕ, k x ⊓ (m : ℝ≥0∞)) = k x
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  rw [htrunc hf, htrunc hg, ENNReal.iSup_rpow_of_pos ht,
    ENNReal.iSup_rpow_of_pos ht0, ENNReal.iSup_mul]
  refine iSup_le fun i ↦ ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun j ↦ ?_
  apply prekopa_finite_sup ht0 ht1 (hf.min measurable_const) (hg.min measurable_const) hh
  · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top i) (iSup_le fun _ ↦ min_le_right _ _)
  · exact ne_top_of_le_ne_top (ENNReal.natCast_ne_top j) (iSup_le fun _ ↦ min_le_right _ _)
  · intro x y
    exact (mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) ht.le)
      (ENNReal.rpow_le_rpow (min_le_left _ _) ht0.le)).trans (hfgh x y)

private theorem exp_weighted (u v t : ℝ) :
    ENNReal.ofReal (Real.exp u) ^ (1 - t) * ENNReal.ofReal (Real.exp v) ^ t =
      ENNReal.ofReal (Real.exp ((1 - t) * u + t * v)) := by
  rw [ENNReal.ofReal_rpow_of_pos (Real.exp_pos u),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos v), ← Real.exp_mul, ← Real.exp_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  ring

private theorem gaussianPDF_logConcave {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (x y : ℝ) :
    gaussianPDF 0 1 x ^ (1 - t) * gaussianPDF 0 1 y ^ t ≤
      gaussianPDF 0 1 ((1 - t) * x + t * y) := by
  have ht : 0 < 1 - t := sub_pos.mpr ht1
  let c := ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹)
  have hpdf (z : ℝ) : gaussianPDF 0 1 z =
      c * ENNReal.ofReal (Real.exp (-(z ^ 2) / 2)) := by
    simp only [gaussianPDF_def, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    exact ENNReal.ofReal_mul (inv_nonneg.mpr (Real.sqrt_nonneg _))
  rw [hpdf x, hpdf y, hpdf _, ENNReal.mul_rpow_of_nonneg _ _ ht.le,
    ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
  calc
    _ = (c ^ (1 - t) * c ^ t) *
        (ENNReal.ofReal (Real.exp (-(x ^ 2) / 2)) ^ (1 - t) *
          ENNReal.ofReal (Real.exp (-(y ^ 2) / 2)) ^ t) := by ac_rfl
    _ = c * ENNReal.ofReal (Real.exp ((1 - t) * (-(x ^ 2) / 2) +
        t * (-(y ^ 2) / 2))) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ ht.le ht0.le, sub_add_cancel,
        ENNReal.rpow_one, exp_weighted]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg (mul_nonneg ht0.le ht.le) (sq_nonneg (x - y))]

private theorem prekopa_gaussian_real {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) * x + t * y)) :
    (∫⁻ x, f x ∂gaussianReal 0 1) ^ (1 - t) *
        (∫⁻ x, g x ∂gaussianReal 0 1) ^ t ≤ ∫⁻ x, h x ∂gaussianReal 0 1 := by
  have ht : 0 < 1 - t := sub_pos.mpr ht1
  have hrewrite (k : ℝ → ℝ≥0∞) (hk : Measurable k) :
      (∫⁻ x, k x ∂gaussianReal 0 1) = ∫⁻ x, gaussianPDF 0 1 x * k x := by
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul₀ (measurable_gaussianPDF 0 1).aemeasurable
        hk.aemeasurable]
    rw [Pi.mul_def]
  rw [hrewrite f hf, hrewrite g hg, hrewrite h hh]
  apply prekopa_leindler_real ht0 ht1 ((measurable_gaussianPDF 0 1).mul hf)
    ((measurable_gaussianPDF 0 1).mul hg) ((measurable_gaussianPDF 0 1).mul hh)
  intro x y
  simp only [Pi.mul_apply]
  rw [ENNReal.mul_rpow_of_nonneg _ _ ht.le, ENNReal.mul_rpow_of_nonneg _ _ ht0.le]
  calc
    _ = (gaussianPDF 0 1 x ^ (1 - t) * gaussianPDF 0 1 y ^ t) *
        (f x ^ (1 - t) * g y ^ t) := by ac_rfl
    _ ≤ _ := mul_le_mul' (gaussianPDF_logConcave ht0 ht1 x y) (hfgh x y)

/-- The Prékopa–Leindler inequality for a finite product of standard Gaussian measures. -/
theorem prekopa_leindler_gaussian (n : ℕ) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : (Fin n → ℝ) → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ^ (1 - t) *
        (∫⁻ x, g x ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ^ t ≤
      ∫⁻ x, h x ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  induction n with
  | zero =>
    let u : Fin 0 → ℝ := 0
    have hconst (k : (Fin 0 → ℝ) → ℝ≥0∞) :
        (∫⁻ x, k x ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) = k u := by
      rw [lintegral_unique, measure_univ, mul_one]
      apply congrArg k
      exact Subsingleton.elim _ _
    rw [hconst f, hconst g, hconst h]
    exact (hfgh u u).trans_eq (congrArg h (Subsingleton.elim _ _))
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let μ : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    have he : MeasurePreserving e.symm ((gaussianReal 0 1).prod μ)
        (Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1) :=
      (measurePreserving_piFinSuccAbove (fun _ ↦ gaussianReal 0 1) 0).symm
    have hsplit (k : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hk : Measurable k) :
        (∫⁻ x, k x ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) =
          ∫⁻ s, ∫⁻ u, k (e.symm (s, u)) ∂μ ∂gaussianReal 0 1 := by
      rw [← he.lintegral_comp hk]
      exact lintegral_prod (fun z ↦ k (e.symm z))
        (by fun_prop)
    rw [hsplit f hf, hsplit g hg, hsplit h hh]
    apply prekopa_gaussian_real ht0 ht1
      (hf.comp e.symm.measurable).lintegral_prod_right'
      (hg.comp e.symm.measurable).lintegral_prod_right'
      (hh.comp e.symm.measurable).lintegral_prod_right'
    intro x y
    apply ih
      (hf.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      (hg.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
      (hh.comp (e.symm.measurable.comp (measurable_const.prodMk measurable_id)))
    intro u v
    have hmix : (1 - t) • e.symm (x, u) + t • e.symm (y, v) =
        e.symm ((1 - t) * x + t * y, (1 - t) • u + t • v) := by
      apply e.injective
      have hlin (c d : ℝ) (X Y : Fin (n + 1) → ℝ) :
          e (c • X + d • Y) =
            (c * (e X).1 + d * (e Y).1, c • (e X).2 + d • (e Y).2) := by
        rfl
      rw [hlin, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    simpa only [hmix, Function.comp_apply, id_eq] using
      hfgh (e.symm (x, u)) (e.symm (y, v))

/-- Prékopa: the Gaussian marginal of a log-concave function is log-concave. -/
theorem lintegral_exp_neg_marginal_logConcave (n : ℕ) (U : ℝ × (Fin n → ℝ) → ℝ)
    (hU : ConvexOn ℝ Set.univ U) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (a b : ℝ) :
    (∫⁻ y, ENNReal.ofReal (Real.exp (-U (a, y))) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ^ (1 - t) *
        (∫⁻ y, ENNReal.ofReal (Real.exp (-U (b, y))) ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) ^ t ≤
      ∫⁻ y, ENNReal.ofReal (Real.exp (-U ((1 - t) * a + t * b, y)))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  have hUc : Continuous U := continuousOn_univ.mp (hU.continuousOn isOpen_univ)
  have hm (c : ℝ) : Measurable (fun y : Fin n → ℝ ↦
      ENNReal.ofReal (Real.exp (-U (c, y)))) := by
    fun_prop
  apply prekopa_leindler_gaussian n ht0 ht1 (hm a) (hm b) (hm ((1 - t) * a + t * b))
  intro x y
  rw [exp_weighted]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have hcv := hU.2 (Set.mem_univ (a, x)) (Set.mem_univ (b, y))
    (sub_pos.mpr ht1).le ht0.le (sub_add_cancel 1 t)
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hcv
  linarith only [hcv]

end InfiniteVolume
