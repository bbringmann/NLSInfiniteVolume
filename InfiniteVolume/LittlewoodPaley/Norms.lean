module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import InfiniteVolume.Frozen.Defs.HolderNorm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Order.Interval.Finset.Floor

/-!
# Weighted and local norms

The Japanese bracket, the weighted `L¹` norm `‖⟨x⟩^{-D} f‖_{L¹}` and the local `L^q` norm of
source (2.2), all `ℝ≥0∞`-valued.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

/-- Japanese bracket `⟨x⟩ = (1 + x²)^{1/2}` (the convention of `gffPartialSum`). -/
noncomputable def jp (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

/-- `‖⟨x⟩^{-D} f‖_{L¹(ℝ)}` with values in `[0, ∞]` (source lines 217–218). -/
noncomputable def weightedL1 (D : ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (jp x ^ (-D)) * ‖f x‖ₑ

/-- The local norm `‖f‖_{L^q_loc(I)} = sup_{x₀ ∈ ℝ} ‖f‖_{L^q(I ∩ [x₀ - 1, x₀ + 1])}`
(source (2.2), lines 184–187), for `q ∈ [1, ∞]` (`q = ∞`: essential supremum, line 182). -/
noncomputable def localLpNorm (q : ℝ≥0∞) (I : Set ℝ) (f : ℝ → ℂ) : ℝ≥0∞ :=
  ⨆ x₀ : ℝ, eLpNorm f q (volume.restrict (I ∩ Set.Icc (x₀ - 1) (x₀ + 1)))

theorem holderNorm_zero_eq (I : Set ℝ) (f : ℝ → ℂ) :
    holderNorm 0 I f = ⨆ x ∈ I, ‖f x‖ₑ := by
  simp [holderNorm]

theorem holderNorm_zero_add_le (I : Set ℝ) (f g : ℝ → ℂ) :
    holderNorm 0 I (f + g) ≤ holderNorm 0 I f + holderNorm 0 I g := by
  rw [holderNorm_zero_eq, holderNorm_zero_eq, holderNorm_zero_eq]
  refine iSup_le fun x => iSup_le fun hx => ?_
  calc
    ‖(f + g) x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ := enorm_add_le _ _
    _ ≤ (⨆ x ∈ I, ‖f x‖ₑ) + ⨆ x ∈ I, ‖g x‖ₑ :=
      add_le_add (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
        (le_iSup_of_le x (le_iSup_of_le hx le_rfl))

theorem jp_rpow_le_peetre (D : ℝ) (hD : 0 ≤ D) (x y : ℝ) :
    jp y ^ D ≤ 2 ^ (D / 2) * jp x ^ D * jp (y - x) ^ D := by
  have hjp_nonneg (z : ℝ) : 0 ≤ jp z := by
    unfold jp
    positivity
  have hsq (z : ℝ) : jp z ^ 2 = 1 + z ^ 2 := by
    rw [jp, Real.sq_sqrt]
    positivity
  have hbase : 1 + y ^ 2 ≤ (Real.sqrt 2 * jp x * jp (y - x)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hsq x, hsq (y - x)]
    nlinarith [sq_nonneg (x - (y - x)), sq_nonneg (x * (y - x))]
  have hbracket : jp y ≤ Real.sqrt 2 * jp x * jp (y - x) := by
    rw [jp]
    exact Real.sqrt_le_iff.mpr ⟨by positivity [hjp_nonneg x, hjp_nonneg (y - x)], hbase⟩
  calc
    jp y ^ D ≤ (Real.sqrt 2 * jp x * jp (y - x)) ^ D :=
      Real.rpow_le_rpow (hjp_nonneg y) hbracket hD
    _ = Real.sqrt 2 ^ D * jp x ^ D * jp (y - x) ^ D := by
      rw [Real.mul_rpow (mul_nonneg (Real.sqrt_nonneg _) (hjp_nonneg _)) (hjp_nonneg _),
        Real.mul_rpow (Real.sqrt_nonneg _) (hjp_nonneg _)]
    _ = 2 ^ (D / 2) * jp x ^ D * jp (y - x) ^ D := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
      congr 1
      ring_nf

private lemma window_grid_low_le_high_sub_one (R : ℝ) (hR : 10 ≤ R) :
    (⌈-2 * R⌉ : ℤ) ≤ ⌊2 * R⌋ - 1 := by
  have hRlo : -2 * R ≤ (-19 : ℝ) := by linarith
  have hRhi : (19 : ℝ) ≤ 2 * R := by linarith
  have hlo : (⌈-2 * R⌉ : ℤ) ≤ -19 := by
    apply Int.ceil_le.mpr
    simpa using hRlo
  have hhi : (19 : ℤ) ≤ ⌊2 * R⌋ := Int.le_floor.2 hRhi
  omega

private lemma window_grid_two_cover (R x₀ : ℝ) (hR : 10 ≤ R) :
    ∃ j : ℤ, j ∈ Finset.Icc ⌈-2 * R⌉ ⌊2 * R⌋ ∧
      j + 1 ∈ Finset.Icc ⌈-2 * R⌉ ⌊2 * R⌋ ∧
      Set.Icc (-2 * R) (2 * R) ∩ Set.Icc (x₀ - 1) (x₀ + 1) ⊆
        Set.Icc ((j : ℝ) - 1) (j + 1) ∪ Set.Icc (j : ℝ) (j + 2) := by
  let lo : ℤ := ⌈-2 * R⌉
  let hi : ℤ := ⌊2 * R⌋
  let n : ℤ := ⌊x₀⌋
  let j : ℤ := max lo (min n (hi - 1))
  have hlohi : lo ≤ hi - 1 := by
    dsimp [lo, hi]
    exact window_grid_low_le_high_sub_one R hR
  have hjlo : lo ≤ j := le_max_left _ _
  have hjhi : j ≤ hi - 1 := max_le hlohi (min_le_right _ _)
  have hjmem : j ∈ Finset.Icc lo hi := by
    simp only [Finset.mem_Icc]
    exact ⟨hjlo, by omega⟩
  have hj1mem : j + 1 ∈ Finset.Icc lo hi := by
    simp only [Finset.mem_Icc]
    exact ⟨by omega, by omega⟩
  have hnlo : (n : ℝ) ≤ x₀ := by
    dsimp [n]
    exact Int.floor_le x₀
  have hnhi : x₀ < (n : ℝ) + 1 := by
    dsimp [n]
    exact Int.lt_floor_add_one x₀
  have hlo_real : (lo : ℝ) - 1 ≤ -2 * R := by
    dsimp [lo]
    have h := Int.ceil_lt_add_one (-2 * R)
    linarith
  have hhi_real : 2 * R < (hi : ℝ) + 1 := by
    dsimp [hi]
    exact Int.lt_floor_add_one (2 * R)
  have hj_lower (x : ℝ)
      (hx : x ∈ Set.Icc (-2 * R) (2 * R) ∩ Set.Icc (x₀ - 1) (x₀ + 1)) :
      (j : ℝ) - 1 ≤ x := by
    rcases hx with ⟨hxR, hx₀⟩
    by_cases hn : n < lo
    · have hj_eq : j = lo := by
        dsimp [j]
        rw [min_eq_left (by omega), max_eq_left hn.le]
      rw [hj_eq]
      exact (hlo_real.trans hxR.1)
    · have hn' : lo ≤ n := Int.not_lt.mp hn
      have hjn : j ≤ n := by
        dsimp [j]
        exact max_le hn' (min_le_left _ _)
      have hjnR : (j : ℝ) ≤ n := by exact_mod_cast hjn
      linarith [hx₀.1, hnlo]
  have hj_upper (x : ℝ)
      (hx : x ∈ Set.Icc (-2 * R) (2 * R) ∩ Set.Icc (x₀ - 1) (x₀ + 1)) :
      x ≤ (j : ℝ) + 2 := by
    rcases hx with ⟨hxR, hx₀⟩
    by_cases hn : hi - 1 < n
    · have hj_eq : j = hi - 1 := by
        dsimp [j]
        rw [min_eq_right hn.le, max_eq_right hlohi]
      rw [hj_eq]
      have hhiR : ((hi - 1 : ℤ) : ℝ) + 2 = (hi : ℝ) + 1 := by
        push_cast
        ring
      rw [hhiR]
      exact (hxR.2.trans_lt hhi_real).le
    · have hn' : n ≤ hi - 1 := Int.not_lt.mp hn
      have hnj : n ≤ j := by
        dsimp [j]
        rw [min_eq_left hn']
        exact le_max_right _ _
      have hnjR : (n : ℝ) ≤ j := by exact_mod_cast hnj
      linarith [hx₀.2, hnhi]
  refine ⟨j, ?_, ?_, ?_⟩
  · simpa [lo, hi] using hjmem
  · simpa [lo, hi] using hj1mem
  · intro x hx
    have hlow := hj_lower x hx
    have hupp := hj_upper x hx
    rcases le_total x ((j : ℝ) + 1) with h | h
    · exact Or.inl ⟨hlow, h⟩
    · exact Or.inr ⟨by linarith, hupp⟩

theorem localLpNorm_le_two_mul_iSup_window (q : ℝ≥0∞) (hq : 1 ≤ q) (R : ℝ) (hR : 10 ≤ R)
    (f : ℝ → ℂ) :
    localLpNorm q (Set.Icc (-2 * R) (2 * R)) f ≤
      2 * ⨆ j ∈ Finset.Icc ⌈-2 * R⌉ ⌊2 * R⌋,
        eLpNorm f q (volume.restrict (Set.Icc ((j : ℝ) - 1) (j + 1))) := by
  let S := ⨆ j ∈ Finset.Icc ⌈-2 * R⌉ ⌊2 * R⌋,
    eLpNorm f q (volume.restrict (Set.Icc ((j : ℝ) - 1) (j + 1)))
  change (⨆ x₀ : ℝ,
    eLpNorm f q (volume.restrict (Set.Icc (-2 * R) (2 * R) ∩ Set.Icc (x₀ - 1) (x₀ + 1)))) ≤
      2 * S
  refine iSup_le fun x₀ => ?_
  obtain ⟨j, hj, hj1, hcover⟩ := window_grid_two_cover R x₀ hR
  let W₁ := Set.Icc ((j : ℝ) - 1) (j + 1)
  let W₂ := Set.Icc (j : ℝ) (j + 2)
  let W₂' := W₂ \ W₁
  have hW₁ : MeasurableSet W₁ := measurableSet_Icc
  have hW₂ : MeasurableSet W₂ := measurableSet_Icc
  have hW₂' : MeasurableSet W₂' := hW₂.diff hW₁
  have hdecomp : (W₁ ∪ W₂).indicator f = W₁.indicator f + W₂'.indicator f := by
    funext x
    by_cases hx₁ : x ∈ W₁
    · simp [W₂', hx₁]
    · by_cases hx₂ : x ∈ W₂ <;> simp [W₂', hx₁, hx₂]
  have hsplit : eLpNorm f q (volume.restrict (W₁ ∪ W₂)) ≤
      eLpNorm f q (volume.restrict W₁) + eLpNorm f q (volume.restrict W₂) := by
    calc
      eLpNorm f q (volume.restrict (W₁ ∪ W₂)) =
          eLpNorm ((W₁ ∪ W₂).indicator f) q volume :=
        (eLpNorm_indicator_eq_eLpNorm_restrict (hW₁.union hW₂).nullMeasurableSet).symm
      _ = eLpNorm (W₁.indicator f + W₂'.indicator f) q volume := by rw [hdecomp]
      _ ≤ eLpNorm (W₁.indicator f) q volume + eLpNorm (W₂'.indicator f) q volume :=
        eLpNorm_add_le hq
      _ = eLpNorm f q (volume.restrict W₁) + eLpNorm f q (volume.restrict W₂') := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hW₁.nullMeasurableSet,
          eLpNorm_indicator_eq_eLpNorm_restrict hW₂'.nullMeasurableSet]
      _ ≤ eLpNorm f q (volume.restrict W₁) + eLpNorm f q (volume.restrict W₂) := by
        exact add_le_add le_rfl (eLpNorm_mono_measure f
          (volume.restrict_mono_set Set.sdiff_subset))
  have hW₂_eq : W₂ = Set.Icc (((j + 1 : ℤ) : ℝ) - 1) (((j + 1 : ℤ) : ℝ) + 1) := by
    ext x
    change ((j : ℝ) ≤ x ∧ x ≤ (j : ℝ) + 2) ↔
      (((j + 1 : ℤ) : ℝ) - 1 ≤ x ∧ x ≤ ((j + 1 : ℤ) : ℝ) + 1)
    push_cast
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨by linarith, by linarith⟩
  calc
    eLpNorm f q (volume.restrict
        (Set.Icc (-2 * R) (2 * R) ∩ Set.Icc (x₀ - 1) (x₀ + 1))) ≤
        eLpNorm f q (volume.restrict (W₁ ∪ W₂)) :=
      eLpNorm_mono_measure f (volume.restrict_mono_set hcover)
    _ ≤ eLpNorm f q (volume.restrict W₁) + eLpNorm f q (volume.restrict W₂) := hsplit
    _ ≤ S + S := by
      apply add_le_add
      · exact le_iSup_of_le j (le_iSup_of_le hj le_rfl)
      · rw [hW₂_eq]
        exact le_iSup_of_le (j + 1) (le_iSup_of_le hj1 le_rfl)
    _ = 2 * S := by rw [two_mul]

theorem card_window_grid_le (R : ℝ) (hR : 10 ≤ R) :
    ((Finset.Icc ⌈-2 * R⌉ ⌊2 * R⌋).card : ℝ) ≤ 4 * R + 1 := by
  let lo : ℤ := ⌈-2 * R⌉
  let hi : ℤ := ⌊2 * R⌋
  have hlohi : lo ≤ hi - 1 := by
    dsimp [lo, hi]
    exact window_grid_low_le_high_sub_one R hR
  have hcard : ((Finset.Icc lo hi).card : ℤ) = hi + 1 - lo :=
    Int.card_Icc_of_le lo hi (by omega)
  have hceil : lo = -hi := by
    dsimp [lo, hi]
    simp [Int.ceil_neg]
  have hfloor : (hi : ℝ) ≤ 2 * R := by
    dsimp [hi]
    exact Int.floor_le _
  change ((Finset.Icc lo hi).card : ℝ) ≤ 4 * R + 1
  calc
    ((Finset.Icc lo hi).card : ℝ) = (hi : ℝ) + 1 - lo := by exact_mod_cast hcard
    _ = 2 * (hi : ℝ) + 1 := by rw [hceil]; push_cast; ring
    _ ≤ 4 * R + 1 := by linarith

theorem eLpNorm_window_eq (r : ℝ) (hr : 1 ≤ r) (f : ℝ → ℂ) (hf : Continuous f) (a b : ℝ)
    (hab : a ≤ b) :
    eLpNorm f (ENNReal.ofReal r) (volume.restrict (Set.Icc a b)) =
      ENNReal.ofReal ((∫ x in a..b, ‖f x‖ ^ r) ^ (1 / r)) := by
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hq0 : ENNReal.ofReal r ≠ 0 := by positivity
  have hqtop : ENNReal.ofReal r ≠ ∞ := by simp
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Icc a b)) :=
    hf.aestronglyMeasurable.restrict
  have hpow_cont : Continuous fun x : ℝ => ‖f x‖ ^ r :=
    hf.norm.rpow_const (fun _ => Or.inr (zero_le_one.trans hr))
  have hpow_int : Integrable (fun x : ℝ => ‖f x‖ ^ r)
      (volume.restrict (Set.Icc a b)) :=
    hpow_cont.continuousOn.integrableOn_compact isCompact_Icc
  have hpow_nonneg : ∀ x : ℝ, 0 ≤ ‖f x‖ ^ r := fun x => Real.rpow_nonneg (norm_nonneg _) _
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hq0 hqtop hmeas]
  simp only [ENNReal.toReal_ofReal hrpos.le]
  have hlin :
      (∫⁻ x, ‖f x‖ₑ ^ r ∂volume.restrict (Set.Icc a b)) =
        ENNReal.ofReal (∫ x, ‖f x‖ ^ r ∂volume.restrict (Set.Icc a b)) := by
    calc
      (∫⁻ x, ‖f x‖ₑ ^ r ∂volume.restrict (Set.Icc a b)) =
          ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ r) ∂volume.restrict (Set.Icc a b) := by
        apply lintegral_congr_ae
        filter_upwards with x
        rw [← ofReal_norm]
        exact ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (zero_le_one.trans hr)
      _ = ENNReal.ofReal (∫ x, ‖f x‖ ^ r ∂volume.restrict (Set.Icc a b)) :=
        (ofReal_integral_eq_lintegral_ofReal hpow_int
          (ae_of_all _ hpow_nonneg)).symm
  rw [hlin, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg_of_ae (ae_of_all _ hpow_nonneg))
    (by positivity)]
  congr 1
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

end InfiniteVolume
