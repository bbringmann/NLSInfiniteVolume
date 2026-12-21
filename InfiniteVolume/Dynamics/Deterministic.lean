module

public import InfiniteVolume.Difference.GoodEvent
public import InfiniteVolume.Frozen.Defs.IsPeriodicNLSSolution

import InfiniteVolume.LittlewoodPaley.HolderEstimates
import InfiniteVolume.LittlewoodPaley.Weighted
import InfiniteVolume.LittlewoodPaley.PRWeight
import InfiniteVolume.LittlewoodPaley.Bernstein
import InfiniteVolume.Difference.Iterated

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic difference estimate on the good event

The proof follows the initial-mass, high-frequency, and low-frequency decomposition in the proof
of Theorem 1.1, with the two-sided time estimate `weightedMass_iterated_le` (Deviation 24 in
`docs/ERRATA-AND-DEVIATIONS.md`).

We take `D = 4` and round the frequency up to the next dyadic scale, which changes it by at most
an absolute factor. The low-frequency estimate spends the slack `α < 1/2` to replace
`N ^ (α + 1/2)` by `N`. For the high-frequency remainder, the good-event envelope for the
high-pass input also controls its weighted `L¹` norm, retaining the frequency decay. Both
bounds therefore have more than enough decay for `N ≍ R ^ (1/8)`.

The logarithm in the initial far-tail bound is retained until `initial_scalar_small` absorbs it
using the exponential decay. All thresholds are chosen after the constants and the time grid,
so they are independent of the solutions and of `L`.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma integrable_lpKernel_shift_mul_bdd (N x B : ℝ) (f : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hb : ∀ y, ‖f y‖ ≤ B) :
    Integrable (fun y : ℝ => lpKernel N (x - y) * f y) volume := by
  have hmp : MeasurePreserving (fun y : ℝ => x - y) volume volume :=
    volume.measurePreserving_sub_left x
  have hk : Integrable (fun y : ℝ => lpKernel N (x - y)) volume := by
    have hk0 : Integrable (lpKernel N) (Measure.map (fun y : ℝ => x - y) volume) := by
      rw [hmp.map_eq]
      exact integrable_lpKernel N
    exact (integrable_map_measure hk0.aestronglyMeasurable (by fun_prop)).mp hk0
  exact hk.mul_bdd hf (ae_of_all _ hb)

private lemma lowPass_sub_of_bdd (N : ℝ) (f g : ℝ → ℂ)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume)
    (Bf Bg : ℝ) (hBf : ∀ y, ‖f y‖ ≤ Bf) (hBg : ∀ y, ‖g y‖ ≤ Bg) (x : ℝ) :
    lowPass N (f - g) x = lowPass N f x - lowPass N g x := by
  unfold lowPass
  rw [← integral_sub
    (integrable_lpKernel_shift_mul_bdd N x Bf f hf hBf)
    (integrable_lpKernel_shift_mul_bdd N x Bg g hg hBg)]
  congr 1
  funext y
  simp only [Pi.sub_apply]
  ring

private lemma lpBlock_eq_of_reproducing (k : ℕ) (D : ℝ) (hD : 0 ≤ D)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hw : weightedL1 D f < ⊤) (Bf Bg : ℝ)
    (hBf : ∀ y, ‖f y‖ ≤ Bf) (hBg : ∀ y, ‖lowPass (2 ^ k) f y‖ ≤ Bg)
    (hcg : Continuous (lowPass (2 ^ k) f)) (x : ℝ) :
    lpBlock (k + 2) f x =
      lpBlock (k + 2) (fun y => f y - lowPass (2 ^ k) f y) x := by
  let q : ℝ := 2 ^ k
  let h : ℝ := 2 ^ (k + 1)
  let K : ℝ := 2 ^ (k + 1 + 1)
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hq1 : 1 ≤ q := by dsimp [q]; exact one_le_pow₀ (by norm_num)
  have hqle : 9 / 8 * q ≤ h := by
    dsimp [q, h]
    rw [pow_succ]
    have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
    nlinarith
  have hKle : 9 / 8 * q ≤ K := by
    dsimp [q, K]
    rw [pow_succ, pow_succ]
    have hp : 0 ≤ (2 : ℝ) ^ k := by positivity
    nlinarith
  have hqsm : AEStronglyMeasurable (lowPass q f) volume := hcg.aestronglyMeasurable
  obtain ⟨Cw, hCw, hW⟩ := weightedL1_lowPass_le D hD
  have hqfinite : weightedL1 D (lowPass q f) < ⊤ := by
    have hbound := hW q hq1 f hf
    have htop : ENNReal.ofReal Cw * weightedL1 D f < ⊤ :=
      ENNReal.mul_lt_top (ENNReal.ofReal_lt_top) hw
    exact lt_of_le_of_lt hbound htop
  have hrepK := lowPass_lowPass_of_le q K hqpos hKle D f hf hw x
  have hrepH := lowPass_lowPass_of_le q h hqpos hqle D f hf hw x
  have hsubK := lowPass_sub_of_bdd K f (lowPass q f) hf hqsm Bf Bg hBf hBg x
  have hsubH := lowPass_sub_of_bdd h f (lowPass q f) hf hqsm Bf Bg hBf hBg x
  have hsubK' : lowPass K (fun y => f y - lowPass q f y) x =
      lowPass K f x - lowPass K (lowPass q f) x := hsubK
  have hsubH' : lowPass h (fun y => f y - lowPass q f y) x =
      lowPass h f x - lowPass h (lowPass q f) x := hsubH
  change lowPass K f x - lowPass h f x =
    lowPass K (fun y => f y - lowPass q f y) x -
      lowPass h (fun y => f y - lowPass q f y) x
  rw [hsubK', hsubH', hrepK, hrepH]
  ring

private lemma solution_slab_bound (p L T : ℝ) (hL : 0 < L) (u : C(ℝ × ℝ, ℂ))
    (φ : C(ℝ, ℂ)) (hs : IsPeriodicNLSSolution p L φ u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Set.Icc (-T) T, ∀ x, ‖u (t, x)‖ ≤ B := by
  obtain ⟨B, hB⟩ := exists_bound_of_periodic u (2 * Real.pi * L) (by positivity) hs.1 T
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro t ht x
  exact (hB t ht x).trans (le_max_left _ _)

private lemma halfSolution_periodic_twice (p L : ℝ) (u : C(ℝ × ℝ, ℂ))
    (φ : C(ℝ, ℂ)) (hs : IsPeriodicNLSSolution p (L / 2) φ u) :
    ∀ t x, u (t, x + 2 * Real.pi * L) = u (t, x) := by
  intro t x
  have hperiod := hs.1 t
  rw [show 2 * Real.pi * L = 2 * (2 * Real.pi * (L / 2)) by ring]
  rw [show x + 2 * (2 * Real.pi * (L / 2)) =
    (x + 2 * Real.pi * (L / 2)) + 2 * Real.pi * (L / 2) by ring]
  rw [hperiod, hperiod]

private lemma lowPass_periodic_bound (P N D : ℝ) (hP : 0 < P) (hN : 0 < N)
    (f : ℝ → ℂ) (hf : Continuous f) (hper : ∀ x, f (x + P) = f x)
    (hw : weightedL1 D f < ⊤) : ∃ B : ℝ, ∀ x, ‖lowPass N f x‖ ≤ B := by
  have hfmeas : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hcontD := continuous_lowPassD 0 N hN D f hfmeas hw
  have hcont : Continuous (lowPass N f) := by
    have heq : lowPassD 0 N f = lowPass N f := funext (lowPassD_zero N f)
    rw [← heq]
    exact hcontD
  have hperLP : ∀ x, lowPass N f (x + P) = lowPass N f x := by
    intro x
    rw [← lowPass_comp_add N P f x]
    congr 1
    funext y
    exact hper y
  let v : C(ℝ × ℝ, ℂ) :=
    ⟨fun z => lowPass N f z.2, hcont.comp continuous_snd⟩
  have hvper : ∀ t x, v (t, x + P) = v (t, x) := by
    intro t x
    exact hperLP x
  obtain ⟨B, hB⟩ := exists_bound_of_periodic v P hP hvper 1
  refine ⟨B, ?_⟩
  intro x
  exact hB 0 (by norm_num) x

private lemma eventually_log_rpow_le_rpow (r s : ℝ) (hs : 0 < s) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ r ≤ x ^ s := by
  have hsmall := isLittleO_log_rpow_rpow_atTop r hs
  have hbound := hsmall.bound (by norm_num : 0 < (1 : ℝ))
  have hten : ∀ᶠ x : ℝ in Filter.atTop, (10 : ℝ) ≤ x :=
    Filter.eventually_ge_atTop (10 : ℝ)
  filter_upwards [hbound, hten] with x hx hx10
  have hxpos : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog.le r), Real.norm_of_nonneg
    (Real.rpow_nonneg hxpos.le s), one_mul] using hx

private lemma det_jp_ge_one (x : ℝ) : 1 ≤ jp x := by
  have hsquare : jp x ^ 2 = 1 + x ^ 2 := by
    rw [jp, Real.sq_sqrt]
    positivity
  have hnonneg : 0 ≤ jp x := by unfold jp; positivity
  nlinarith

private lemma initial_sigma_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ S R E B : ℝ, 10 ≤ S → 10 ≤ R → 0 ≤ E → 0 ≤ B →
      ∀ f : ℝ → ℂ, Continuous f →
      (∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ (1 / 2 : ℝ)) →
      (∀ x ∈ Set.Icc (-R ^ 2) (R ^ 2), ‖f x‖ ≤ E) →
      sigmaL2 R (lowPass R f) ≤ ENNReal.ofReal
        (C * (E * R ^ (1 / 2 : ℝ) +
          B * Real.exp (-R / 4) * Real.log (S + R) ^ (1 / 2 : ℝ) +
          B * R ^ (-4 : ℝ) * Real.log S ^ (1 / 2 : ℝ))) := by
  obtain ⟨C₀, hC₀, hzero⟩ := sigmaL2_le_of_norm_le_log 0 (by norm_num)
  obtain ⟨C₁, hC₁, hlog⟩ := sigmaL2_le_of_norm_le_log (1 / 2) (by norm_num)
  obtain ⟨Cw, hCw, hweight⟩ := weightedL1_le_of_norm_le_log 4 (1 / 2)
    (by norm_num) (by norm_num)
  obtain ⟨Cp, hCp, hproj⟩ := sigmaL2_lowPass_le 4 (by norm_num)
  let C := Cp * (C₀ + C₁ + Cw)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro S R E B hS hR hE hB f hf hpoint hlocal
  let I := Set.Icc (-R ^ 2) (R ^ 2)
  let fc := I.indicator f
  let ft := Iᶜ.indicator f
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hcm : AEStronglyMeasurable fc volume := hfm.indicator measurableSet_Icc
  have htm : AEStronglyMeasurable ft volume := hfm.indicator measurableSet_Icc.compl
  have hcentral : ∀ x, ‖fc x‖ ≤ E := by
    intro x
    by_cases hx : x ∈ I
    · simpa only [fc, Set.indicator_of_mem hx] using hlocal x hx
    · simpa only [fc, Set.indicator_of_notMem hx, norm_zero] using hE
  have hcenter := (hzero 10 (by norm_num) R hR E hE fc hcm (by
    intro x
    simpa only [Real.rpow_zero, mul_one] using hcentral x)).1
  simp only [Real.rpow_zero, mul_one] at hcenter
  have hpoint' : ∀ x, ‖f x‖ ≤ B * Real.log (S + R + jp x) ^ (1 / 2 : ℝ) := by
    intro x
    apply (hpoint x).trans
    apply mul_le_mul_of_nonneg_left _ hB
    apply Real.rpow_le_rpow
    · exact (Real.log_pos (by linarith [det_jp_ge_one x])).le
    · apply Real.log_le_log
      · linarith [det_jp_ge_one x]
      · linarith
    · norm_num
  have htail := (hlog S hS R hR B hB f hfm hpoint').2
  have hweight' := hweight S hS B hB f hpoint
  have hsplit : fc + ft = f := by
    funext x
    by_cases hx : x ∈ I <;> simp [fc, ft, hx]
  have htri : sigmaL2 R f ≤ sigmaL2 R fc + sigmaL2 R ft := by
    rw [← hsplit]
    exact eLpNorm_add_le (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hraw := hproj R hR f hfm
  have hbound : sigmaL2 R (lowPass R f) ≤
      ENNReal.ofReal Cp *
        (ENNReal.ofReal (C₀ * E * R ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal (C₁ * B * Real.exp (-R / 4) *
            Real.log (S + R) ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal (R ^ (-4 : ℝ)) *
            ENNReal.ofReal (Cw * B * Real.log S ^ (1 / 2 : ℝ))) := by
    apply hraw.trans
    exact mul_le_mul_of_nonneg_left (add_le_add
      (htri.trans (add_le_add hcenter htail))
      (mul_le_mul_of_nonneg_left hweight' (by positivity))) (by positivity)
  have hlogS : 0 ≤ Real.log S := (Real.log_pos (by linarith)).le
  have hlogSR : 0 ≤ Real.log (S + R) := (Real.log_pos (by linarith)).le
  have hRpos : 0 < R := by linarith
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hRpos.le _),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hCp.le] at hbound
  apply hbound.trans
  apply ENNReal.ofReal_le_ofReal
  dsimp [C]
  have h₁ : 0 ≤ E * R ^ (1 / 2 : ℝ) := by positivity
  have h₂ : 0 ≤ B * Real.exp (-R / 4) * Real.log (S + R) ^ (1 / 2 : ℝ) := by
    positivity
  have h₃ : 0 ≤ B * R ^ (-4 : ℝ) * Real.log S ^ (1 / 2 : ℝ) := by positivity
  nlinarith only [mul_nonneg hC₁.le h₁, mul_nonneg hCw.le h₁,
    mul_nonneg hC₀.le h₂, mul_nonneg hCw.le h₂,
    mul_nonneg hC₀.le h₃, mul_nonneg hC₁.le h₃, hCp.le]

private lemma low_frequency_bound (α : ℝ) (hα0 : 0 ≤ α) (hα : α < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ N R : ℝ, 10 ≤ N → 4 * N ≤ R →
      ∀ f : ℝ → ℂ, Continuous f → weightedL1 4 f < ⊤ →
      holderNorm α (Set.Icc (-N) N) (lowPass N f) ≤
        ENNReal.ofReal (C * N) * sigmaL2 R (lowPass R f) +
          ENNReal.ofReal (C * N ^ (-3 : ℝ)) * weightedL1 4 f := by
  obtain ⟨Cl, hCl, hl⟩ := holderNorm_lowPass_le α hα0 (by linarith) 4 (by norm_num)
  obtain ⟨Cb, hCb, hb⟩ := norm_lowPass_le_local 4 (by norm_num) 2 (by norm_num)
  obtain ⟨Ci, hCi, hi⟩ := localLpNorm_two_le_sigmaL2
  obtain ⟨Cs, hCs, hs⟩ := sigmaL2_lowPass_le_of_le 4 (by norm_num)
  obtain ⟨Cw, hCw, hw⟩ := weightedL1_lowPass_le 4 (by norm_num)
  let A := 2 * Cl * Cb * Ci * Cs
  let E := A + 2 * Cl * Cb * Cw + Cl * Cw
  let C := A + E
  have hA : 0 < A := by dsimp [A]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro N R hN hNR f hf hfinite
  have hNpos : 0 < N := by linarith
  have hNone : 1 ≤ N := by linarith
  have htwo : 1 ≤ 2 * N := by linarith
  have htwo10 : 10 ≤ 2 * N := by linarith
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  let g := lowPass N f
  have hg : Continuous g := by
    have heq : lowPassD 0 N f = g := funext (lowPassD_zero N f)
    rw [← heq]
    exact continuous_lowPassD 0 N hNpos 4 f hfm hfinite
  have hgm : AEStronglyMeasurable g volume := hg.aestronglyMeasurable
  have hrep : lowPass (2 * N) g = g := by
    funext x
    exact lowPass_lowPass_of_le N (2 * N) hNpos (by linarith) 4 f hfm hfinite x
  have hW : weightedL1 4 g ≤ ENNReal.ofReal Cw * weightedL1 4 f :=
    hw N hNone f hfm
  have hscale := hs N R hN hNR f hfm
  have hbern : holderNorm 0 (Set.Icc (-2 * N) (2 * N)) g ≤
      ENNReal.ofReal (Cb * (2 * N) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal Ci * (ENNReal.ofReal Cs *
          (sigmaL2 R (lowPass R f) +
            ENNReal.ofReal (N ^ (-4 : ℝ)) * weightedL1 4 f))) +
      ENNReal.ofReal (Cb * N ^ (-4 : ℝ)) *
        (ENNReal.ofReal Cw * weightedL1 4 f) := by
    rw [holderNorm_zero_eq]
    refine iSup₂_le fun x hx => ?_
    have hx' : x ∈ Set.Icc (-(2 * N)) (2 * N) := by simpa only [neg_mul] using hx
    have h := hb (2 * N) htwo (2 * N) htwo10 g hgm x hx'
    rw [hrep] at h
    have htail : ((2 * N) * (2 * N)) ^ (-4 : ℝ) ≤ N ^ (-4 : ℝ) := by
      apply Real.rpow_le_rpow_of_nonpos hNpos
      · nlinarith
      · norm_num
    have hlocal := hi N hNone g
    have hlocal' : localLpNorm (ENNReal.ofReal 2)
        (Set.Icc (-2 * (2 * N)) (2 * (2 * N))) g ≤
        ENNReal.ofReal Ci * sigmaL2 N g := by
      have hI : Set.Icc (-2 * (2 * N)) (2 * (2 * N)) =
          Set.Icc (-4 * N) (4 * N) := by
        congr 1 <;> ring
      rw [hI, ENNReal.ofReal_ofNat]
      exact hlocal
    exact h.trans (add_le_add
      (mul_le_mul_of_nonneg_left
        (hlocal'.trans (mul_le_mul_of_nonneg_left hscale (by positivity))) (by positivity))
      (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left htail hCb.le))
        hW (by positivity) (by positivity)))
  have hholder := hl N hN (2 * N) htwo g hgm
  rw [hrep] at hholder
  have hpow : (2 * N) ^ α ≤ (2 * N) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le htwo hα.le
  have htail : (N * (2 * N)) ^ (-4 : ℝ) ≤ N ^ (-4 : ℝ) := by
    apply Real.rpow_le_rpow_of_nonpos hNpos
    · nlinarith
    · norm_num
  have hraw : holderNorm α (Set.Icc (-N) N) g ≤
      ENNReal.ofReal (Cl * (2 * N) ^ (1 / 2 : ℝ)) *
        (ENNReal.ofReal (Cb * (2 * N) ^ (1 / 2 : ℝ)) *
          (ENNReal.ofReal Ci * (ENNReal.ofReal Cs *
            (sigmaL2 R (lowPass R f) +
              ENNReal.ofReal (N ^ (-4 : ℝ)) * weightedL1 4 f))) +
          ENNReal.ofReal (Cb * N ^ (-4 : ℝ)) *
            (ENNReal.ofReal Cw * weightedL1 4 f)) +
      ENNReal.ofReal (Cl * N ^ (-4 : ℝ)) *
        (ENNReal.ofReal Cw * weightedL1 4 f) := by
    exact hholder.trans (add_le_add
      (mul_le_mul (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hpow hCl.le)) hbern (by positivity) (by positivity))
      (mul_le_mul (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left htail hCl.le)) hW (by positivity) (by positivity)))
  have hroot : (2 * N) ^ (1 / 2 : ℝ) * (2 * N) ^ (1 / 2 : ℝ) = 2 * N := by
    rw [← Real.rpow_add (by positivity : 0 < 2 * N)]
    norm_num
  have hrootle : (2 * N) ^ (1 / 2 : ℝ) ≤ 2 * N := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le htwo (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hNprod : N * N ^ (-4 : ℝ) = N ^ (-3 : ℝ) := by
    calc
      N * N ^ (-4 : ℝ) = N ^ (1 : ℝ) * N ^ (-4 : ℝ) := by rw [Real.rpow_one]
      _ = N ^ ((1 : ℝ) + -4) := (Real.rpow_add hNpos _ _).symm
      _ = N ^ (-3 : ℝ) := by norm_num
  have hNtail : N ^ (-4 : ℝ) ≤ N ^ (-3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hNone (by norm_num)
  have hcoef : Cl * (2 * N) ^ (1 / 2 : ℝ) *
      (Cb * (2 * N) ^ (1 / 2 : ℝ)) * Ci * Cs = A * N := by
    dsimp [A]
    calc
      _ = Cl * Cb * Ci * Cs *
          ((2 * N) ^ (1 / 2 : ℝ) * (2 * N) ^ (1 / 2 : ℝ)) := by ring
      _ = _ := by rw [hroot]; ring
  have herr : A * N * N ^ (-4 : ℝ) +
      Cl * (2 * N) ^ (1 / 2 : ℝ) * (Cb * N ^ (-4 : ℝ)) * Cw +
      Cl * N ^ (-4 : ℝ) * Cw ≤ E * N ^ (-3 : ℝ) := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrootle (by positivity : 0 ≤ Cl * Cb * Cw))
      (Real.rpow_nonneg hNpos.le (-4))
    have ht := mul_le_mul_of_nonneg_left hNtail (by positivity : 0 ≤ Cl * Cw)
    have hh' : Cl * (2 * N) ^ (1 / 2 : ℝ) * (Cb * N ^ (-4 : ℝ)) * Cw ≤
        2 * Cl * Cb * Cw * N ^ (-3 : ℝ) := by
      calc
        _ = Cl * Cb * Cw * (2 * N) ^ (1 / 2 : ℝ) * N ^ (-4 : ℝ) := by ring
        _ ≤ Cl * Cb * Cw * (2 * N) * N ^ (-4 : ℝ) := hh
        _ = 2 * Cl * Cb * Cw * (N * N ^ (-4 : ℝ)) := by ring
        _ = _ := by rw [hNprod]
    dsimp [E]
    rw [show A * N * N ^ (-4 : ℝ) = A * N ^ (-3 : ℝ) by
      rw [mul_assoc, hNprod]]
    nlinarith only [hh', ht]
  have hnormalized : holderNorm α (Set.Icc (-N) N) g ≤
      ENNReal.ofReal (A * N) * sigmaL2 R (lowPass R f) +
      ENNReal.ofReal (A * N * N ^ (-4 : ℝ) +
        Cl * (2 * N) ^ (1 / 2 : ℝ) * (Cb * N ^ (-4 : ℝ)) * Cw +
        Cl * N ^ (-4 : ℝ) * Cw) * weightedL1 4 f := by
    apply hraw.trans_eq
    rw [← hcoef]
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul]
    ring
  apply hnormalized.trans
  apply add_le_add
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.ofReal_le_ofReal
    dsimp [C]
    nlinarith only [mul_nonneg hE.le hNpos.le]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply ENNReal.ofReal_le_ofReal
    apply herr.trans
    dsimp [C]
    nlinarith only [mul_nonneg hA.le (Real.rpow_nonneg hNpos.le (-3))]

private lemma det_jp_le_one_add_abs (x : ℝ) : jp x ≤ 1 + |x| := by
  have hsquare : jp x ^ 2 = 1 + x ^ 2 := by
    rw [jp, Real.sq_sqrt]
    positivity
  have hnonneg : 0 ≤ jp x := by unfold jp; positivity
  nlinarith [sq_abs x, abs_nonneg x]

private lemma high_frequency_bound (α b B : ℝ) (hα0 : 0 ≤ α) (hα : α < 1)
    (hab : α < b) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ S P : ℝ, 10 ≤ S → 0 < P → ∀ n : ℕ,
      10 ≤ (2 : ℝ) ^ (n + 1) → ∀ f : ℝ → ℂ, Continuous f →
      (∀ x, f (x + P) = f x) → (∃ Bf : ℝ, ∀ x, ‖f x‖ ≤ Bf) →
      weightedL1 4 f < ⊤ →
      (∀ q : ℝ, 1 ≤ q → ∀ x,
        q ^ b * ‖f x - lowPass q f x‖ ≤ B * Real.log (S + jp x) ^ (1 / 2 : ℝ)) →
      holderNorm α (Set.Icc (-((2 : ℝ) ^ (n + 1))) ((2 : ℝ) ^ (n + 1)))
        (highFreq (n + 2) f) ≤ ENNReal.ofReal
        (C * ((2 : ℝ) ^ (n + 1)) ^ (α - b) *
          Real.log (S + 3 * (2 : ℝ) ^ (n + 1)) ^ (1 / 2 : ℝ)) := by
  obtain ⟨Cb, hCb, hblock⟩ := holderNorm_lpBlock_le α hα0 hα 4 (by norm_num)
  obtain ⟨Cw, hCw, hweight⟩ := weightedL1_le_of_norm_le_log 4 (1 / 2)
    (by norm_num) (by norm_num)
  let r := (2 : ℝ) ^ (α - b)
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let A := Cb * (1 + Cw) * B * (4 : ℝ) ^ α
  let C := A * (1 - r)⁻¹ / r
  have hA : 0 < A := by dsimp [A]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro S P hS hP n hN f hf hper hfbound hfinite hdecay
  let N : ℝ := 2 ^ (n + 1)
  let H : ℝ := Real.log (S + 3 * N) ^ (1 / 2 : ℝ)
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hNone : 1 ≤ N := by dsimp [N]; exact one_le_pow₀ (by norm_num)
  have hH : 0 ≤ H := by
    dsimp [H]
    exact Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  obtain ⟨Bf, hBf⟩ := hfbound
  have hlogS : Real.log S ^ (1 / 2 : ℝ) ≤ H := by
    dsimp [H]
    apply Real.rpow_le_rpow (Real.log_pos (by linarith)).le
    · exact Real.log_le_log (by linarith) (by linarith)
    · norm_num
  have hterm (i : ℕ) :
      holderNorm α (Set.Icc (-N) N) (lpBlock (n + 2 + i) f) ≤
        ENNReal.ofReal (A * ((2 : ℝ) ^ n) ^ (α - b) * H * r ^ i) := by
    let k := n + i
    let q : ℝ := 2 ^ k
    let K : ℝ := 2 ^ (k + 2)
    let g := fun x => f x - lowPass q f x
    have hqpos : 0 < q := by dsimp [q]; positivity
    have hqone : 1 ≤ q := by dsimp [q]; exact one_le_pow₀ (by norm_num)
    have hKone : 1 ≤ K := by dsimp [K]; exact one_le_pow₀ (by norm_num)
    have hqinv : q ^ (-b) * q ^ b = 1 := by
      rw [← Real.rpow_add hqpos]
      simp only [neg_add_cancel, Real.rpow_zero]
    have hpoint (x : ℝ) : ‖g x‖ ≤
        B * q ^ (-b) * Real.log (S + jp x) ^ (1 / 2 : ℝ) := by
      have hd := hdecay q hqone x
      calc
        ‖g x‖ = q ^ (-b) * (q ^ b * ‖g x‖) := by rw [← mul_assoc, hqinv, one_mul]
        _ ≤ q ^ (-b) * (B * Real.log (S + jp x) ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hd (Real.rpow_nonneg hqpos.le _)
        _ = _ := by ring
    have hcg : Continuous (lowPass q f) := by
      have heq : lowPassD 0 q f = lowPass q f := funext (lowPassD_zero q f)
      rw [← heq]
      exact continuous_lowPassD 0 q hqpos 4 f hfm hfinite
    obtain ⟨Bg, hBg⟩ := lowPass_periodic_bound P q 4 hP hqpos f hf hper hfinite
    have hgm : AEStronglyMeasurable g volume := (hf.sub hcg).aestronglyMeasurable
    have hreprod : lpBlock (k + 2) f = lpBlock (k + 2) g := by
      funext x
      exact lpBlock_eq_of_reproducing k 4 (by norm_num) f hfm hfinite
        Bf Bg hBf hBg hcg x
    have hlocal : holderNorm 0 (Set.Icc (-2 * N) (2 * N)) g ≤
        ENNReal.ofReal (B * q ^ (-b) * H) := by
      rw [holderNorm_zero_eq]
      refine iSup₂_le fun x hx => ?_
      rw [← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      apply (hpoint x).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      dsimp [H]
      apply Real.rpow_le_rpow (Real.log_pos (by linarith [det_jp_ge_one x])).le
      · apply Real.log_le_log (by linarith [det_jp_ge_one x])
        have hxabs : |x| ≤ 2 * N := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        linarith [det_jp_le_one_add_abs x]
      · norm_num
    have hW : weightedL1 4 g ≤ ENNReal.ofReal (Cw * B * q ^ (-b) * H) := by
      have hw := hweight S hS (B * q ^ (-b)) (by positivity) g hpoint
      apply hw.trans
      apply ENNReal.ofReal_le_ofReal
      have h := mul_le_mul_of_nonneg_left hlogS
        (by positivity : 0 ≤ Cw * (B * q ^ (-b)))
      nlinarith only [h]
    have hk := hblock N hN (k + 2) g hgm
    have htail : (N * K) ^ (-4 : ℝ) ≤ K ^ α := by
      apply (Real.rpow_le_one_of_one_le_of_nonpos
        (one_le_mul_of_one_le_of_one_le hNone hKone) (by norm_num)).trans
      exact Real.one_le_rpow hKone hα0
    have hraw : holderNorm α (Set.Icc (-N) N) (lpBlock (k + 2) f) ≤
        ENNReal.ofReal (Cb * K ^ α) * ENNReal.ofReal (B * q ^ (-b) * H) +
        ENNReal.ofReal (Cb * K ^ α) * ENNReal.ofReal (Cw * B * q ^ (-b) * H) := by
      rw [hreprod]
      exact hk.trans (add_le_add
        (mul_le_mul_of_nonneg_left hlocal (by positivity))
        (mul_le_mul (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left htail hCb.le)) hW (by positivity) (by positivity)))
    have hKq : K = 4 * q := by
      dsimp [K, q]
      rw [pow_add]
      norm_num
      ring
    have hfreq : K ^ α * q ^ (-b) = (4 : ℝ) ^ α * q ^ (α - b) := by
      rw [hKq, Real.mul_rpow (by norm_num) hqpos.le, mul_assoc,
        ← Real.rpow_add hqpos]
      congr 2
    have hqp : q ^ (α - b) = ((2 : ℝ) ^ n) ^ (α - b) * r ^ i := by
      dsimp [q, k]
      rw [pow_add, Real.mul_rpow (by positivity) (by positivity)]
      congr 1
      rw [← Real.rpow_natCast_mul (by norm_num),
        mul_comm (i : ℝ) (α - b), Real.rpow_mul_natCast (by norm_num)]
    have hreal : Cb * K ^ α * (B * q ^ (-b) * H) +
        Cb * K ^ α * (Cw * B * q ^ (-b) * H) =
        A * ((2 : ℝ) ^ n) ^ (α - b) * H * r ^ i := by
      calc
        _ = Cb * (1 + Cw) * B * (K ^ α * q ^ (-b)) * H := by ring
        _ = _ := by rw [hfreq, hqp]; dsimp [A]; ring
    have hidx : n + 2 + i = k + 2 := by dsimp [k]; omega
    rw [hidx]
    apply hraw.trans_eq
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Cb * K ^ α),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ Cb * K ^ α),
      ← ENNReal.ofReal_add (by positivity) (by positivity), hreal]
  have hsum := holderNorm_highFreq_le_tsum_holder α (n + 2) f hf ⟨Bf, hBf⟩
    (Set.Icc (-N) N)
  have hgeosum : (∑' i : ℕ,
      ENNReal.ofReal (A * ((2 : ℝ) ^ n) ^ (α - b) * H * r ^ i)) =
      ENNReal.ofReal (A * ((2 : ℝ) ^ n) ^ (α - b) * H * (1 - r)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (by intro i; positivity)
      ((summable_geometric_of_lt_one hrpos.le hrlt).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one hrpos.le hrlt]
  have hNpower : N ^ (α - b) = ((2 : ℝ) ^ n) ^ (α - b) * r := by
    dsimp [N, r]
    rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
  apply (hsum.trans (tsum_le_tsum hterm)).trans_eq
  rw [hgeosum]
  congr 1
  dsimp [C]
  rw [hNpower]
  field_simp
  ring

private lemma eventually_const_rpow_le (C u v : ℝ) (huv : u < v) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ u ≤ x ^ v := by
  have hlarge := (tendsto_rpow_atTop (by linarith : 0 < v - u)).eventually_ge_atTop C
  filter_upwards [hlarge, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxpos : 0 < x := by linarith
  calc
    C * x ^ u ≤ x ^ (v - u) * x ^ u :=
      mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg hxpos.le _)
    _ = x ^ v := by rw [← Real.rpow_add hxpos]; congr 1; ring

private lemma eventually_log_mul_le (c κ s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log (c * x) ^ κ ≤ x ^ s := by
  have hmul : Filter.Tendsto (fun x : ℝ => c * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hc Filter.tendsto_id
  have hlog := hmul.eventually
    (eventually_log_rpow_le_rpow κ (s / 2) (by linarith))
  have hconst := eventually_const_rpow_le (c ^ (s / 2)) (s / 2) s (by linarith)
  filter_upwards [hlog, hconst, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hcst hx1
  rw [Real.mul_rpow hc.le (by linarith : 0 ≤ x)] at hx
  exact hx.trans hcst

private lemma eventually_monomial_log_le (C c κ u v : ℝ) (hC : 0 ≤ C)
    (hc : 0 < c) (huv : u < v) :
    ∀ᶠ x : ℝ in Filter.atTop, C * x ^ u * Real.log (c * x) ^ κ ≤ x ^ v := by
  let s := (v - u) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hlog := eventually_log_mul_le c κ s hc hs
  have hconst := eventually_const_rpow_le C (u + s) v (by dsimp [s]; linarith)
  filter_upwards [hlog, hconst, Filter.eventually_ge_atTop (1 : ℝ)] with x hl hcst hx1
  have hxpos : 0 < x := by linarith
  calc
    C * x ^ u * Real.log (c * x) ^ κ ≤ C * x ^ u * x ^ s :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = C * x ^ (u + s) := by rw [mul_assoc, Real.rpow_add hxpos]
    _ ≤ x ^ v := hcst

private lemma eventually_exp_neg_quarter_le :
    ∀ᶠ x : ℝ in Filter.atTop, Real.exp (-x / 4) ≤ x ^ (-2 : ℝ) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)
    (-2)).eventuallyLE
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hxpos : 0 < x := by linarith
  simpa only [Real.norm_of_nonneg (Real.exp_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le _),
    show -(1 / 4 : ℝ) * x = -x / 4 by ring] using hx

private lemma initial_scalar_small (C E B : ℝ) (hC : 0 < C) (_hE : 0 ≤ E)
    (hB : 0 ≤ B) :
    ∀ᶠ r : ℝ in Filter.atTop,
      C * (E * r ^ (-4 : ℝ) * r ^ (1 / 2 : ℝ) +
        B * Real.exp (-r / 4) * Real.log (3 * r) ^ (1 / 2 : ℝ) +
        B * r ^ (-4 : ℝ) * Real.log (3 * r) ^ (1 / 2 : ℝ)) ≤ r ^ (-(1 / 4 : ℝ)) := by
  have h₁ := eventually_const_rpow_le (C * E) (-(7 / 2)) (-(1 / 2)) (by norm_num)
  have h₂ := eventually_monomial_log_le (C * B) 3 (1 / 2) (-2) (-(1 / 2))
    (by positivity) (by norm_num) (by norm_num)
  have h₃ := eventually_monomial_log_le (C * B) 3 (1 / 2) (-4) (-(1 / 2))
    (by positivity) (by norm_num) (by norm_num)
  have hsum := eventually_const_rpow_le 3 (-(1 / 2)) (-(1 / 4)) (by norm_num)
  filter_upwards [h₁, h₂, h₃, hsum, eventually_exp_neg_quarter_le,
    Filter.eventually_ge_atTop (1 : ℝ)] with r h₁ h₂ h₃ hsum he hr
  have hrpos : 0 < r := by linarith
  have hprod : r ^ (-4 : ℝ) * r ^ (1 / 2 : ℝ) = r ^ (-(7 / 2 : ℝ)) := by
    rw [← Real.rpow_add hrpos]; congr 1; norm_num
  have htail := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C * B))
    (Real.rpow_nonneg (Real.log_pos (by linarith : 1 < 3 * r)).le (1 / 2))
  have htail' : C * B * Real.exp (-r / 4) * Real.log (3 * r) ^ (1 / 2 : ℝ) ≤
      r ^ (-(1 / 2 : ℝ)) := htail.trans h₂
  have hcenter : C * (E * r ^ (-4 : ℝ) * r ^ (1 / 2 : ℝ)) ≤
      r ^ (-(1 / 2 : ℝ)) := by
    rw [mul_assoc E, hprod]
    simpa only [mul_assoc] using h₁
  nlinarith only [hcenter, htail', h₃, hsum]

private lemma sigma_le_of_mass_le (R A : ℝ) (hR : 0 < R) (hA : 1 ≤ A)
    (f : ℝ → ℂ) (hf : AEStronglyMeasurable f volume)
    (hm : weightedMass R f ≤ ENNReal.ofReal (A * R ^ (-(1 / 2 : ℝ)))) :
    sigmaL2 R (lowPass R f) ≤ ENNReal.ofReal (A * R ^ (-(1 / 4 : ℝ))) := by
  have h := ENNReal.rpow_le_rpow hm (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [weightedMass_eq_sigmaL2_sq R f hf] at h
  have hroot (z : ℝ≥0∞) : (z ^ 2) ^ (1 / 2 : ℝ) = z := by
    simpa only [Nat.cast_ofNat, invOf_eq_inv, one_div] using
      ENNReal.pow_rpow_inv_natCast (by norm_num : (2 : ℕ) ≠ 0) z
  rw [hroot, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow (by linarith : 0 ≤ A) (Real.rpow_nonneg hR.le _),
    ← Real.rpow_mul hR.le] at h
  norm_num only [neg_mul, one_div, inv_mul_eq_div] at h
  apply h.trans
  apply ENNReal.ofReal_le_ofReal
  have hApow : A ^ (1 / 2 : ℝ) ≤ A := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hA (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hexp : (-(1 / 2 : ℝ)) * (1 / 2) = -(1 / 4 : ℝ) := by norm_num
  norm_num at hexp
  convert mul_le_mul_of_nonneg_right hApow
    (Real.rpow_nonneg hR.le (-(1 / 4 : ℝ))) using 1

private lemma final_scalar_small (T e Ch Cl M W : ℝ) (hT : 1 ≤ T)
    (he : 0 < e) (he1 : e ≤ 1) (hCh : 0 ≤ Ch) (hCl : 0 ≤ Cl)
    (hM : 0 ≤ M) (hW : 0 ≤ W) :
    ∀ᶠ r : ℝ in Filter.atTop, ∀ N : ℝ,
      r ^ (1 / 8 : ℝ) ≤ N → N ≤ 2 * r ^ (1 / 8 : ℝ) →
      Ch * N ^ (-e) * Real.log (T + r + 3 * N) ^ (1 / 2 : ℝ) +
        Cl * N * (M * r ^ (-(1 / 4 : ℝ))) +
        Cl * N ^ (-3 : ℝ) * (W * Real.log (T + r) ^ (1 / 2 : ℝ)) ≤
        r ^ (-e / 32) := by
  let c := T + 7
  have hc : 0 < c := by dsimp [c]; linarith
  have h₁ := eventually_monomial_log_le Ch c (1 / 2) (-e / 8) (-e / 16)
    hCh hc (by linarith)
  have h₂ := eventually_const_rpow_le (2 * Cl * M) (-(1 / 8)) (-e / 16) (by linarith)
  have h₃ := eventually_monomial_log_le (Cl * W) c (1 / 2) (-(3 / 8)) (-e / 16)
    (by positivity) hc (by linarith)
  have hsum := eventually_const_rpow_le 3 (-e / 16) (-e / 32) (by linarith)
  filter_upwards [h₁, h₂, h₃, hsum, Filter.eventually_ge_atTop (1 : ℝ)]
    with r h₁ h₂ h₃ hsum hr
  intro N hNlo hNhi
  have hrpos : 0 < r := by linarith
  have hrpow : 1 ≤ r ^ (1 / 8 : ℝ) := Real.one_le_rpow hr (by norm_num)
  have hNpos : 0 < N := by linarith
  have hNr : N ≤ 2 * r := by
    have h := Real.rpow_le_rpow_of_exponent_le hr (by norm_num : (1 / 8 : ℝ) ≤ 1)
    rw [Real.rpow_one] at h
    linarith
  have harg : T + r + 3 * N ≤ c * r := by
    dsimp [c]
    nlinarith only [hNr, mul_nonneg (by linarith : 0 ≤ T) (by linarith : 0 ≤ r - 1)]
  have hlog : Real.log (T + r + 3 * N) ^ (1 / 2 : ℝ) ≤
      Real.log (c * r) ^ (1 / 2 : ℝ) := by
    apply Real.rpow_le_rpow (Real.log_pos (by linarith)).le
    · exact Real.log_le_log (by linarith) harg
    · norm_num
  have hlog' : Real.log (T + r) ^ (1 / 2 : ℝ) ≤
      Real.log (c * r) ^ (1 / 2 : ℝ) := by
    apply Real.rpow_le_rpow (Real.log_pos (by linarith)).le
    · exact Real.log_le_log (by linarith) (by linarith)
    · norm_num
  have hhigh : N ^ (-e) ≤ r ^ (-e / 8) := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hrpos (1 / 8)) hNlo (by linarith : -e ≤ 0)
    rw [← Real.rpow_mul hrpos.le] at hh
    convert hh using 1; congr 1; ring
  have herr : N ^ (-3 : ℝ) ≤ r ^ (-(3 / 8 : ℝ)) := by
    have hh := Real.rpow_le_rpow_of_nonpos
      (Real.rpow_pos_of_pos hrpos (1 / 8)) hNlo (by norm_num : (-3 : ℝ) ≤ 0)
    rw [← Real.rpow_mul hrpos.le] at hh
    convert hh using 1; norm_num
  have hlow : N * r ^ (-(1 / 4 : ℝ)) ≤ 2 * r ^ (-(1 / 8 : ℝ)) := by
    calc
      _ ≤ (2 * r ^ (1 / 8 : ℝ)) * r ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right hNhi (Real.rpow_nonneg hrpos.le _)
      _ = _ := by rw [mul_assoc, ← Real.rpow_add hrpos]; congr 1; norm_num
  have hh : Ch * N ^ (-e) * Real.log (T + r + 3 * N) ^ (1 / 2 : ℝ) ≤
      r ^ (-e / 16) := by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hhigh hCh) hlog
      (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) (by positivity)).trans h₁
  have hl : Cl * N * (M * r ^ (-(1 / 4 : ℝ))) ≤ r ^ (-e / 16) := by
    have h := mul_le_mul_of_nonneg_left hlow (mul_nonneg hCl hM)
    nlinarith only [h, h₂]
  have hw : Cl * N ^ (-3 : ℝ) * (W * Real.log (T + r) ^ (1 / 2 : ℝ)) ≤
      r ^ (-e / 16) := by
    have h := mul_le_mul (mul_le_mul_of_nonneg_left herr (mul_nonneg hCl hW)) hlog'
      (Real.rpow_nonneg (Real.log_pos (by linarith)).le _) (by positivity)
    have h' : Cl * N ^ (-3 : ℝ) * (W * Real.log (T + r) ^ (1 / 2 : ℝ)) ≤
        Cl * W * r ^ (-(3 / 8 : ℝ)) * Real.log (c * r) ^ (1 / 2 : ℝ) := by
      nlinarith only [h]
    exact h'.trans h₃
  nlinarith only [hh, hl, hw, hsum]

private lemma det_log_ge_one (S x : ℝ) (hS : 10 ≤ S) :
    1 ≤ Real.log (S + jp x) := by
  have harg : Real.exp 1 ≤ S + jp x := by
    have hexp := Real.exp_one_lt_three
    linarith [det_jp_ge_one x]
  calc
    1 = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (S + jp x) := Real.log_le_log (Real.exp_pos _) harg

private lemma good_raw_diff_bound (p δ A₀ T R : ℝ) (hp : 3 ≤ p) (hA₀ : 1 ≤ A₀)
    (hT : 1 ≤ T) (hR : 10 ≤ R) (uL uM : C(ℝ × ℝ, ℂ))
    (hg : goodEvent p δ A₀ T R uL uM) (t : ℝ) (ht : t ∈ Set.Icc (-T) T) :
    ∀ x, ‖uL (t, x) - uM (t, x)‖ ≤
      (2 * A₀) * Real.log (T + R + jp x) ^ (1 / 2 : ℝ) := by
  intro x
  have hpow : Real.log (T + R + jp x) ^ (2 / (p + 3)) ≤
      Real.log (T + R + jp x) ^ (1 / 2 : ℝ) := by
    apply Real.rpow_le_rpow_of_exponent_le (det_log_ge_one (T + R) x (by linarith))
    apply (div_le_iff₀ (by linarith : 0 < p + 3)).2
    linarith
  have hL := (hg.1.1 t ht x).trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  have hM := (hg.2.1 t ht x).trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  nlinarith only [norm_sub_le (uL (t, x)) (uM (t, x)), hL, hM]

/-- The deterministic inclusion in the proof of Theorem 1.1, on both time directions. -/
theorem spaceTimeHolderNorm_sub_le_of_goodEvent (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (α : ℝ)
    (hα0 : 0 ≤ α) (hα : α < 1 / 2) (T : ℝ) (hT : 1 ≤ T) (η : ℝ) (hη : 0 < η) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ ≤ min (1 / 20) ((1 / 2 - α) / 4)) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ J : ℕ, 0 < J ∧ ∃ a L₀ : ℝ, 0 < a ∧ 20 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      ∀ (uL uM : C(ℝ × ℝ, ℂ)) (φL φM : C(ℝ, ℂ)), IsPeriodicNLSSolution p L φL uL →
        IsPeriodicNLSSolution p (L / 2) φM uM →
        goodEvent p δ A₀ T ((L ^ (η / 4)) ^ ((2 : ℝ) ^ (-(J : ℝ)))) uL uM →
        holderNorm 0 (Set.Icc (-(L / 2) ^ η) ((L / 2) ^ η)) (fun x ↦ φL x - φM x) ≤
          ENNReal.ofReal (2 * (L / 2) ^ (-η)) →
        spaceTimeHolderNorm α T (Set.Icc (-L ^ a) (L ^ a)) (fun z ↦ uL z - uM z) ≤
          ENNReal.ofReal (L ^ (-a)) := by
  classical
  have hδ20 : δ ≤ 1 / 20 := hδ.trans (min_le_left _ _)
  have hδquarter : δ < 1 / 4 := by linarith
  let b := (1 / 2 : ℝ) - δ
  let e := b - α
  have hab : α < b := by
    have hh := hδ.trans (min_le_right _ _)
    dsimp [b]
    linarith
  have he : 0 < e := by dsimp [e]; linarith
  have he1 : e ≤ 1 := by dsimp [e, b]; linarith
  obtain ⟨A₃, τ₀, hA₃, hτ₀, hiter⟩ :=
    weightedMass_iterated_le p hp3 hp5 δ hδ0 hδ20 A₀ hA₀
  obtain ⟨J, hJlarge⟩ := exists_nat_gt (max 1 (T / τ₀))
  have hJcast : 0 < (J : ℝ) := by linarith [le_max_left 1 (T / τ₀)]
  have hJ : 0 < J := Nat.cast_pos.mp hJcast
  have htime : T / (J : ℝ) ≤ τ₀ := by
    apply (div_le_iff₀ hJcast).2
    have hh := (div_lt_iff₀ hτ₀).mp ((le_max_right 1 (T / τ₀)).trans_lt hJlarge)
    linarith
  let θ : ℝ := ((2 : ℝ) ^ J)⁻¹
  let ρ : ℝ := η / 4 * θ
  let a : ℝ := ρ * e / 64
  let M : ℝ := A₃ ^ (J + 2)
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθle : θ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hM : 1 ≤ M := one_le_pow₀ hA₃
  have hθeq : (2 : ℝ) ^ (-(J : ℝ)) = θ := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  obtain ⟨Bh, hBh, hhighgood⟩ := good_highPass_diff_le p hp3 δ hδ0 hδquarter A₀ hA₀
  obtain ⟨Ch, hCh, hhigh⟩ := high_frequency_bound α b Bh hα0 (by linarith) hab hBh
  obtain ⟨Cl, hCl, hlow⟩ := low_frequency_bound α hα0 hα
  obtain ⟨Ci, hCi, hinit⟩ := initial_sigma_bound
  obtain ⟨Cw, hCw, hweight⟩ := weightedL1_le_of_norm_le_log 4 (1 / 2)
    (by norm_num) (by norm_num)
  let B : ℝ := 2 * A₀
  let E : ℝ := 2 * (2 : ℝ) ^ η
  let W : ℝ := Cw * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hlim₀ := tendsto_rpow_atTop (by linarith : 0 < η / 4)
  have hlim := tendsto_rpow_atTop hρ
  have hstart := hlim₀.eventually (initial_scalar_small Ci E B hCi hE.le hB.le)
  have hfinish := hlim.eventually
    (final_scalar_small T e Ch Cl M W hT he he1 hCh.le hCl.le (by linarith) hW.le)
  have hfreq := hlim.eventually
    (eventually_const_rpow_le 8 (1 / 8) 1 (by norm_num))
  simp only [Real.rpow_one] at hfreq
  have hinc := eventually_const_rpow_le ((2 : ℝ) ^ η) (η / 2) η (by linarith)
  have hNlim := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp hlim
  have hNlarge := hNlim.eventually_ge_atTop (10 : ℝ)
  have hlarge := (Filter.eventually_ge_atTop (20 : ℝ)).and
    ((hlim₀.eventually_ge_atTop 10).and ((hlim₀.eventually_ge_atTop T).and
      ((hlim.eventually_ge_atTop 10).and (hNlarge.and
        (hfreq.and (hinc.and (hstart.and hfinish)))))))
  obtain ⟨Lbase, hlarge⟩ := Filter.eventually_atTop.mp hlarge
  refine ⟨J, hJ, a, max 20 Lbase, ha, le_max_left _ _, ?_⟩
  intro L hL uL uM φL φM hsL hsM hgood hdata
  obtain ⟨hL20, hR₀10, hR₀T, hR10, hNlarge, hfreq, hinc, hstart, hfinish⟩ :=
    hlarge L ((le_max_right 20 Lbase).trans hL)
  let R₀ := L ^ (η / 4)
  let R := L ^ ρ
  let S := T + R
  have hLpos : 0 < L := by linarith
  have hLone : 1 ≤ L := by linarith
  have hR₀pos : 0 < R₀ := by dsimp [R₀]; positivity
  have hRpos : 0 < R := by dsimp [R]; positivity
  have hRone : 1 ≤ R := by linarith
  have hRevent : R₀ ^ θ = R := by
    dsimp [R₀, R, ρ]
    rw [← Real.rpow_mul hLpos.le]
  have hgoodR : goodEvent p δ A₀ T R uL uM := by
    rw [hθeq] at hgood
    change goodEvent p δ A₀ T (R₀ ^ θ) uL uM at hgood
    rw [hRevent] at hgood
    exact hgood
  have hRR₀ : R ≤ R₀ := by
    rw [← hRevent]
    have hh := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ R₀) hθle
    simpa only [Real.rpow_one] using hh
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hSR₀ : S + R₀ ≤ 3 * R₀ := by dsimp [S]; linarith
  have hS₀ : S ≤ 3 * R₀ := by linarith
  have hcentral : R₀ ^ 2 ≤ (L / 2) ^ η := by
    rw [Real.div_rpow hLpos.le (by norm_num)]
    apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ η)).2
    have hR₀sq : R₀ ^ 2 = L ^ (η / 2) := by
      dsimp [R₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      congr 1
      push_cast
      ring
    rw [hR₀sq]
    nlinarith only [hinc]
  have hEeq : 2 * (L / 2) ^ (-η) = E * R₀ ^ (-4 : ℝ) := by
    have hpow : R₀ ^ (-4 : ℝ) = L ^ (-η) := by
      dsimp [R₀]
      rw [← Real.rpow_mul hLpos.le]
      congr 1
      ring
    rw [hpow, Real.div_rpow hLpos.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) η, div_inv_eq_mul]
    dsimp [E]
    ring
  let f₀ := fun x : ℝ => uL (0, x) - uM (0, x)
  have hf₀ : Continuous f₀ :=
    (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hzero : (0 : ℝ) ∈ Set.Icc (-T) T := by constructor <;> linarith
  have hraw₀ : ∀ x, ‖f₀ x‖ ≤ B * Real.log (S + jp x) ^ (1 / 2 : ℝ) :=
    good_raw_diff_bound p δ A₀ T R hp3 hA₀ hT hR10 uL uM hgoodR 0 hzero
  have hlocal₀ : ∀ x ∈ Set.Icc (-R₀ ^ 2) (R₀ ^ 2), ‖f₀ x‖ ≤
      2 * (L / 2) ^ (-η) := by
    intro x hx
    have hx' : x ∈ Set.Icc (-(L / 2) ^ η) ((L / 2) ^ η) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hn : ENNReal.ofReal ‖φL x - φM x‖ ≤
        ENNReal.ofReal (2 * (L / 2) ^ (-η)) := by
      rw [ofReal_norm]
      exact (le_iSup₂_of_le x hx' le_rfl).trans (by
        simpa only [holderNorm_zero_eq] using hdata)
    have he : 0 ≤ 2 * (L / 2) ^ (-η) := by positivity
    have hout := (ENNReal.ofReal_le_ofReal_iff he).mp hn
    simpa only [f₀, hsL.2.1 x, hsM.2.1 x] using hout
  have hsigma₀ : sigmaL2 R₀ (lowPass R₀ f₀) ≤
      ENNReal.ofReal (R₀ ^ (-(1 / 4 : ℝ))) := by
    have h := hinit S R₀ (2 * (L / 2) ^ (-η)) B hS hR₀10 (by positivity)
      hB.le f₀ hf₀ hraw₀ hlocal₀
    apply h.trans
    apply ENNReal.ofReal_le_ofReal
    have hlog₁ : Real.log (S + R₀) ^ (1 / 2 : ℝ) ≤
        Real.log (3 * R₀) ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow (Real.log_pos (by linarith)).le
      · exact Real.log_le_log (by linarith) hSR₀
      · norm_num
    have hlog₂ : Real.log S ^ (1 / 2 : ℝ) ≤
        Real.log (3 * R₀) ^ (1 / 2 : ℝ) := by
      apply Real.rpow_le_rpow (Real.log_pos (by linarith)).le
      · exact Real.log_le_log (by linarith) hS₀
      · norm_num
    apply le_trans _ hstart
    rw [hEeq]
    gcongr
  have hmass₀ : weightedMass R₀ f₀ ≤ ENNReal.ofReal (A₃ * R₀ ^ (-(1 / 2 : ℝ))) := by
    rw [weightedMass_eq_sigmaL2_sq R₀ f₀ hf₀.aestronglyMeasurable]
    calc
      _ ≤ ENNReal.ofReal (R₀ ^ (-(1 / 4 : ℝ))) ^ 2 := by gcongr
      _ = ENNReal.ofReal (R₀ ^ (-(1 / 2 : ℝ))) := by
        rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hR₀pos.le]
        congr 1
        norm_num
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by
        have hh := mul_le_mul_of_nonneg_right hA₃
          (Real.rpow_nonneg hR₀pos.le (-(1 / 2 : ℝ)))
        simpa only [one_mul] using hh)
  have hRpower : R ^ (2 ^ J : ℕ) = R₀ := by
    rw [← hRevent, ← Real.rpow_natCast, ← Real.rpow_mul hR₀pos.le]
    have hexp : θ * ((2 ^ J : ℕ) : ℝ) = 1 := by
      dsimp [θ]
      push_cast
      exact inv_mul_cancel₀ (by positivity)
    rw [hexp, Real.rpow_one]
  have hmass := hiter L hLpos T hT R hR10 J hJ htime uL uM φL φM hsL hsM hgoodR
    (by simpa only [hRpower] using hmass₀)
  obtain ⟨n, hnlo, hnhi⟩ := exists_nat_pow_near
    (Real.one_le_rpow hRone (by norm_num : (0 : ℝ) ≤ 1 / 8)) (by norm_num : (1 : ℝ) < 2)
  let N : ℝ := 2 ^ (n + 1)
  have hNlo : R ^ (1 / 8 : ℝ) ≤ N := hnhi.le
  have hNhi : N ≤ 2 * R ^ (1 / 8 : ℝ) := by dsimp [N]; rw [pow_succ]; linarith
  have hN10 : 10 ≤ N := hNlarge.trans hNlo
  have hNR : 4 * N ≤ R := by linarith
  have hNa : L ^ a ≤ N := by
    apply le_trans _ hNlo
    dsimp [R]
    rw [← Real.rpow_mul hLpos.le]
    apply Real.rpow_le_rpow_of_exponent_le hLone
    dsimp [a]
    nlinarith only [mul_nonneg hρ.le (by linarith : 0 ≤ 8 - e)]
  obtain ⟨BL, hBL0, hBL⟩ := solution_slab_bound p L T hLpos uL φL hsL
  obtain ⟨BM, hBM0, hBM⟩ := solution_slab_bound p (L / 2) T (by positivity) uM φM hsM
  have hMper := halfSolution_periodic_twice p L uM φM hsM
  unfold spaceTimeHolderNorm
  refine iSup₂_le fun t ht => ?_
  let f := fun x : ℝ => uL (t, x) - uM (t, x)
  have hf : Continuous f :=
    (uL.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (uM.continuous.comp (continuous_const.prodMk continuous_id))
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hraw : ∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ (1 / 2 : ℝ) :=
    good_raw_diff_bound p δ A₀ T R hp3 hA₀ hT hR10 uL uM hgoodR t ht
  have hWbound : weightedL1 4 f ≤
      ENNReal.ofReal (W * Real.log (T + R) ^ (1 / 2 : ℝ)) := by
    simpa only [W, S, mul_assoc] using hweight S hS B hB.le f hraw
  have hWfinite : weightedL1 4 f < ⊤ :=
    lt_of_le_of_lt hWbound ENNReal.ofReal_lt_top
  have hper : ∀ x, f (x + 2 * Real.pi * L) = f x := by
    intro x
    dsimp [f]
    rw [hsL.1 t x, hMper t x]
  have hfbound : ∃ Bf : ℝ, ∀ x, ‖f x‖ ≤ Bf :=
    ⟨BL + BM, fun x => (norm_sub_le _ _).trans (add_le_add (hBL t ht x) (hBM t ht x))⟩
  have hh := hhigh S (2 * Real.pi * L) hS (by positivity) n hN10 f hf hper hfbound
    hWfinite (fun q hq x => hhighgood T hT R hR10 uL uM hgoodR t ht q hq x)
  have hσ := sigma_le_of_mass_le R M hRpos hM f hfm (hmass t ht)
  have hl := hlow N R hN10 hNR f hf hWfinite
  have hNpos : 0 < N := by linarith
  have hlogTR : 0 ≤ Real.log (T + R) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have hlogTRN : 0 ≤ Real.log (T + R + 3 * N) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  have hl' : holderNorm α (Set.Icc (-N) N) (lowPass N f) ≤ ENNReal.ofReal
      (Cl * N * (M * R ^ (-(1 / 4 : ℝ))) +
        Cl * N ^ (-3 : ℝ) * (W * Real.log (T + R) ^ (1 / 2 : ℝ))) := by
    apply (hl.trans (add_le_add (mul_le_mul_of_nonneg_left hσ (by positivity))
      (mul_le_mul_of_nonneg_left hWbound (by positivity)))).trans_eq
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul]
  have hsplit : highFreq (n + 2) f + lowPass N f = f := by
    funext x
    simp only [Pi.add_apply, highFreq, lowFreq_succ]
    dsimp [N]
    ring
  have hsum : holderNorm α (Set.Icc (-N) N) f ≤ ENNReal.ofReal
      (Ch * N ^ (-e) * Real.log (T + R + 3 * N) ^ (1 / 2 : ℝ) +
        Cl * N * (M * R ^ (-(1 / 4 : ℝ))) +
        Cl * N ^ (-3 : ℝ) * (W * Real.log (T + R) ^ (1 / 2 : ℝ))) := by
    calc
      _ = holderNorm α (Set.Icc (-N) N) (highFreq (n + 2) f + lowPass N f) :=
        congrArg (holderNorm α (Set.Icc (-N) N)) hsplit.symm
      _ ≤ _ := holderNorm_add_le α _ _ _
      _ ≤ ENNReal.ofReal
          (Ch * N ^ (-e) * Real.log (T + R + 3 * N) ^ (1 / 2 : ℝ)) +
          ENNReal.ofReal (Cl * N * (M * R ^ (-(1 / 4 : ℝ))) +
            Cl * N ^ (-3 : ℝ) * (W * Real.log (T + R) ^ (1 / 2 : ℝ))) := by
        apply add_le_add _ hl'
        simpa only [S, show α - b = -e by dsimp [e]; ring] using hh
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hsmall : holderNorm α (Set.Icc (-N) N) f ≤ ENNReal.ofReal (R ^ (-e / 32)) :=
    hsum.trans (ENNReal.ofReal_le_ofReal (hfinish N hNlo hNhi))
  apply (holderNorm_mono_set α (Set.Icc_subset_Icc (neg_le_neg hNa) hNa) f).trans
    (hsmall.trans _)
  apply ENNReal.ofReal_le_ofReal
  dsimp [R]
  rw [← Real.rpow_mul hLpos.le]
  apply Real.rpow_le_rpow_of_exponent_le hLone
  dsimp [a]
  nlinarith only [mul_pos hρ he]

end InfiniteVolume
