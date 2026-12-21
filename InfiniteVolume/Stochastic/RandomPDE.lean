/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Modified for the NLSInfiniteVolume project (2026): adapted from RegularityStructures
(commit 280380b), files RegularityStructures/PDE/Gronwall.lean;
see THIRD_PARTY/RegularityStructures/RECORD.md.
-/
module

public import InfiniteVolume.Stochastic.LinearRestart
public import InfiniteVolume.Stochastic.Nonlinearity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

import InfiniteVolume.Stochastic.Duhamel
import InfiniteVolume.Stochastic.KatoDuhamel
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.Sequences
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Random PDE with continuous forcing

Local and global mild well-posedness, dissipative bounds, and the periodic solution map
for the random PDE of §4 of `docs/notes/stochastic-heat-langevin.md`.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- Def. S4.2: `v` is a mild solution on `[0, T]` of `∂ₜv = ∂ₓ²v - v - F(v + z)`, `v(0) = φ`, in
the class `C([0, T]; X)`. -/
def IsMildOn (p T : ℝ) (φ : ℝ → ℂ) (z v : ℝ → ℝ → ℂ) : Prop :=
  IsBUCOn T v ∧ ∀ t ∈ Set.Icc 0 T, ∀ x,
    v t x = heatSG 1 t φ x - duhamelD 1 (fun s y ↦ nlsNonlin p (v s y + z s y)) t x

/-- The forcing class `z ∈ C([0, ∞); X)` (Def. S4.2). -/
def IsForcing (z : C(ℝ × ℝ, ℂ)) : Prop := ∀ T, 0 < T → IsBUCOn T (fun t x ↦ z (t, x))

/-- Def. S4.2 on `[0, ∞)`: a global mild remainder, as a clamped continuous field. -/
def IsRemSol (p : ℝ) (φ : C(ℝ, ℂ)) (z v : C(ℝ × ℝ, ℂ)) : Prop :=
  (∀ t x, v (t, x) = v (max t 0, x)) ∧
    ∀ T, 0 < T → IsMildOn p T ⇑φ (fun t x ↦ z (t, x)) (fun t x ↦ v (t, x))

/-- The remainder `v[φ, z]` of Thm. S4.5(a) (junk `0` when there is no unique global mild solution;
never for `φ ∈ X`, `z` a forcing, `existsUnique_isRemSol`). -/
def remSol (p : ℝ) (φ : C(ℝ, ℂ)) (z : C(ℝ × ℝ, ℂ)) : C(ℝ × ℝ, ℂ) := by
  classical
  exact if h : ∃! v, IsRemSol p φ z v then h.exists.choose else 0

/-- The solution map `Ψ_M(φ, z) = v[φ, z] + z` of Thm. S4.5(f) (the same formula for every
volume `M`). -/
def shePsi (p : ℝ) (φ : C(ℝ, ℂ)) (z : C(ℝ × ℝ, ℂ)) : C(ℝ × ℝ, ℂ) := remSol p φ z + z

/-- The extended solution map of [R5]: `Ψ_M(φ, z)` on `C_{per,M} × 𝒵_M`, the constant path `φ`
otherwise (Prop. S6.3, §II.B item 9). -/
def shePsiExt (p M : ℝ) (φ : C(ℝ, ℂ)) (z : C(ℝ × ℝ, ℂ)) : C(ℝ × ℝ, ℂ) := by
  classical
  exact if φ ∈ perSet M ∧ z ∈ linSpace M then shePsi p φ z else constPath φ

/-- The local existence time `τ₀(ρ, ρ_z)` of Prop. S4.3. -/
def mildTime (p ρ ρz : ℝ) : ℝ :=
  min 1 (min ((ρ + 1 + ρz) ^ (-p)) ((2 * p * (ρ + 1 + ρz) ^ (p - 1))⁻¹))

private theorem bucOn_comp {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] {T : ℝ} {u : ℝ → ℝ → E} (hu : IsBUCOn T u)
    (g : E → F) (hg : Continuous g) : IsBUCOn T (fun t x => g (u t x)) := by
  obtain ⟨C, hC⟩ := hu.1
  let B := max C 0
  have hmap : MapsTo (fun q : ℝ × ℝ => u q.1 q.2) (Icc 0 T ×ˢ univ)
      (Metric.closedBall 0 B) := by
    intro q hq
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC q.1 hq.1 q.2).trans (le_max_left C 0)
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) B).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨⟨D, fun t ht x => hD _ (hmap (show (t, x) ∈ _ from ⟨ht, mem_univ x⟩))⟩, ?_⟩
  exact ((isCompact_closedBall (0 : E) B).uniformContinuousOn_of_continuous hg.continuousOn).comp
    hu.2 hmap

private theorem bucOn_pair {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {T : ℝ} {u : ℝ → ℝ → E} {v : ℝ → ℝ → F} (hu : IsBUCOn T u) (hv : IsBUCOn T v) :
    IsBUCOn T (fun t x => (u t x, v t x)) := by
  obtain ⟨C, hC⟩ := hu.1
  obtain ⟨D, hD⟩ := hv.1
  refine ⟨⟨max C D, fun t ht x => max_le_max (hC t ht x) (hD t ht x)⟩, ?_⟩
  rw [uniformContinuousOn_iff_restrict]
  exact (uniformContinuousOn_iff_restrict.mp hu.2).prodMk
    (uniformContinuousOn_iff_restrict.mp hv.2)

private theorem bucOn_add {T : ℝ} {u v : ℝ → ℝ → ℂ}
    (hu : IsBUCOn T u) (hv : IsBUCOn T v) : IsBUCOn T (fun t x => u t x + v t x) :=
  bucOn_comp (bucOn_pair hu hv) (fun q : ℂ × ℂ => q.1 + q.2) (by fun_prop)

private theorem bucOn_neg {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsBUCOn T u) :
    IsBUCOn T (fun t x => -u t x) := bucOn_comp hu (fun z : ℂ => -z) (by fun_prop)

private theorem bucOn_sub {T : ℝ} {u v : ℝ → ℝ → ℂ} (hu : IsBUCOn T u) (hv : IsBUCOn T v) :
    IsBUCOn T (fun t x => u t x - v t x) :=
  bucOn_comp (bucOn_pair hu hv) (fun q : ℂ × ℂ => q.1 - q.2) (by fun_prop)

private theorem bucOn_slice {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsBUCOn T u)
    {t : ℝ} (ht : t ∈ Icc 0 T) : IsBUC (u t) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := hu.1
    exact ⟨C, hC t ht⟩
  · apply uniformContinuousOn_univ.mp
    exact hu.2.comp (uniformContinuous_const.prodMk uniformContinuous_id).uniformContinuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)

private def timeClamp (T s : ℝ) : ℝ := max 0 (min T s)

private theorem timeClamp_mem (T s : ℝ) (hT : 0 ≤ T) : timeClamp T s ∈ Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩

private theorem timeClamp_eq {T s : ℝ} (hs : s ∈ Icc 0 T) : timeClamp T s = s := by
  rw [timeClamp, min_eq_right hs.2, max_eq_right hs.1]

private def slabSection {T : ℝ} (hT : 0 ≤ T) (u : ℝ → ℝ → ℂ) (hu : IsBUCOn T u)
    (s : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (u (timeClamp T s))
    (bucOn_slice hu (timeClamp_mem T s hT)).2.continuous hu.1.choose
    (hu.1.choose_spec _ (timeClamp_mem T s hT))

private theorem continuous_slabSection {T : ℝ} (hT : 0 ≤ T)
    (u : ℝ → ℝ → ℂ) (hu : IsBUCOn T u) : Continuous (slabSection hT u hu) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp hu.2 (ε / 2) (half_pos hε)
  have hclamp : Continuous (timeClamp T) := by unfold timeClamp; fun_prop
  obtain ⟨η, hη, hηclamp⟩ := Metric.continuousAt_iff.mp hclamp.continuousAt δ hδ
  refine ⟨η, hη, fun {v} hv => ?_⟩
  have hh : dist (slabSection hT u hu v) (slabSection hT u hu s) ≤ ε / 2 := by
    apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
    intro x
    exact (hδu (timeClamp T v, x) ⟨timeClamp_mem T v hT, mem_univ x⟩
      (timeClamp T s, x) ⟨timeClamp_mem T s hT, mem_univ x⟩
        (by simpa only [dist_prod_same_right] using hηclamp hv)).le
  exact hh.trans_lt (half_lt_self hε)

private theorem slabSection_apply {T s : ℝ} (hT : 0 ≤ T) (u : ℝ → ℝ → ℂ)
    (hu : IsBUCOn T u) (hs : s ∈ Icc 0 T) (x : ℝ) : slabSection hT u hu s x = u s x := by
  change u (timeClamp T s) x = u s x
  rw [timeClamp_eq hs]

private theorem norm_duhamelD_one_le (T : ℝ) (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G)
    (C : ℝ) (hC : ∀ s ∈ Icc 0 T, ∀ y, ‖G s y‖ ≤ C)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : ‖duhamelD 1 G t x‖ ≤ t * C := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 ⟨le_rfl, ht.1.trans ht.2⟩ 0)
  unfold duhamelD
  have hb (s : ℝ) (hs : s ∈ uIoc 0 t) : ‖heatSG 1 (t - s) (G s) x‖ ≤ C := by
    rw [uIoc_of_le ht.1] at hs
    have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hh := norm_heatSG_le 1 (t - s) (sub_nonneg.mpr hs.2) (G s)
      (bucOn_slice hG hsT).2.continuous C (hC s hsT) x
    have hExp : Real.exp (-(1 : ℝ) * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hs.2])
    exact hh.trans ((mul_le_mul_of_nonneg_right hExp hC0).trans_eq (one_mul C))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const hb
  rw [sub_zero, abs_of_nonneg ht.1] at hh
  exact hh.trans_eq (mul_comm C t)

private abbrev Slab (T : ℝ) := {q : ℝ × ℝ // q ∈ Icc 0 T ×ˢ (univ : Set ℝ)}

private def restrictSlab {T : ℝ} (u : ℝ → ℝ → ℂ) (hu : IsBUCOn T u) : Slab T →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun q => u q.1.1 q.1.2)
    hu.2.continuousOn.domRestrict hu.1.choose (fun q => hu.1.choose_spec q.1.1 q.2.1 q.1.2)

private def extendSlab {T : ℝ} (hT : 0 ≤ T) (u : Slab T →ᵇ ℂ) : ℝ → ℝ → ℂ :=
  fun t x => u ⟨(timeClamp T t, x), ⟨timeClamp_mem T t hT, mem_univ x⟩⟩

private theorem extendSlab_buc {T : ℝ} (hT : 0 ≤ T) (u : Slab T →ᵇ ℂ)
    (hu : UniformContinuous u) : IsBUCOn T (extendSlab hT u) := by
  refine ⟨⟨‖u‖, fun _ _ _ => BoundedContinuousFunction.norm_coe_le_norm u _⟩, ?_⟩
  rw [uniformContinuousOn_iff_restrict]
  have he : (Icc 0 T ×ˢ (univ : Set ℝ)).domRestrict
      (fun q => extendSlab hT u q.1 q.2) = u := by
    funext q
    change u ⟨(timeClamp T q.1.1, q.1.2), _⟩ = u q
    congr 1
    exact Subtype.ext (by simp only [timeClamp_eq q.2.1])
  rw [he]
  exact hu

private theorem restrictSlab_uc {T : ℝ} (u : ℝ → ℝ → ℂ) (hu : IsBUCOn T u) :
    UniformContinuous (restrictSlab u hu) := uniformContinuousOn_iff_restrict.mp hu.2

private theorem closed_uniform_ball (T R : ℝ) : IsClosed
    {u : Slab T →ᵇ ℂ | UniformContinuous u ∧ ‖u‖ ≤ R} := by
  have hUC : IsClosed {u : Slab T →ᵇ ℂ | UniformContinuous u} := by
    apply IsSeqClosed.isClosed
    intro f u hf hlim
    have hh := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
    exact hh.uniformContinuous (Filter.Eventually.of_forall hf).frequently
  exact hUC.inter (isClosed_le continuous_norm continuous_const)

private theorem mildTime_bounds (p ρ ρz T : ℝ) (hp : 1 < p) (hρ : 0 ≤ ρ) (hρz : 0 ≤ ρz)
    (hT : 0 < T) :
    let τ := min T (mildTime p ρ ρz)
    0 < τ ∧ τ ≤ T ∧ τ * (ρ + 1 + ρz) ^ p ≤ 1 ∧
      τ * (p * (ρ + 1 + ρz) ^ (p - 1)) ≤ 1 / 2 := by
  dsimp only
  let B := ρ + 1 + ρz
  have hB : 0 < B := by dsimp only [B]; linarith
  have hBp : 0 < B ^ p := Real.rpow_pos_of_pos hB _
  have hL : 0 < 2 * p * B ^ (p - 1) := by positivity
  have hτ : 0 < min T (mildTime p ρ ρz) := by
    apply lt_min hT
    exact lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos hB _) (inv_pos.mpr hL))
  refine ⟨hτ, min_le_left _ _, ?_, ?_⟩
  · have hh : min T (mildTime p ρ ρz) ≤ B ^ (-p) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hmul := mul_le_mul_of_nonneg_right hh hBp.le
    rw [Real.rpow_neg hB.le, inv_mul_cancel₀ hBp.ne'] at hmul
    exact hmul
  · have hh : min T (mildTime p ρ ρz) ≤ (2 * p * B ^ (p - 1))⁻¹ :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_right hh hL.le
    rw [inv_mul_cancel₀ hL.ne'] at hmul
    nlinarith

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

private theorem heatSG_real_mul (b t C : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    heatSG b t (fun y => C * f y) x = C * heatSG b t f x := by
  unfold heatSG
  split_ifs
  · simp only [smul_eq_mul]
    simp_rw [mul_left_comm _ C]
    exact integral_const_mul C _
  · rfl

private theorem duhamelD_real_mul (b C : ℝ) (G : ℝ → ℝ → ℝ) (t x : ℝ) :
    duhamelD b (fun s y => C * G s y) t x = C * duhamelD b G t x := by
  unfold duhamelD
  simp_rw [heatSG_real_mul]
  exact intervalIntegral.integral_const_mul C _

private theorem heatSG_real_const (b t C : ℝ) (ht : 0 ≤ t) (x : ℝ) :
    heatSG b t (fun _ => C) x = Real.exp (-b * t) * C := by
  obtain hp | he := lt_or_eq_of_le ht
  · rw [heatSG, ite_eq_left hp]
    simp only [smul_eq_mul]
    have hfun : (fun y => Real.exp (-b * t) * gaussKer t (x - y) * C) =
        fun y => (Real.exp (-b * t) * C) * gaussKer t (x - y) := by funext y; ring
    rw [hfun, integral_const_mul, integral_sub_left_eq_self,
      (gaussKer_spec t t hp hp).2.1, mul_one]
  · rw [← he]
    simp only [heatSG, lt_self_iff_false, ↓reduceIte, mul_zero,
      Real.exp_zero, one_mul]

private theorem duhamelD_two_const_le (C t : ℝ) (hC : 0 ≤ C) (ht : 0 ≤ t) (x : ℝ) :
    duhamelD 2 (fun _ _ => C) t x ≤ C / 2 := by
  have he : duhamelD 2 (fun _ _ => C) t x =
      (∫ r in (0 : ℝ)..t, Real.exp (-2 * r)) * C := by
    unfold duhamelD
    calc
      _ = ∫ s in (0 : ℝ)..t, Real.exp (-2 * (t - s)) * C := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact heatSG_real_const 2 (t - s) C (sub_nonneg.mpr hs.2) x
      _ = (∫ s in (0 : ℝ)..t, Real.exp (-2 * (t - s))) * C :=
        intervalIntegral.integral_mul_const C _
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_left (fun r : ℝ => Real.exp (-2 * r)) t]
        simp only [sub_self, sub_zero]
  have hd (r : ℝ) : HasDerivAt (fun s : ℝ => -Real.exp (-2 * s) / 2) (Real.exp (-2 * r)) r := by
    have hh := ((hasDerivAt_id r).const_mul (-2)).exp.neg.div_const 2
    simp only [id_eq, mul_one] at hh
    convert hh using 1
    ring
  have hint :=
    (show Continuous (fun r : ℝ => Real.exp (-2 * r)) from by fun_prop).intervalIntegrable
    (μ := volume) 0 t
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) hint
  simp only [mul_zero, Real.exp_zero] at hFTC
  rw [he, hFTC]
  have hexp := mul_nonneg (Real.exp_pos (-2 * t)).le hC
  nlinarith

/-- Lemma S4.4 (a priori bound from the Kato–Duhamel inequality). -/
theorem IsMildOn.norm_sq_le (p T : ℝ) (hp : 1 < p) (hT : 0 < T) (φ : ℝ → ℂ) (hφ : IsBUC φ)
    (z v : ℝ → ℝ → ℂ) (hz : IsBUCOn T z) (hv : IsMildOn p T φ z v) (t : ℝ)
    (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    ‖v t x‖ ^ 2 ≤ heatSG 2 t (fun y ↦ ‖φ y‖ ^ 2) x +
      2 ^ (p + 1) * duhamelD 2 (fun s y ↦ ‖z s y‖ ^ (p + 1)) t x := by
  let F : ℝ → ℝ → ℂ := fun s y => nlsNonlin p (v s y + z s y)
  have hF : IsBUCOn T F := isBUCOn_nlsNonlin_comp p T hp _ (bucOn_add hv.1 hz)
  have hΓ := bucOn_neg hF
  let r : ℝ → ℝ → ℂ := fun s y => heatSG 1 s φ y + duhamelD 1 (fun u w => -F u w) s y
  have hr : IsBUCOn T r := bucOn_add (hφ.isBUCOn_heatSG 1 T) (isBUCOn_duhamelD hΓ 1)
  have he (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : r s y = v s y := by
    dsimp only [r]
    rw [duhamelD_neg, ← sub_eq_add_neg]
    exact (hv.2 s hs y).symm
  let H : ℝ → ℝ → ℝ := fun s y => 2 * (starRingEnd ℂ (r s y) * (-F s y)).re
  let B : ℝ → ℝ → ℝ := fun s y => 2 ^ (p + 1) * ‖z s y‖ ^ (p + 1)
  have hH : IsBUCOn T H := bucOn_comp (bucOn_pair hr hΓ)
    (fun q : ℂ × ℂ => 2 * (starRingEnd ℂ q.1 * q.2).re) (by fun_prop)
  have hB : IsBUCOn T B := bucOn_comp hz
    (fun w : ℂ => 2 ^ (p + 1) * ‖w‖ ^ (p + 1))
    (continuous_const.mul ((Real.continuous_rpow_const (by linarith : 0 ≤ p + 1)).comp
      continuous_norm))
  have hHB (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : H s y ≤ B s y := by
    have hd := nlsNonlin_dissipative p hp (v s y) (z s y)
    have hdrop : 0 ≤ (2 : ℝ) ^ (-p) * ‖v s y‖ ^ (p + 1) := by positivity
    dsimp only [H, B, F]
    rw [he s hs y, mul_neg, Complex.neg_re]
    linarith
  have hk := kato_duhamel 1 T hT φ (fun s y => -F s y) hφ hΓ t ht x
  simp only [mul_one] at hk
  change ‖r t x‖ ^ 2 ≤ heatSG 2 t (fun y => ‖φ y‖ ^ 2) x + duhamelD 2 H t x at hk
  rw [he t ht x] at hk
  calc
    _ ≤ heatSG 2 t (fun y => ‖φ y‖ ^ 2) x + duhamelD 2 H t x := hk
    _ ≤ heatSG 2 t (fun y => ‖φ y‖ ^ 2) x + duhamelD 2 B t x :=
      add_le_add_right (duhamelD_mono 2 T H B hH hB hHB t ht x) _
    _ = _ := by rw [duhamelD_real_mul]

/-- Lemma S4.4, sup form: `‖v(t)‖² ≤ ‖φ‖² + 2^p‖z‖_t^{p+1}`. -/
theorem IsMildOn.norm_sq_le_sup (p T ρ ρz : ℝ) (hp : 1 < p) (hT : 0 < T) (φ : ℝ → ℂ)
    (hφ : IsBUC φ) (z v : ℝ → ℝ → ℂ) (hz : IsBUCOn T z) (hv : IsMildOn p T φ z v)
    (hφρ : ∀ x, ‖φ x‖ ≤ ρ) (hzρ : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖z t x‖ ≤ ρz) (t : ℝ)
    (ht : t ∈ Set.Icc 0 T) (x : ℝ) : ‖v t x‖ ^ 2 ≤ ρ ^ 2 + 2 ^ p * ρz ^ (p + 1) := by
  have hρ : 0 ≤ ρ := (norm_nonneg (φ 0)).trans (hφρ 0)
  have hρz : 0 ≤ ρz := (norm_nonneg (z 0 0)).trans (hzρ 0 ⟨le_rfl, hT.le⟩ 0)
  have hpow : 0 ≤ ρz ^ (p + 1) := Real.rpow_nonneg hρz _
  have hSG : heatSG 2 t (fun y => ‖φ y‖ ^ 2) x ≤ ρ ^ 2 := by
    have hh := norm_heatSG_le 2 t ht.1 (fun y => ‖φ y‖ ^ 2)
      (hφ.2.continuous.norm.pow 2) (ρ ^ 2) (fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hφρ y) 2) x
    have hExp : Real.exp (-(2 : ℝ) * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [ht.1])
    exact (le_abs_self _).trans (hh.trans ((mul_le_mul_of_nonneg_right hExp (sq_nonneg ρ)).trans_eq
      (one_mul _)))
  have hZ : IsBUCOn T (fun s y => ‖z s y‖ ^ (p + 1)) := bucOn_comp hz
    (fun w : ℂ => ‖w‖ ^ (p + 1)) ((Real.continuous_rpow_const (by linarith : 0 ≤ p + 1)).comp
      continuous_norm)
  have hConst : IsBUCOn T (fun _ _ => ρz ^ (p + 1)) :=
    ⟨⟨|ρz ^ (p + 1)|, fun _ _ _ => le_rfl⟩, uniformContinuous_const.uniformContinuousOn⟩
  have hD := duhamelD_mono 2 T _ _ hZ hConst
    (fun s hs y => Real.rpow_le_rpow (norm_nonneg _) (hzρ s hs y) (by linarith)) t ht x
  have hD' := hD.trans (duhamelD_two_const_le (ρz ^ (p + 1)) t hpow ht.1 x)
  have hcoef : (2 : ℝ) ^ (p + 1) = 2 ^ p * 2 := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have hK := mul_le_mul_of_nonneg_left hD'
    (show 0 ≤ (2 : ℝ) ^ (p + 1) from Real.rpow_nonneg (by norm_num) _)
  have hh := hv.norm_sq_le p T hp hT φ hφ z v hz t ht x
  rw [hcoef] at hh hK
  nlinarith

private theorem continuousOn_heatSG_forcing (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (G : ℝ → ℝ → ℂ) (hG : IsBUCOn T G) (x : ℝ) :
    ContinuousOn (fun s => heatSG b (t - s) (G s) x) (Icc 0 t) := by
  intro s₀ hs₀
  have hs₀T : s₀ ∈ Icc 0 T := ⟨hs₀.1, hs₀.2.trans ht.2⟩
  have hfix : ContinuousOn (fun s => heatSG b (t - s) (G s₀) x) (Icc 0 t) := by
    exact ((bucOn_slice hG hs₀T).isBUCOn_heatSG b T).2.continuousOn.comp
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
  have hslice := bucOn_slice hG hsT
  have hslice₀ := bucOn_slice hG hs₀T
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

private theorem duhamelD_sub (b T t : ℝ) (ht : t ∈ Icc 0 T)
    (F G : ℝ → ℝ → ℂ) (hF : IsBUCOn T F) (hG : IsBUCOn T G) (x : ℝ) :
    duhamelD b (fun s y => F s y - G s y) t x = duhamelD b F t x - duhamelD b G t x := by
  have hi (H : ℝ → ℝ → ℂ) (hH : IsBUCOn T H) :
      IntervalIntegrable (fun s => heatSG b (t - s) (H s) x) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.1]
    exact continuousOn_heatSG_forcing b T t ht H hH x
  unfold duhamelD
  rw [← intervalIntegral.integral_sub (hi F hF) (hi G hG)]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  have hsT : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hFs := bucOn_slice hF hsT
  have hGs := bucOn_slice hG hsT
  have he := congrFun (heatSG_sub b (t - s) (F s) (G s)
    hFs.2.continuous hGs.2.continuous hFs.1 hGs.1) x
  simpa only [Pi.sub_def] using he

open Real in
private theorem gronwall_integral {φ : ℝ → ℝ} {a b T : ℝ} (hφ : Continuous φ)
    (hb : 0 ≤ b) (h : ∀ t ∈ Icc 0 T, φ t ≤ a + b * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ a * exp (b * t) := by
  set Ψ : ℝ → ℝ := fun t => a + b * ∫ s in (0 : ℝ)..t, φ s with hΨ
  set K : ℝ → ℝ := fun t => exp (-(b * t)) * Ψ t with hK
  have hprim : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, φ s) (φ t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable 0 t)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  have hΨd : ∀ t, HasDerivAt Ψ (b * φ t) t := fun t => (hprim t).const_mul b |>.const_add a
  have hKd : ∀ t, HasDerivAt K (exp (-(b * t)) * (-b) * Ψ t + exp (-(b * t)) * (b * φ t)) t := by
    intro t
    have he : HasDerivAt (fun t => exp (-(b * t))) (exp (-(b * t)) * (-b)) t := by
      have := ((hasDerivAt_id t).const_mul b).neg.exp
      simpa using this
    exact he.mul (hΨd t)
  have hanti : AntitoneOn K (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t _ => (hKd t).continuousAt.continuousWithinAt)
      (fun t _ => (hKd t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hKd t).deriv]
    have hle : φ t ≤ Ψ t := h t (Ioo_subset_Icc_self ht)
    have hpos : 0 < exp (-(b * t)) := exp_pos _
    have : exp (-(b * t)) * (-b) * Ψ t + exp (-(b * t)) * (b * φ t)
        = exp (-(b * t)) * (b * (φ t - Ψ t)) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (mul_nonpos_of_nonneg_of_nonpos hb (by linarith))
  intro t ht
  have hT : (0 : ℝ) ≤ T := ht.1.trans ht.2
  have hK0 : K 0 = a := by simp [hK, hΨ]
  have hKt : K t ≤ a := hK0 ▸ hanti ⟨le_rfl, hT⟩ ht ht.1
  have hΨt : Ψ t ≤ a * exp (b * t) := by
    have hpos : 0 < exp (-(b * t)) := exp_pos _
    have h1 : exp (-(b * t)) * Ψ t ≤ a := hKt
    have h2 : Ψ t = exp (b * t) * (exp (-(b * t)) * Ψ t) := by
      rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
    rw [h2, mul_comm a]
    exact mul_le_mul_of_nonneg_left h1 (exp_pos _).le
  exact (h t ht).trans hΨt

/-- Prop. S4.3 (uniqueness, Gronwall). -/
theorem isMildOn_unique (p T : ℝ) (hp : 1 < p) (hT : 0 < T) (φ : ℝ → ℂ) (z v w : ℝ → ℝ → ℂ)
    (hz : IsBUCOn T z) (hv : IsMildOn p T φ z v) (hw : IsMildOn p T φ z w) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, v t x = w t x := by
  obtain ⟨Cv, hCv⟩ := hv.1.1
  obtain ⟨Cw, hCw⟩ := hw.1.1
  obtain ⟨Cz, hCz⟩ := hz.1
  let B := max Cv 0 + max Cw 0 + max Cz 0 + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  let Λ := p * B ^ (p - 1)
  have hΛ : 0 ≤ Λ := mul_nonneg (by linarith) (Real.rpow_nonneg hB _)
  have hdiff := bucOn_sub hv.1 hw.1
  let e : ℝ → ℝ := fun s => ‖slabSection hT.le (fun t x => v t x - w t x) hdiff s‖
  have hecont : Continuous e := (continuous_slabSection hT.le _ hdiff).norm
  have he0 (s : ℝ) : 0 ≤ e s := norm_nonneg _
  have hepoint (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : ‖v s y - w s y‖ ≤ e s := by
    have hh := BoundedContinuousFunction.norm_coe_le_norm (slabSection hT.le _ hdiff s) y
    rwa [slabSection_apply hT.le _ hdiff hs y] at hh
  let Fv : ℝ → ℝ → ℂ := fun s y => nlsNonlin p (v s y + z s y)
  let Fw : ℝ → ℝ → ℂ := fun s y => nlsNonlin p (w s y + z s y)
  have hFv : IsBUCOn T Fv := isBUCOn_nlsNonlin_comp p T hp _ (bucOn_add hv.1 hz)
  have hFw : IsBUCOn T Fw := isBUCOn_nlsNonlin_comp p T hp _ (bucOn_add hw.1 hz)
  have hFd := bucOn_sub hFv hFw
  have hFbound (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : ‖Fv s y - Fw s y‖ ≤ Λ * e s := by
    have hvB : ‖v s y + z s y‖ ≤ B := by
      have hh := (norm_add_le (v s y) (z s y)).trans (add_le_add (hCv s hs y) (hCz s hs y))
      dsimp only [B]
      linarith [le_max_left Cv 0, le_max_left Cz 0, le_max_right Cw 0]
    have hwB : ‖w s y + z s y‖ ≤ B := by
      have hh := (norm_add_le (w s y) (z s y)).trans (add_le_add (hCw s hs y) (hCz s hs y))
      dsimp only [B]
      linarith [le_max_left Cw 0, le_max_left Cz 0, le_max_right Cv 0]
    have hcoeff : p * max ‖v s y + z s y‖ ‖w s y + z s y‖ ^ (p - 1) ≤ Λ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg _)) (max_le hvB hwB) (by linarith)
    have hn := norm_nlsNonlin_sub_le_max p hp (v s y + z s y) (w s y + z s y)
    rw [add_sub_add_right_eq_sub] at hn
    exact hn.trans (mul_le_mul hcoeff (hepoint s hs y) (norm_nonneg _) hΛ)
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
      ‖v t x - w t x‖ ≤ Λ * ∫ s in (0 : ℝ)..t, e s := by
    have heq : v t x - w t x = -duhamelD 1 (fun s y => Fv s y - Fw s y) t x := by
      rw [duhamelD_sub 1 T t ht Fv Fw hFv hFw x, hv.2 t ht x, hw.2 t ht x]
      dsimp only [Fv, Fw]
      ring
    rw [heq, norm_neg]
    unfold duhamelD
    calc
      _ ≤ ∫ s in (0 : ℝ)..t, Λ * e s := by
        apply intervalIntegral.norm_integral_le_of_norm_le ht.1
          (ae_of_all _ fun s hs => ?_) ((continuous_const.mul hecont).intervalIntegrable 0 t)
        have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
        have hslice := bucOn_slice hFd hsT
        have hh := norm_heatSG_le 1 (t - s) (sub_nonneg.mpr hs.2)
          (fun y => Fv s y - Fw s y) hslice.2.continuous (Λ * e s) (hFbound s hsT) x
        have hExp : Real.exp (-(1 : ℝ) * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [hs.2])
        exact hh.trans ((mul_le_mul_of_nonneg_right hExp (mul_nonneg hΛ (he0 s))).trans_eq
          (one_mul _))
      _ = _ := intervalIntegral.integral_const_mul Λ _
  have heint (t : ℝ) (ht : t ∈ Icc 0 T) : e t ≤ Λ * ∫ s in (0 : ℝ)..t, e s := by
    have hnonneg : 0 ≤ Λ * ∫ s in (0 : ℝ)..t, e s :=
      mul_nonneg hΛ (intervalIntegral.integral_nonneg ht.1 fun s _ => he0 s)
    apply (BoundedContinuousFunction.norm_le hnonneg).mpr
    intro x
    rw [slabSection_apply hT.le _ hdiff ht x]
    exact hpoint t ht x
  have hezero := gronwall_integral (a := 0) hecont hΛ (fun t ht => by
    simpa only [zero_add] using heint t ht)
  intro t ht x
  have hle : e t ≤ 0 := by simpa only [zero_mul] using hezero t ht
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ((hepoint t ht x).trans hle) (norm_nonneg _)))

/-- Prop. S4.3 (local existence by Picard iteration). -/
theorem exists_isMildOn_local (p ρ ρz T : ℝ) (hp : 1 < p) (hρ : 0 ≤ ρ) (hρz : 0 ≤ ρz)
    (hT : 0 < T) (φ : ℝ → ℂ) (hφ : IsBUC φ) (hφρ : ∀ x, ‖φ x‖ ≤ ρ) (z : ℝ → ℝ → ℂ)
    (hz : IsBUCOn T z) (hzρ : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖z t x‖ ≤ ρz) :
    ∃ v, IsMildOn p (min T (mildTime p ρ ρz)) φ z v ∧
      ∀ t ∈ Set.Icc 0 (min T (mildTime p ρ ρz)), ∀ x, ‖v t x‖ ≤ ρ + 1 := by
  let τ := min T (mildTime p ρ ρz)
  obtain ⟨hτ, hτT, hτP, hτL⟩ := mildTime_bounds p ρ ρz T hp hρ hρz hT
  change 0 < τ at hτ
  let B := ρ + 1 + ρz
  let L := p * B ^ (p - 1)
  have hB : 0 < B := by dsimp only [B]; linarith
  have hBp : 0 ≤ B ^ p := Real.rpow_nonneg hB.le _
  have hL : 0 ≤ L := mul_nonneg (by linarith) (Real.rpow_nonneg hB.le _)
  have hR : 0 ≤ ρ + 1 := by linarith
  have hzτ : IsBUCOn τ z := by
    rcases hz.1 with ⟨C, hC⟩
    exact ⟨⟨C, fun s hs => hC s ⟨hs.1, hs.2.trans hτT⟩⟩,
      hz.2.mono (Set.prod_mono_left (Icc_subset_Icc_right hτT))⟩
  let D : Set (Slab τ →ᵇ ℂ) := {u | UniformContinuous u ∧ ‖u‖ ≤ ρ + 1}
  have hD : IsClosed D := closed_uniform_ball τ (ρ + 1)
  let : CompleteSpace D := @IsClosed.completeSpace_coe _ _ _ D hD
  let : Nonempty D := ⟨⟨0, ⟨uniformContinuous_const, by simpa only [norm_zero] using hR⟩⟩⟩
  let E : D → ℝ → ℝ → ℂ := fun u => extendSlab hτ.le u.1
  have hE (u : D) : IsBUCOn τ (E u) := extendSlab_buc hτ.le u.1 u.2.1
  have hEb (u : D) (s y : ℝ) : ‖E u s y‖ ≤ ρ + 1 :=
    (BoundedContinuousFunction.norm_coe_le_norm u.1 _).trans u.2.2
  let F : D → ℝ → ℝ → ℂ := fun u s y => nlsNonlin p (E u s y + z s y)
  have hF (u : D) : IsBUCOn τ (F u) :=
    isBUCOn_nlsNonlin_comp p τ hp _ (bucOn_add (hE u) hzτ)
  have hEz (u : D) (s : ℝ) (hs : s ∈ Icc 0 τ) (y : ℝ) : ‖E u s y + z s y‖ ≤ B := by
    exact (norm_add_le _ _).trans (add_le_add (hEb u s y) (hzρ s ⟨hs.1, hs.2.trans hτT⟩ y))
  have hFb (u : D) (s : ℝ) (hs : s ∈ Icc 0 τ) (y : ℝ) : ‖F u s y‖ ≤ B ^ p := by
    rw [norm_nlsNonlin p hp.le]
    exact Real.rpow_le_rpow (norm_nonneg _) (hEz u s hs y) (by linarith)
  let Φ : D → ℝ → ℝ → ℂ := fun u s y => heatSG 1 s φ y - duhamelD 1 (F u) s y
  have hΦ (u : D) : IsBUCOn τ (Φ u) :=
    bucOn_sub (hφ.isBUCOn_heatSG 1 τ) (isBUCOn_duhamelD (hF u) 1)
  have hΦb (u : D) (s : ℝ) (hs : s ∈ Icc 0 τ) (y : ℝ) : ‖Φ u s y‖ ≤ ρ + 1 := by
    have hSG := norm_heatSG_le 1 s hs.1 φ hφ.2.continuous ρ hφρ y
    have hExp : Real.exp (-(1 : ℝ) * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hSG' : ‖heatSG 1 s φ y‖ ≤ ρ :=
      hSG.trans ((mul_le_mul_of_nonneg_right hExp hρ).trans_eq (one_mul ρ))
    have hDuh := norm_duhamelD_one_le τ (F u) (hF u) (B ^ p) (hFb u) s hs y
    have hTime := (mul_le_mul_of_nonneg_right hs.2 hBp).trans hτP
    exact (norm_sub_le _ _).trans (by linarith)
  let P : D → D := fun u => ⟨restrictSlab (Φ u) (hΦ u), ⟨restrictSlab_uc _ (hΦ u),
    (BoundedContinuousFunction.norm_le hR).mpr (fun q => hΦb u q.1.1 q.2.1 q.1.2)⟩⟩
  have hFd (u w : D) (s : ℝ) (hs : s ∈ Icc 0 τ) (y : ℝ) :
      ‖F u s y - F w s y‖ ≤ L * dist u w := by
    have hcoeff : p * max ‖E u s y + z s y‖ ‖E w s y + z s y‖ ^ (p - 1) ≤ L := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg _))
        (max_le (hEz u s hs y) (hEz w s hs y)) (by linarith)
    have hpoint : ‖E u s y - E w s y‖ ≤ dist u w := by
      have hh := BoundedContinuousFunction.dist_coe_le_dist (f := u.1) (g := w.1)
        (⟨(timeClamp τ s, y), ⟨timeClamp_mem τ s hτ.le, mem_univ y⟩⟩ : Slab τ)
      rw [dist_eq_norm] at hh
      exact hh
    have hh := norm_nlsNonlin_sub_le_max p hp (E u s y + z s y) (E w s y + z s y)
    rw [add_sub_add_right_eq_sub] at hh
    exact hh.trans (mul_le_mul hcoeff hpoint (norm_nonneg _) hL)
  have hcontract : ContractingWith (1 / 2 : ℝ≥0) P := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
    change dist (P u).1 (P w).1 ≤ (↑(1 / 2 : ℝ≥0)) * dist u w
    apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
    intro q
    rw [dist_eq_norm]
    change ‖Φ u q.1.1 q.1.2 - Φ w q.1.1 q.1.2‖ ≤ _
    have heq : Φ u q.1.1 q.1.2 - Φ w q.1.1 q.1.2 =
        -duhamelD 1 (fun s y => F u s y - F w s y) q.1.1 q.1.2 := by
      rw [duhamelD_sub 1 τ q.1.1 q.2.1 (F u) (F w) (hF u) (hF w) q.1.2]
      dsimp only [Φ]
      ring
    rw [heq, norm_neg]
    have hnorm := norm_duhamelD_one_le τ _ (bucOn_sub (hF u) (hF w))
      (L * dist u w) (hFd u w) q.1.1 q.2.1 q.1.2
    have hstep : q.1.1 * L ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right q.2.1.2 hL).trans hτL
    have hbound := mul_le_mul_of_nonneg_right hstep (dist_nonneg : 0 ≤ dist u w)
    norm_num only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at ⊢
    nlinarith
  let u : D := ContractingWith.fixedPoint P hcontract
  have hfix : P u = u := hcontract.fixedPoint_isFixedPt
  refine ⟨E u, ⟨hE u, ?_⟩, fun s _ y => hEb u s y⟩
  intro s hs y
  have he := congrArg (fun w : D => w.1 ⟨(s, y), ⟨hs, mem_univ y⟩⟩) hfix
  change Φ u s y = u.1 ⟨(s, y), ⟨hs, mem_univ y⟩⟩ at he
  change extendSlab hτ.le u.1 s y = Φ u s y
  have hq : (⟨(timeClamp τ s, y), ⟨timeClamp_mem τ s hτ.le, mem_univ y⟩⟩ : Slab τ) =
      ⟨(s, y), ⟨hs, mem_univ y⟩⟩ := by
    apply Subtype.ext
    change (timeClamp τ s, y) = (s, y)
    exact Prod.ext (timeClamp_eq hs) rfl
  exact (congrArg u.1 hq).trans he.symm

private theorem bucOn_time_comp {S T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsBUCOn S u)
    (f : ℝ → ℝ) (hf : UniformContinuous f) (hm : MapsTo f (Icc 0 T) (Icc 0 S)) :
    IsBUCOn T (fun t x => u (f t) x) := by
  refine ⟨⟨hu.1.choose, fun t ht x => hu.1.choose_spec _ (hm ht) x⟩, ?_⟩
  exact hu.2.comp ((hf.comp uniformContinuous_fst).prodMk
    uniformContinuous_snd).uniformContinuousOn (fun q hq => ⟨hm hq.1, hq.2⟩)

private theorem timeClamp_uc (T : ℝ) : UniformContinuous (timeClamp T) :=
  ((LipschitzWith.id.const_min T).const_max 0).uniformContinuous

private theorem mild_initial {p T : ℝ} {φ : ℝ → ℂ} {z v : ℝ → ℝ → ℂ}
    (hT : 0 ≤ T) (hv : IsMildOn p T φ z v) (x : ℝ) : v 0 x = φ x := by
  simpa only [heatSG, lt_self_iff_false, ite_false, duhamelD,
    intervalIntegral.integral_same, sub_zero] using hv.2 0 ⟨le_rfl, hT⟩ x

private theorem duhamelD_congr_slab {b T t : ℝ} (ht : t ∈ Icc 0 T)
    {F G : ℝ → ℝ → ℂ} (h : ∀ s ∈ Icc 0 T, ∀ x, F s x = G s x) (x : ℝ) :
    duhamelD b F t x = duhamelD b G t x := by
  unfold duhamelD
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le ht.1] at hs
  dsimp only
  rw [show F s = G s from funext (h s ⟨hs.1, hs.2.trans ht.2⟩)]

private theorem mild_glue {p S T : ℝ} (hp : 1 < p) (hS : 0 < S) (hT : 0 < T)
    {φ : ℝ → ℂ} (hφ : IsBUC φ) {z u w : ℝ → ℝ → ℂ}
    (hz : IsBUCOn (S + T) z) (hu : IsMildOn p S φ z u)
    (hw : IsMildOn p T (u S) (fun t x => z (S + t) x) w) :
    ∃ v, IsMildOn p (S + T) φ z v ∧ ∀ t ∈ Icc 0 S, ∀ x, v t x = u t x := by
  let U : ℝ → ℝ → ℂ := fun t x => u (timeClamp S t) x
  let W : ℝ → ℝ → ℂ := fun t x => w (timeClamp T (t - S)) x
  let v : ℝ → ℝ → ℂ := fun t x => U t x + W t x - u S x
  have hU : IsBUCOn (S + T) U := bucOn_time_comp hu.1 _ (timeClamp_uc S)
    (fun t _ => timeClamp_mem S t hS.le)
  have hW : IsBUCOn (S + T) W := bucOn_time_comp hw.1 _
    ((timeClamp_uc T).comp (uniformContinuous_id.sub uniformContinuous_const))
    (fun t _ => timeClamp_mem T (t - S) hT.le)
  have hc : IsBUCOn (S + T) (fun _ x => u S x) := by
    obtain ⟨C, hC⟩ := (bucOn_slice hu.1 ⟨hS.le, le_rfl⟩).1
    refine ⟨⟨C, fun _ _ x => hC x⟩, ?_⟩
    exact ((bucOn_slice hu.1 ⟨hS.le, le_rfl⟩).2.comp
      uniformContinuous_snd).uniformContinuousOn
  have hv : IsBUCOn (S + T) v := bucOn_sub (bucOn_add hU hW) hc
  have hvu (t : ℝ) (ht : t ∈ Icc 0 S) (x : ℝ) : v t x = u t x := by
    dsimp only [v, U, W]
    rw [timeClamp_eq ht]
    have hc0 : timeClamp T (t - S) = 0 := by
      unfold timeClamp
      exact max_eq_left ((min_le_right T (t - S)).trans (sub_nonpos.mpr ht.2))
    rw [hc0, mild_initial hT.le hw x, add_sub_cancel_right]
  have hvw (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : v (S + t) x = w t x := by
    dsimp only [v, U, W]
    have hcS : timeClamp S (S + t) = S := by
      rw [timeClamp, min_eq_left (le_add_of_nonneg_right ht.1), max_eq_right hS.le]
    rw [hcS, show S + t - S = t by ring, timeClamp_eq ht]
    abel
  let F : ℝ → ℝ → ℂ := fun t x => nlsNonlin p (v t x + z t x)
  let Fu : ℝ → ℝ → ℂ := fun t x => nlsNonlin p (u t x + z t x)
  let Fw : ℝ → ℝ → ℂ := fun t x => nlsNonlin p (w t x + z (S + t) x)
  have hF : IsBUCOn (S + T) F := bucOn_comp (bucOn_add hv hz) _
    (continuous_nlsNonlin p hp.le)
  have hFu (t : ℝ) (ht : t ∈ Icc 0 S) (x : ℝ) : F t x = Fu t x := by
    dsimp only [F, Fu]
    rw [hvu t ht x]
  have hFw (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : F (S + t) x = Fw t x := by
    dsimp only [F, Fw]
    rw [hvw t ht x]
  refine ⟨v, ⟨hv, ?_⟩, hvu⟩
  intro t ht x
  by_cases hts : t ≤ S
  · rw [hvu t ⟨ht.1, hts⟩ x, duhamelD_congr_slab (T := S) ⟨ht.1, hts⟩ hFu]
    exact hu.2 t ⟨ht.1, hts⟩ x
  · have hr : t - S ∈ Icc 0 T := ⟨by linarith, by linarith [ht.2]⟩
    have hD := duhamelD_add 1 (S + T) F hF S (t - S) hS.le hr.1 (by linarith [ht.2]) x
    rw [add_sub_cancel] at hD
    have hDF : duhamelD 1 F S = duhamelD 1 Fu S :=
      funext (duhamelD_congr_slab ⟨hS.le, le_rfl⟩ hFu)
    have hDFw := duhamelD_congr_slab hr hFw x (b := 1)
    have hSG := congrFun (heatSG_add 1 S (t - S) hS.le hr.1 φ hφ.2.continuous hφ.1) x
    rw [sub_add_cancel] at hSG
    have hNu : IsBUCOn S Fu := bucOn_comp
      (bucOn_add hu.1 (bucOn_time_comp hz (fun r => r) uniformContinuous_id
        (fun r hr => ⟨hr.1, hr.2.trans (le_add_of_nonneg_right hT.le)⟩))) _
      (continuous_nlsNonlin p hp.le)
    have hDS : IsBUC (duhamelD 1 Fu S) :=
      bucOn_slice (isBUCOn_duhamelD hNu 1) ⟨hS.le, le_rfl⟩
    have hSS : IsBUC (heatSG 1 S φ) := isBUC_heatSG hφ 1 S
    have hdiff := congrFun (heatSG_sub 1 (t - S) (heatSG 1 S φ) (duhamelD 1 Fu S)
      hSS.2.continuous hDS.2.continuous hSS.1 hDS.1) x
    have huS : u S = heatSG 1 S φ - duhamelD 1 Fu S :=
      funext (hu.2 S ⟨hS.le, le_rfl⟩)
    rw [show t = S + (t - S) by ring, hvw (t - S) hr x]
    rw [show S + (t - S) = t by ring]
    rw [hw.2 (t - S) hr x]
    change heatSG 1 (t - S) (u S) x - duhamelD 1 Fw (t - S) x = _
    rw [huS, hdiff]
    simp only [Pi.sub_apply]
    change _ - _ - _ = heatSG 1 t φ x - duhamelD 1 F t x
    rw [← hSG, hD, hDF, hDFw]
    abel

private theorem mild_restrict {p S T : ℝ} {φ : ℝ → ℂ} {z v : ℝ → ℝ → ℂ}
    (hST : S ≤ T) (hv : IsMildOn p T φ z v) : IsMildOn p S φ z v := by
  have hm : Icc 0 S ×ˢ (univ : Set ℝ) ⊆ Icc 0 T ×ˢ univ :=
    fun q hq => ⟨⟨hq.1.1, hq.1.2.trans hST⟩, hq.2⟩
  refine ⟨⟨?_, hv.1.2.mono hm⟩, fun t ht => hv.2 t ⟨ht.1, ht.2.trans hST⟩⟩
  exact ⟨hv.1.1.choose, fun t ht x => hv.1.1.choose_spec t ⟨ht.1, ht.2.trans hST⟩ x⟩

private theorem mild_forcing_congr {p T : ℝ} {φ : ℝ → ℂ} {z z' v : ℝ → ℝ → ℂ}
    (hv : IsMildOn p T φ z v) (h : ∀ t ∈ Icc 0 T, ∀ x, z t x = z' t x) :
    IsMildOn p T φ z' v := by
  refine ⟨hv.1, fun t ht x => ?_⟩
  rw [hv.2 t ht x, duhamelD_congr_slab ht (fun s hs y => by rw [h s hs y])]

private theorem exists_mild_finite (p T : ℝ) (hp : 1 < p) (hT : 0 < T)
    (φ : ℝ → ℂ) (hφ : IsBUC φ) (z : ℝ → ℝ → ℂ) (hz : IsBUCOn T z) :
    ∃ v, IsMildOn p T φ z v := by
  obtain ⟨ρ, hφρ⟩ := hφ.1
  obtain ⟨ρz, hzρ⟩ := hz.1
  have hρ : 0 ≤ ρ := (norm_nonneg (φ 0)).trans (hφρ 0)
  have hρz : 0 ≤ ρz := (norm_nonneg (z 0 0)).trans (hzρ 0 ⟨le_rfl, hT.le⟩ 0)
  let R := Real.sqrt (ρ ^ 2 + 2 ^ p * ρz ^ (p + 1))
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = ρ ^ 2 + 2 ^ p * ρz ^ (p + 1) := Real.sq_sqrt (by positivity)
  have hρR : ρ ≤ R := by
    have hh : 0 ≤ 2 ^ p * ρz ^ (p + 1) := by positivity
    nlinarith
  let τ := mildTime p R ρz
  have hτ : 0 < τ := by
    unfold τ mildTime
    apply lt_min (by norm_num)
    apply lt_min (by positivity)
    apply inv_pos.mpr
    exact mul_pos (mul_pos (by norm_num) (by linarith)) (by positivity)
  let Z : ℝ → ℝ → ℂ := fun t x => z (timeClamp T t) x
  have hZ (S : ℝ) : IsBUCOn S Z := bucOn_time_comp hz _ (timeClamp_uc T)
    (fun t _ => timeClamp_mem T t hT.le)
  have hZb (t x : ℝ) : ‖Z t x‖ ≤ ρz := hzρ _ (timeClamp_mem T t hT.le) x
  have hi (n : ℕ) : ∃ v, IsMildOn p ((n + 1 : ℕ) * τ) φ Z v := by
    induction n with
    | zero =>
      obtain ⟨v, hv, _⟩ := exists_isMildOn_local p R ρz τ hp hR0 hρz hτ φ hφ
        (fun x => (hφρ x).trans hρR) Z (hZ τ) (fun t _ x => hZb t x)
      refine ⟨v, ?_⟩
      change IsMildOn p (min τ τ) φ Z v at hv
      simpa only [Nat.cast_one, Nat.reduceAdd, one_mul, min_self] using hv
    | succ n ih =>
      obtain ⟨u, hu⟩ := ih
      let S : ℝ := (n + 1 : ℕ) * τ
      have hS : 0 < S := mul_pos (by positivity) hτ
      have huS : IsBUC (u S) := bucOn_slice hu.1 ⟨hS.le, le_rfl⟩
      have huSb (x : ℝ) : ‖u S x‖ ≤ R := by
        have hb := IsMildOn.norm_sq_le_sup p S ρ ρz hp hS φ hφ Z u (hZ S) hu
          hφρ (fun t _ x => hZb t x) S ⟨hS.le, le_rfl⟩ x
        rw [← hR2] at hb
        nlinarith [norm_nonneg (u S x)]
      have hzshift : IsBUCOn τ (fun t x => Z (S + t) x) :=
        bucOn_time_comp (hZ (S + τ)) _
          (uniformContinuous_const.add uniformContinuous_id)
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      obtain ⟨w, hw, _⟩ := exists_isMildOn_local p R ρz τ hp hR0 hρz hτ (u S) huS
        huSb (fun t x => Z (S + t) x) hzshift (fun t _ x => hZb (S + t) x)
      rw [min_self] at hw
      obtain ⟨v, hv, _⟩ := mild_glue hp hS hτ hφ (hZ (S + τ)) hu hw
      refine ⟨v, ?_⟩
      convert hv using 1
      dsimp only [S]
      push_cast
      ring
  obtain ⟨n, hn⟩ := exists_nat_gt (T / τ)
  obtain ⟨v, hv⟩ := hi n
  have hST : T ≤ (n + 1 : ℕ) * τ := by
    have hh : T < n * τ := (div_lt_iff₀ hτ).mp hn
    push_cast
    nlinarith
  refine ⟨v, mild_forcing_congr (mild_restrict hST hv) ?_⟩
  intro t ht x
  dsimp only [Z]
  rw [timeClamp_eq ht]

private theorem mild_solution_congr {p T : ℝ} {φ : ℝ → ℂ} {z v w : ℝ → ℝ → ℂ}
    (hv : IsMildOn p T φ z v) (h : ∀ t ∈ Icc 0 T, ∀ x, w t x = v t x) :
    IsMildOn p T φ z w := by
  have huc : UniformContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (Icc 0 T ×ˢ univ) :=
    hv.1.2.congr (fun q hq => (h q.1 hq.1 q.2).symm)
  have hb : ∀ t ∈ Icc 0 T, ∀ x, ‖w t x‖ ≤ hv.1.1.choose := by
    intro t ht x
    rw [h t ht x]
    exact hv.1.1.choose_spec t ht x
  refine ⟨⟨⟨hv.1.1.choose, hb⟩, huc⟩, ?_⟩
  intro t ht x
  rw [h t ht x, hv.2 t ht x]
  have hd : duhamelD 1 (fun r y => nlsNonlin p (v r y + z r y)) t x =
      duhamelD 1 (fun r y => nlsNonlin p (w r y + z r y)) t x :=
    duhamelD_congr_slab ht (fun r hr y => by rw [h r hr y]) x
  rw [hd]

/-- Thm. S4.5(a): global well-posedness in `C([0, ∞); X)`. -/
theorem existsUnique_isRemSol (p : ℝ) (hp : 1 < p) (φ : C(ℝ, ℂ)) (hφ : IsBUC ⇑φ)
    (z : C(ℝ × ℝ, ℂ)) (hz : IsForcing z) : ∃! v, IsRemSol p φ z v := by
  choose u hu using fun n : ℕ => exists_mild_finite p (n + 1) hp (by positivity) φ hφ
    (fun t x => z (t, x)) (hz (n + 1) (by positivity))
  have hcompat (n m : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : t ≤ n + 1) (hm : t ≤ m + 1)
      (x : ℝ) : u n t x = u m t x := by
    have hpos : 0 < min (n + 1 : ℝ) (m + 1) := lt_min (by positivity) (by positivity)
    exact isMildOn_unique p _ hp hpos φ (fun t x => z (t, x)) (u n) (u m)
      (hz _ hpos) (mild_restrict (min_le_left _ _) (hu n))
      (mild_restrict (min_le_right _ _) (hu m)) t ⟨ht, le_min hn hm⟩ x
  let f : ℝ × ℝ → ℂ := fun q => u (Nat.ceil (max q.1 0)) (max q.1 0) q.2
  have hf (n : ℕ) (t x : ℝ) (ht : max t 0 ≤ n + 1) : f (t, x) = u n (max t 0) x := by
    apply hcompat _ n _ (le_max_right _ _) _ ht x
    exact (Nat.le_ceil (max t 0)).trans (by linarith)
  have hfc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro q
    obtain ⟨n, hn⟩ := exists_nat_gt (max q.1 0)
    have hn' : max q.1 0 < n + 1 := by linarith
    have hglob : UniformContinuous (fun r : ℝ × ℝ =>
        u n (timeClamp (n + 1) r.1) r.2) := by
      rw [← uniformContinuousOn_univ]
      exact (hu n).1.2.comp (((timeClamp_uc (n + 1)).comp uniformContinuous_fst).prodMk
        uniformContinuous_snd).uniformContinuousOn
        (fun r _ => ⟨timeClamp_mem _ r.1 (by positivity), mem_univ r.2⟩)
    apply hglob.continuous.continuousAt.congr_of_eventuallyEq
    have he : ∀ᶠ r : ℝ × ℝ in 𝓝 q, max r.1 0 < n + 1 :=
      (isOpen_lt (continuous_fst.max continuous_const) continuous_const).mem_nhds hn'
    filter_upwards [he] with r hr
    rw [show f r = u n (max r.1 0) r.2 from hf n r.1 r.2 hr.le]
    congr 1
    unfold timeClamp
    rw [min_eq_right ((le_max_left r.1 0).trans hr.le)]
    exact max_comm _ _
  let v : C(ℝ × ℝ, ℂ) := ⟨f, hfc⟩
  have hv : IsRemSol p φ z v := by
    refine ⟨?_, ?_⟩
    · intro t x
      change f (t, x) = f (max t 0, x)
      simp only [f, max_self, max_assoc]
    · intro T hT
      obtain ⟨n, hn⟩ := exists_nat_gt T
      refine mild_solution_congr (mild_restrict (by linarith : T ≤ n + 1) (hu n)) ?_
      intro t ht x
      change f (t, x) = u n t x
      rw [hf n t x (by rw [max_eq_left ht.1]; linarith [ht.2]), max_eq_left ht.1]
  refine ⟨v, hv, ?_⟩
  intro w hw
  ext q
  obtain ⟨n, hn⟩ := exists_nat_gt (max q.1 0)
  rw [hw.1 q.1 q.2, hv.1 q.1 q.2]
  exact isMildOn_unique p (n + 1) hp (by positivity) φ (fun t x => z (t, x))
    (fun t x => w (t, x)) (fun t x => v (t, x)) (hz _ (by positivity))
    (hw.2 _ (by positivity)) (hv.2 _ (by positivity)) (max q.1 0)
    ⟨le_max_right _ _, by linarith⟩ q.2

theorem isRemSol_remSol (p : ℝ) (hp : 1 < p) (φ : C(ℝ, ℂ)) (hφ : IsBUC ⇑φ) (z : C(ℝ × ℝ, ℂ))
    (hz : IsForcing z) : IsRemSol p φ z (remSol p φ z) := by
  unfold remSol
  have h := existsUnique_isRemSol p hp φ hφ z hz
  rw [dite_eq_left h]
  exact h.exists.choose_spec

private theorem mild_difference_bound (p T R ρz δφ δz : ℝ) (hp : 1 < p) (hT : 0 < T)
    (φ φ' : ℝ → ℂ) (hφ : IsBUC φ) (hφ' : IsBUC φ') (z z' v w : ℝ → ℝ → ℂ)
    (hz : IsBUCOn T z) (hz' : IsBUCOn T z') (hv : IsMildOn p T φ z v)
    (hw : IsMildOn p T φ' z' w)
    (hvb : ∀ t ∈ Icc 0 T, ∀ x, ‖v t x‖ ≤ R ∧ ‖w t x‖ ≤ R)
    (hzb : ∀ t ∈ Icc 0 T, ∀ x, ‖z t x‖ ≤ ρz ∧ ‖z' t x‖ ≤ ρz)
    (hδφ : ∀ x, ‖φ x - φ' x‖ ≤ δφ)
    (hδz : ∀ t ∈ Icc 0 T, ∀ x, ‖z t x - z' t x‖ ≤ δz)
    (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
    ‖v t x - w t x‖ ≤ (δφ + p * (R + ρz) ^ (p - 1) * T * δz) *
      Real.exp (p * (R + ρz) ^ (p - 1) * T) := by
  have hR : 0 ≤ R := (norm_nonneg _).trans (hvb 0 ⟨le_rfl, hT.le⟩ 0).1
  have hρz : 0 ≤ ρz := (norm_nonneg _).trans (hzb 0 ⟨le_rfl, hT.le⟩ 0).1
  have hδφ0 : 0 ≤ δφ := (norm_nonneg _).trans (hδφ 0)
  have hδz0 : 0 ≤ δz := (norm_nonneg _).trans (hδz 0 ⟨le_rfl, hT.le⟩ 0)
  let Λ := p * (R + ρz) ^ (p - 1)
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  let A := δφ + Λ * T * δz
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hdiff := bucOn_sub hv.1 hw.1
  let e : ℝ → ℝ := fun s => ‖slabSection hT.le (fun t x => v t x - w t x) hdiff s‖
  have hecont : Continuous e := (continuous_slabSection hT.le _ hdiff).norm
  have he0 (s : ℝ) : 0 ≤ e s := norm_nonneg _
  have hepoint (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : ‖v s y - w s y‖ ≤ e s := by
    have hh := BoundedContinuousFunction.norm_coe_le_norm (slabSection hT.le _ hdiff s) y
    rwa [slabSection_apply hT.le _ hdiff hs y] at hh
  let Fv : ℝ → ℝ → ℂ := fun s y => nlsNonlin p (v s y + z s y)
  let Fw : ℝ → ℝ → ℂ := fun s y => nlsNonlin p (w s y + z' s y)
  have hFv := isBUCOn_nlsNonlin_comp p T hp _ (bucOn_add hv.1 hz)
  have hFw := isBUCOn_nlsNonlin_comp p T hp _ (bucOn_add hw.1 hz')
  have hFd : IsBUCOn T (fun s y => Fv s y - Fw s y) := bucOn_sub hFv hFw
  have hFbound (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) :
      ‖Fv s y - Fw s y‖ ≤ Λ * (e s + δz) := by
    have hvB : ‖v s y + z s y‖ ≤ R + ρz :=
      (norm_add_le _ _).trans (add_le_add (hvb s hs y).1 (hzb s hs y).1)
    have hwB : ‖w s y + z' s y‖ ≤ R + ρz :=
      (norm_add_le _ _).trans (add_le_add (hvb s hs y).2 (hzb s hs y).2)
    have hcoeff : p * max ‖v s y + z s y‖ ‖w s y + z' s y‖ ^ (p - 1) ≤ Λ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact Real.rpow_le_rpow (le_max_of_le_left (norm_nonneg _)) (max_le hvB hwB) (by linarith)
    have hd : ‖v s y + z s y - (w s y + z' s y)‖ ≤ e s + δz := by
      rw [show v s y + z s y - (w s y + z' s y) =
        (v s y - w s y) + (z s y - z' s y) by ring]
      exact (norm_add_le _ _).trans (add_le_add (hepoint s hs y) (hδz s hs y))
    exact (norm_nlsNonlin_sub_le_max p hp _ _).trans
      (mul_le_mul hcoeff hd (norm_nonneg _) hΛ)
  have hpoint (r : ℝ) (hr : r ∈ Icc 0 T) (y : ℝ) :
      ‖v r y - w r y‖ ≤ A + Λ * ∫ s in (0 : ℝ)..r, e s := by
    have hSG : ‖heatSG 1 r (φ - φ') y‖ ≤ δφ := by
      have hφd : Continuous (φ - φ') := hφ.2.continuous.sub hφ'.2.continuous
      have hh := norm_heatSG_le 1 r hr.1 (φ - φ') hφd δφ hδφ y
      have hexp : Real.exp (-(1 : ℝ) * r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hr.1])
      exact hh.trans ((mul_le_mul_of_nonneg_right hexp hδφ0).trans_eq (one_mul _))
    have hD : ‖duhamelD 1 (fun s y => Fv s y - Fw s y) r y‖ ≤
        Λ * (∫ s in (0 : ℝ)..r, e s) + Λ * r * δz := by
      unfold duhamelD
      calc
        _ ≤ ∫ s in (0 : ℝ)..r, Λ * (e s + δz) := by
          apply intervalIntegral.norm_integral_le_of_norm_le hr.1
            (ae_of_all _ fun s hs => ?_)
            ((continuous_const.mul (hecont.add continuous_const)).intervalIntegrable 0 r)
          have hsT : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans hr.2⟩
          have hslice := bucOn_slice hFd hsT
          have hh := norm_heatSG_le 1 (r - s) (sub_nonneg.mpr hs.2)
            (fun y => Fv s y - Fw s y) hslice.2.continuous (Λ * (e s + δz))
            (hFbound s hsT) y
          have hexp : Real.exp (-(1 : ℝ) * (r - s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [hs.2])
          exact hh.trans ((mul_le_mul_of_nonneg_right hexp
            (mul_nonneg hΛ (add_nonneg (he0 s) hδz0))).trans_eq (one_mul _))
        _ = _ := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_add (hecont.intervalIntegrable 0 r)
              (intervalIntegrable_const), intervalIntegral.integral_const]
          simp only [sub_zero, smul_eq_mul]
          ring
    have heq : v r y - w r y = heatSG 1 r (φ - φ') y -
        duhamelD 1 (fun s y => Fv s y - Fw s y) r y := by
      rw [heatSG_sub 1 r φ φ' hφ.2.continuous hφ'.2.continuous hφ.1 hφ'.1,
        duhamelD_sub 1 T r hr Fv Fw hFv hFw y, hv.2 r hr y, hw.2 r hr y]
      dsimp only [Pi.sub_apply, Fv, Fw]
      ring
    rw [heq]
    have hh := (norm_sub_le _ _).trans (add_le_add hSG hD)
    have hmon : Λ * r * δz ≤ Λ * T * δz :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 hΛ) hδz0
    dsimp only [A]
    linarith
  have heint (r : ℝ) (hr : r ∈ Icc 0 T) : e r ≤ A + Λ * ∫ s in (0 : ℝ)..r, e s := by
    have hn : 0 ≤ A + Λ * ∫ s in (0 : ℝ)..r, e s := add_nonneg hA
      (mul_nonneg hΛ (intervalIntegral.integral_nonneg hr.1 fun s _ => he0 s))
    apply (BoundedContinuousFunction.norm_le hn).mpr
    intro y
    rw [slabSection_apply hT.le _ hdiff hr y]
    exact hpoint r hr y
  exact (hepoint t ht x).trans ((gronwall_integral hecont hΛ heint t ht).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left ht.2 hΛ)) hA))

/-- Thm. S4.5(b) (Lipschitz dependence on the data). -/
theorem norm_remSol_sub_le (p T ρ ρz δφ δz : ℝ) (hp : 1 < p) (hT : 0 < T) (φ φ' : C(ℝ, ℂ))
    (hφ : IsBUC ⇑φ) (hφ' : IsBUC ⇑φ') (z z' : C(ℝ × ℝ, ℂ)) (hz : IsForcing z)
    (hz' : IsForcing z') (hφρ : ∀ x, ‖φ x‖ ≤ ρ ∧ ‖φ' x‖ ≤ ρ)
    (hzρ : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖z (t, x)‖ ≤ ρz ∧ ‖z' (t, x)‖ ≤ ρz)
    (hδφ : ∀ x, ‖φ x - φ' x‖ ≤ δφ) (hδz : ∀ t ∈ Set.Icc 0 T, ∀ x, ‖z (t, x) - z' (t, x)‖ ≤ δz)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    ‖remSol p φ z (t, x) - remSol p φ' z' (t, x)‖ ≤
      (δφ + p * (Real.sqrt (ρ ^ 2 + 2 ^ p * ρz ^ (p + 1)) + ρz) ^ (p - 1) * T * δz) *
        Real.exp (p * (Real.sqrt (ρ ^ 2 + 2 ^ p * ρz ^ (p + 1)) + ρz) ^ (p - 1) * T) := by
  have hv := (isRemSol_remSol p hp φ hφ z hz).2 T hT
  have hw := (isRemSol_remSol p hp φ' hφ' z' hz').2 T hT
  apply mild_difference_bound p T _ ρz δφ δz hp hT φ φ' hφ hφ'
    (fun t x => z (t, x)) (fun t x => z' (t, x))
    (fun t x => remSol p φ z (t, x)) (fun t x => remSol p φ' z' (t, x))
    (hz T hT) (hz' T hT) hv hw _ hzρ hδφ hδz t ht x
  have hρz0 : 0 ≤ ρz := (norm_nonneg _).trans (hzρ 0 ⟨le_rfl, hT.le⟩ 0).1
  have hb : 0 ≤ ρ ^ 2 + 2 ^ p * ρz ^ (p + 1) := by positivity
  intro s hs y
  constructor
  · exact (Real.le_sqrt (norm_nonneg _) hb).mpr
      (IsMildOn.norm_sq_le_sup p T ρ ρz hp hT φ hφ _ _ (hz T hT) hv
        (fun y => (hφρ y).1) (fun s hs y => (hzρ s hs y).1) s hs y)
  · exact (Real.le_sqrt (norm_nonneg _) hb).mpr
      (IsMildOn.norm_sq_le_sup p T ρ ρz hp hT φ' hφ' _ _ (hz' T hT) hw
        (fun y => (hφρ y).2) (fun s hs y => (hzρ s hs y).2) s hs y)

/-- Thm. S4.5(c) (causality). -/
theorem remSol_eqOn (p T : ℝ) (hp : 1 < p) (hT : 0 < T) (φ : C(ℝ, ℂ)) (hφ : IsBUC ⇑φ)
    (z z' : C(ℝ × ℝ, ℂ)) (hz : IsForcing z) (hz' : IsForcing z')
    (h : ∀ t ∈ Set.Icc 0 T, ∀ x, z (t, x) = z' (t, x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, remSol p φ z (t, x) = remSol p φ z' (t, x) := by
  exact isMildOn_unique p T hp hT φ (fun t x => z (t, x)) _ _ (hz T hT)
    ((isRemSol_remSol p hp φ hφ z hz).2 T hT)
    (mild_forcing_congr ((isRemSol_remSol p hp φ hφ z' hz').2 T hT)
      (fun t ht x => (h t ht x).symm))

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
  bucOn_slice (periodic_bucOn P 0 hP (fun _ x => φ x)
    (φ.continuous.comp continuous_snd) (fun _ => hφ)) ⟨le_rfl, le_rfl⟩

private theorem linSpace_forcing (M : ℝ) (hM : 0 < M) (z : C(ℝ × ℝ, ℂ))
    (hz : z ∈ linSpace M) : IsForcing z := by
  intro T _
  exact periodic_bucOn (2 * Real.pi * M) T (by positivity) (fun t x => z (t, x))
    z.continuous (fun t x => hz.2.1 t x)

private theorem bucOn_space_comp {T : ℝ} {u : ℝ → ℝ → ℂ} (hu : IsBUCOn T u) (a : ℝ) :
    IsBUCOn T (fun t x => u t (x + a)) := by
  refine ⟨⟨hu.1.choose, fun t ht x => hu.1.choose_spec t ht (x + a)⟩, ?_⟩
  exact hu.2.comp (uniformContinuous_fst.prodMk
    (uniformContinuous_snd.add uniformContinuous_const)).uniformContinuousOn
    (fun q hq => ⟨hq.1, mem_univ _⟩)

private theorem mild_space_comp {p T : ℝ} {φ : ℝ → ℂ} {z u : ℝ → ℝ → ℂ}
    (hu : IsMildOn p T φ z u) (a : ℝ) :
    IsMildOn p T (fun x => φ (x + a)) (fun t x => z t (x + a))
      (fun t x => u t (x + a)) := by
  refine ⟨bucOn_space_comp hu.1 a, fun t ht x => ?_⟩
  dsimp only
  rw [hu.2 t ht (x + a), heatSG_comp_add_right]
  congr 1
  unfold duhamelD
  apply intervalIntegral.integral_congr
  intro s _
  exact (heatSG_comp_add_right 1 (t - s) a (fun y => nlsNonlin p (u s y + z s y)) x).symm

private theorem remSol_space_comp (p : ℝ) (hp : 1 < p) (φ : C(ℝ, ℂ)) (hφ : IsBUC ⇑φ)
    (z : C(ℝ × ℝ, ℂ)) (hz : IsForcing z) (a : ℝ) :
    let φ' := φ.comp (ContinuousMap.addRight a)
    let z' : C(ℝ × ℝ, ℂ) := z.comp ⟨fun q => (q.1, q.2 + a), by fun_prop⟩
    ∀ t x, remSol p φ' z' (t, x) = remSol p φ z (t, x + a) := by
  dsimp only
  let φ' := φ.comp (ContinuousMap.addRight a)
  let z' : C(ℝ × ℝ, ℂ) := z.comp ⟨fun q => (q.1, q.2 + a), by fun_prop⟩
  let v' : C(ℝ × ℝ, ℂ) := (remSol p φ z).comp ⟨fun q => (q.1, q.2 + a), by fun_prop⟩
  have hφ' : IsBUC ⇑φ' := ⟨⟨hφ.1.choose, fun x => hφ.1.choose_spec (x + a)⟩,
    hφ.2.comp (uniformContinuous_id.add uniformContinuous_const)⟩
  have hz' : IsForcing z' := fun T hT => bucOn_space_comp (hz T hT) a
  have hv := isRemSol_remSol p hp φ hφ z hz
  have hv' : IsRemSol p φ' z' v' :=
    ⟨fun t x => hv.1 t (x + a), fun T hT => mild_space_comp (hv.2 T hT) a⟩
  have heq := (existsUnique_isRemSol p hp φ' hφ' z' hz').unique
    (isRemSol_remSol p hp φ' hφ' z' hz') hv'
  intro t x
  exact congrArg (fun v : C(ℝ × ℝ, ℂ) => v (t, x)) heq

/-- Thm. S4.5(d),(f): `Ψ_M(φ, z) ∈ 𝒫_M`, `Ψ_M(φ, z)(0) = φ`, and the mild equation
`ψ(t) = S(t)φ + z(t) - 𝒟_1[F ∘ ψ](t)` ([R5](ii)). -/
theorem shePsi_spec (p M : ℝ) (hp : 1 < p) (hM : 0 < M) (φ : C(ℝ, ℂ)) (hφ : φ ∈ perSet M)
    (z : C(ℝ × ℝ, ℂ)) (hz : z ∈ linSpace M) :
    shePsi p φ z ∈ pathSpace M ∧ timeSlice 0 (shePsi p φ z) = φ ∧
      ∀ t, 0 ≤ t → ∀ x, shePsi p φ z (t, x) = heatSG 1 t ⇑φ x + z (t, x) -
        duhamelD 1 (fun s y ↦ nlsNonlin p (shePsi p φ z (s, y))) t x := by
  have hφb := periodic_buc (2 * Real.pi * M) (by positivity) φ hφ
  have hzf := linSpace_forcing M hM z hz
  have hv := isRemSol_remSol p hp φ hφb z hzf
  have hper (t x : ℝ) : remSol p φ z (t, x + 2 * Real.pi * M) = remSol p φ z (t, x) := by
    have he := remSol_space_comp p hp φ hφb z hzf (2 * Real.pi * M) t x
    have hφeq : φ.comp (ContinuousMap.addRight (2 * Real.pi * M)) = φ := by
      ext x
      exact hφ x
    have hzeq : z.comp ⟨fun q => (q.1, q.2 + 2 * Real.pi * M), by fun_prop⟩ = z := by
      ext q
      exact hz.2.1 q.1 q.2
    rw [hφeq, hzeq] at he
    exact he.symm
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro t x
    change remSol p φ z (t, x) + z (t, x) = _
    rw [hv.1 t x, hz.1 t x]
    rfl
  · intro t x
    change remSol p φ z (t, x + 2 * Real.pi * M) + z (t, x + 2 * Real.pi * M) = _
    rw [hper, hz.2.1 t x]
    rfl
  · ext x
    change remSol p φ z (0, x) + z (0, x) = φ x
    rw [mild_initial (T := 1) (by norm_num) (hv.2 1 zero_lt_one), hz.2.2 x, add_zero]
  · intro t ht x
    have hm := (hv.2 (t + 1) (by linarith)).2 t ⟨ht, by linarith⟩ x
    change remSol p φ z (t, x) + z (t, x) = _
    dsimp only at hm
    rw [hm]
    simp only [shePsi, ContinuousMap.add_apply]
    ring

/-- Thm. S4.5(c),(f) (causality of `Ψ_M`). -/
theorem shePsi_eqOn (p M T : ℝ) (hp : 1 < p) (hM : 0 < M) (hT : 0 < T) (φ : C(ℝ, ℂ))
    (hφ : φ ∈ perSet M) (z z' : C(ℝ × ℝ, ℂ)) (hz : z ∈ linSpace M) (hz' : z' ∈ linSpace M)
    (h : ∀ t ∈ Set.Icc 0 T, ∀ x, z (t, x) = z' (t, x)) :
    ∀ t ∈ Set.Icc 0 T, ∀ x, shePsi p φ z (t, x) = shePsi p φ z' (t, x) := by
  intro t ht x
  change remSol p φ z (t, x) + z (t, x) = remSol p φ z' (t, x) + z' (t, x)
  rw [remSol_eqOn p T hp hT φ (periodic_buc _ (by positivity) φ hφ) z z'
    (linSpace_forcing M hM z hz) (linSpace_forcing M hM z' hz') h t ht x, h t ht x]

/-- Thm. S4.5(d),(f) (translation equivariance). -/
theorem shePsi_translate (p M a : ℝ) (hp : 1 < p) (hM : 0 < M) (φ : C(ℝ, ℂ)) (hφ : φ ∈ perSet M)
    (z : C(ℝ × ℝ, ℂ)) (hz : z ∈ linSpace M) :
    stShift 0 a (shePsi p φ z) = shePsi p (φ.comp (ContinuousMap.addRight a)) (stShift 0 a z) := by
  have hφb := periodic_buc (2 * Real.pi * M) (by positivity) φ hφ
  have hzf := linSpace_forcing M hM z hz
  have hv := isRemSol_remSol p hp φ hφb z hzf
  have hzeq : z.comp ⟨fun q => (q.1, q.2 + a), by fun_prop⟩ = stShift 0 a z := by
    ext q
    change z (q.1, q.2 + a) = z (0 + max q.1 0, a + q.2)
    rw [zero_add, hz.1 q.1 (q.2 + a), add_comm q.2 a]
  ext q
  have he := remSol_space_comp p hp φ hφb z hzf a q.1 q.2
  rw [hzeq] at he
  change remSol p φ z (0 + max q.1 0, a + q.2) + z (0 + max q.1 0, a + q.2) =
    remSol p (φ.comp (ContinuousMap.addRight a)) (stShift 0 a z) (q.1, q.2) +
      z (0 + max q.1 0, a + q.2)
  rw [zero_add, he, hv.1 q.1 (q.2 + a), add_comm q.2 a]

private theorem mild_restart {p S T : ℝ} (hp : 1 < p) (hS : 0 ≤ S) (hT : 0 < T)
    {φ : ℝ → ℂ} (hφ : IsBUC φ) {z v : ℝ → ℝ → ℂ} (hz : IsBUCOn (S + T) z)
    (hv : IsMildOn p (S + T) φ z v) :
    IsMildOn p T (v S) (fun t x => z (S + t) x) (fun t x => v (S + t) x) := by
  have hsT : S ∈ Icc 0 (S + T) := ⟨hS, le_add_of_nonneg_right hT.le⟩
  have hshift := bucOn_time_comp hv.1 (fun t => S + t)
    (uniformContinuous_const.add uniformContinuous_id)
    (fun t (ht : t ∈ Icc 0 T) => ⟨add_nonneg hS ht.1, add_le_add_right ht.2 S⟩)
  let F : ℝ → ℝ → ℂ := fun t x => nlsNonlin p (v t x + z t x)
  have hF := isBUCOn_nlsNonlin_comp p (S + T) hp _ (bucOn_add hv.1 hz)
  have hD := bucOn_slice (isBUCOn_duhamelD hF 1) hsT
  have hSG := isBUC_heatSG hφ 1 S
  have hvS : v S = heatSG 1 S φ - duhamelD 1 F S := funext (hv.2 S hsT)
  refine ⟨hshift, ?_⟩
  intro t ht x
  have hst : S + t ∈ Icc 0 (S + T) := ⟨add_nonneg hS ht.1, by linarith [ht.2]⟩
  have hsum := duhamelD_add 1 (S + T) F hF S t hS ht.1 hst.2 x
  have hcomp := congrFun (heatSG_add 1 S t hS ht.1 φ hφ.2.continuous hφ.1) x
  have hsub := congrFun (heatSG_sub 1 t (heatSG 1 S φ) (duhamelD 1 F S)
    hSG.2.continuous hD.2.continuous hSG.1 hD.1) x
  dsimp only
  rw [hv.2 (S + t) hst x, hvS, hsub]
  change heatSG 1 (S + t) φ x - duhamelD 1 F (S + t) x =
    (heatSG 1 t (heatSG 1 S φ) x - heatSG 1 t (duhamelD 1 F S) x) -
      duhamelD 1 (fun r => F (S + r)) t x
  rw [hsum, show S + t = t + S by ring, hcomp]
  abel

private theorem heatSG_plus (b t : ℝ) (f g : ℝ → ℂ) (hf : IsBUC f) (hg : IsBUC g) (x : ℝ) :
    heatSG b t (fun y => f y + g y) x = heatSG b t f x + heatSG b t g x := by
  have hneg : IsBUC (fun y => -g y) :=
    ⟨⟨hg.1.choose, fun y => by rw [norm_neg]; exact hg.1.choose_spec y⟩, hg.2.neg⟩
  have he := congrFun (heatSG_sub b t f (fun y => -g y)
    hf.2.continuous hneg.2.continuous hf.1 hneg.1) x
  have heq : f - (fun y => -g y) = (fun y => f y + g y) := by
    funext y
    simp only [Pi.sub_apply, sub_neg_eq_add]
  rw [heq] at he
  simpa only [Pi.sub_apply, sub_neg_eq_add, heatSG_neg] using he

/-- Thm. S4.5(e),(f): the restart identity (4.2),
`Ψ_M(φ, z)(s + ·) = Ψ_M(Ψ_M(φ, z)(s), z^{(s)})`. -/
theorem shePsi_restart (p M : ℝ) (hp : 1 < p) (hM : 0 < M) (φ : C(ℝ, ℂ)) (hφ : φ ∈ perSet M)
    (z : C(ℝ × ℝ, ℂ)) (hz : z ∈ linSpace M) (s : ℝ) (hs : 0 ≤ s) :
    stShift s 0 (shePsi p φ z) = shePsi p (timeSlice s (shePsi p φ z)) (zRestart s z) := by
  let ψ := shePsi p φ z
  let φ' := timeSlice s ψ
  let z' := zRestart s z
  have hψ := (shePsi_spec p M hp hM φ hφ z hz).1
  have hφ' : φ' ∈ perSet M := fun x => hψ.2 s x
  have hz' : z' ∈ linSpace M := (zRestart_spec M s hM hs).1 hz
  have hφb := periodic_buc (2 * Real.pi * M) (by positivity) φ hφ
  have hzF := linSpace_forcing M hM z hz
  have hv := isRemSol_remSol p hp φ hφb z hzF
  let w : C(ℝ × ℝ, ℂ) := stShift s 0 ψ - z'
  have hw : IsRemSol p φ' z' w := by
    refine ⟨?_, ?_⟩
    · intro t x
      change ψ (s + max t 0, 0 + x) - z' (t, x) =
        ψ (s + max (max t 0) 0, 0 + x) - z' (max t 0, x)
      rw [max_assoc, max_self, hz'.1 t x]
    · intro T hT
      have hwc : Continuous (fun q : ℝ × ℝ => w q) := w.continuous
      have hwp (t : ℝ) : Function.Periodic (fun x => w (t, x)) (2 * Real.pi * M) := by
        intro x
        change ψ (s + max t 0, 0 + (x + 2 * Real.pi * M)) -
          z' (t, x + 2 * Real.pi * M) = ψ (s + max t 0, 0 + x) - z' (t, x)
        rw [zero_add, zero_add, hψ.2, hz'.2.1]
      refine ⟨periodic_bucOn (2 * Real.pi * M) T (by positivity) _ hwc hwp, ?_⟩
      intro t ht x
      have hst : 0 < s + T := by linarith
      have hm := (mild_restart hp hs hT hφb (hzF (s + T) hst) (hv.2 (s + T) hst)).2 t ht x
      dsimp only at hm
      have hzval := (zRestart_spec M s hM hs).2.2 z hz t ht.1 x
      have hzs : IsBUC (fun y => z (s, y)) := bucOn_slice (hzF (s + T) hst)
        ⟨hs, le_add_of_nonneg_right hT.le⟩
      have hvs : IsBUC (fun y => remSol p φ z (s, y)) :=
        bucOn_slice (hv.2 (s + T) hst).1 ⟨hs, le_add_of_nonneg_right hT.le⟩
      have hplus := heatSG_plus 1 t (fun y => remSol p φ z (s, y))
        (fun y => z (s, y)) hvs hzs x
      change ψ (s + max t 0, 0 + x) - z' (t, x) =
        heatSG 1 t (fun y => ψ (s, y)) x -
          duhamelD 1 (fun r y => nlsNonlin p (w (r, y) + z' (r, y))) t x
      rw [max_eq_left ht.1, zero_add, hzval]
      have hDf : duhamelD 1 (fun r y => nlsNonlin p (w (r, y) + z' (r, y))) t x =
          duhamelD 1 (fun r y => nlsNonlin p
            (remSol p φ z (s + r, y) + z (s + r, y))) t x := by
        apply duhamelD_congr_slab ht
        intro r hr y
        change nlsNonlin p ((ψ (s + max r 0, 0 + y) - z' (r, y)) + z' (r, y)) = _
        rw [sub_add_cancel, max_eq_left hr.1, zero_add]
        rfl
      rw [hDf]
      change (remSol p φ z (s + t, x) + z (s + t, x)) -
        (z (s + t, x) - heatSG 1 t (fun y => z (s, y)) x) =
          heatSG 1 t (fun y => remSol p φ z (s, y) + z (s, y)) x - _
      rw [hplus, hm]
      ring
  have heq := (existsUnique_isRemSol p hp φ'
    (periodic_buc _ (by positivity) φ' hφ') z' (linSpace_forcing M hM z' hz')).unique
    hw (isRemSol_remSol p hp φ' (periodic_buc _ (by positivity) φ' hφ') z'
      (linSpace_forcing M hM z' hz'))
  change stShift s 0 ψ = remSol p φ' z' + z'
  rw [← heq]
  dsimp only [w]
  exact (sub_add_cancel _ _).symm

/-- Thm. S4.5(f): `Ψ_M` is continuous on `C_{per,M} × 𝒵_M`. -/
theorem continuousOn_shePsi (p M : ℝ) (hp : 1 < p) (hM : 0 < M) :
    ContinuousOn (fun q : C(ℝ, ℂ) × C(ℝ × ℝ, ℂ) ↦ shePsi p q.1 q.2) (perSet M ×ˢ linSpace M) := by
  intro q hq
  change Tendsto _ (𝓝[perSet M ×ˢ linSpace M] q) (𝓝 (shePsi p q.1 q.2))
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  let T := max B 0 + 1
  have hT : 0 < T := by dsimp only [T]; positivity
  have hKt (r : ℝ × ℝ) (hr : r ∈ K) : max r.1 0 ∈ Icc 0 T := by
    refine ⟨le_max_right _ _, max_le ?_ (hT.le)⟩
    have hh := hB r hr
    rw [Real.norm_eq_abs] at hh
    exact (le_abs_self _).trans (hh.trans (by dsimp only [T]; linarith [le_max_left B 0]))
  have hqφ := periodic_buc (2 * Real.pi * M) (by positivity) q.1 hq.1
  have hqz := linSpace_forcing M hM q.2 hq.2
  obtain ⟨C, hC⟩ := hqφ.1
  obtain ⟨D, hD⟩ := (hqz T hT).1
  let ρ := max C 0 + 1
  let ρz := max D 0 + 1
  have hρz : 0 ≤ ρz := by dsimp only [ρz]; positivity
  let Λ := p * (Real.sqrt (ρ ^ 2 + 2 ^ p * ρz ^ (p + 1)) + ρz) ^ (p - 1)
  have hΛ : 0 ≤ Λ := by dsimp only [Λ]; positivity
  let E := (1 + Λ * T) * Real.exp (Λ * T) + 1
  have hE : 0 < E := by dsimp only [E]; positivity
  let η := min 1 (ε / (2 * E))
  have hη : 0 < η := lt_min zero_lt_one (div_pos hε (mul_pos (by norm_num) hE))
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηE : η * E < ε := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num) hE)).mp (min_le_right 1 (ε / (2 * E)))
    dsimp only [η]
    nlinarith
  have hφt : Tendsto (fun r : C(ℝ, ℂ) × C(ℝ × ℝ, ℂ) => r.1)
      (𝓝[perSet M ×ˢ linSpace M] q) (𝓝 q.1) :=
    continuous_fst.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hzt : Tendsto (fun r : C(ℝ, ℂ) × C(ℝ × ℝ, ℂ) => r.2)
      (𝓝[perSet M ×ˢ linSpace M] q) (𝓝 q.2) :=
    continuous_snd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hφu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hφt
    (Icc 0 (2 * Real.pi * M)) isCompact_Icc
  have hzu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hzt
    (Icc 0 T ×ˢ Icc 0 (2 * Real.pi * M)) (isCompact_Icc.prod isCompact_Icc)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hφu η hη,
    Metric.tendstoUniformlyOn_iff.mp hzu η hη, self_mem_nhdsWithin] with r hrφ hrz hr
  have hrφb := periodic_buc (2 * Real.pi * M) (by positivity) r.1 hr.1
  have hrzF := linSpace_forcing M hM r.2 hr.2
  have hdφ (x : ℝ) : ‖r.1 x - q.1 x‖ ≤ η := by
    have hper : Function.Periodic (fun y => r.1 y - q.1 y) (2 * Real.pi * M) :=
      hr.1.sub hq.1
    obtain ⟨y, hy, heq⟩ := hper.exists_mem_Ico₀ (by positivity) x
    rw [heq, ← dist_eq_norm, dist_comm]
    exact (hrφ y ⟨hy.1, hy.2.le⟩).le
  have hdz (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) : ‖r.2 (t, x) - q.2 (t, x)‖ ≤ η := by
    have hper : Function.Periodic (fun y => r.2 (t, y) - q.2 (t, y)) (2 * Real.pi * M) := by
      intro y
      dsimp only
      rw [hr.2.2.1 t y, hq.2.2.1 t y]
    obtain ⟨y, hy, heq⟩ := hper.exists_mem_Ico₀ (by positivity) x
    rw [heq, ← dist_eq_norm, dist_comm]
    exact (hrz (t, y) ⟨ht, hy.1, hy.2.le⟩).le
  have hφρ (x : ℝ) : ‖r.1 x‖ ≤ ρ ∧ ‖q.1 x‖ ≤ ρ := by
    have hh := norm_le_norm_add_norm_sub (q.1 x) (r.1 x)
    rw [norm_sub_rev] at hh
    have hc := hC x
    have hd := hdφ x
    dsimp only [ρ]
    constructor <;> linarith [le_max_left C 0]
  have hzρ (t : ℝ) (ht : t ∈ Icc 0 T) (x : ℝ) :
      ‖r.2 (t, x)‖ ≤ ρz ∧ ‖q.2 (t, x)‖ ≤ ρz := by
    have hh := norm_le_norm_add_norm_sub (q.2 (t, x)) (r.2 (t, x))
    rw [norm_sub_rev] at hh
    have hd := hD t ht x
    have hz := hdz t ht x
    dsimp only [ρz]
    constructor <;> linarith [le_max_left D 0]
  intro k hk
  have ht := hKt k hk
  have hbound := norm_remSol_sub_le p T ρ ρz η η hp hT r.1 q.1 hrφb hqφ r.2 q.2 hrzF hqz
    hφρ hzρ hdφ hdz (max k.1 0) ht k.2
  have hvr := isRemSol_remSol p hp r.1 hrφb r.2 hrzF
  have hvq := isRemSol_remSol p hp q.1 hqφ q.2 hqz
  rw [dist_comm, dist_eq_norm]
  change ‖(remSol p r.1 r.2 (k.1, k.2) + r.2 (k.1, k.2)) -
    (remSol p q.1 q.2 (k.1, k.2) + q.2 (k.1, k.2))‖ < ε
  rw [hvr.1 k.1 k.2, hvq.1 k.1 k.2, hr.2.1 k.1 k.2, hq.2.1 k.1 k.2]
  have htri : ‖(remSol p r.1 r.2 (max k.1 0, k.2) + r.2 (max k.1 0, k.2)) -
      (remSol p q.1 q.2 (max k.1 0, k.2) + q.2 (max k.1 0, k.2))‖ ≤ η * E := by
    rw [show (remSol p r.1 r.2 (max k.1 0, k.2) + r.2 (max k.1 0, k.2)) -
      (remSol p q.1 q.2 (max k.1 0, k.2) + q.2 (max k.1 0, k.2)) =
      (remSol p r.1 r.2 (max k.1 0, k.2) - remSol p q.1 q.2 (max k.1 0, k.2)) +
      (r.2 (max k.1 0, k.2) - q.2 (max k.1 0, k.2)) by ring]
    have hh := (norm_add_le _ _).trans (add_le_add hbound (hdz _ ht k.2))
    dsimp only [Λ, E]
    nlinarith
  exact htri.trans_lt hηE

/-- [R5](i): the extended solution map is Borel. -/
theorem measurable_shePsiExt (p M : ℝ) (hp : 1 < p) (hM : 0 < M) :
    Measurable fun q : C(ℝ, ℂ) × C(ℝ × ℝ, ℂ) ↦ shePsiExt p M q.1 q.2 := by
  classical
  have hper : IsClosed (perSet M) := by
    simpa only [perSet, Function.Periodic, Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ => isClosed_eq
        (continuous_eval_const (x + 2 * Real.pi * M)) (continuous_eval_const x))
  have hclamp : IsClosed {z : C(ℝ × ℝ, ℂ) |
      ∀ t x, z (t, x) = z (max t 0, x)} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun t : ℝ => isClosed_iInter fun x : ℝ =>
        isClosed_eq (continuous_eval_const (t, x)) (continuous_eval_const (max t 0, x)))
  have hperiod : IsClosed {z : C(ℝ × ℝ, ℂ) |
      ∀ t x, z (t, x + 2 * Real.pi * M) = z (t, x)} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun t : ℝ => isClosed_iInter fun x : ℝ => isClosed_eq
        (continuous_eval_const (t, x + 2 * Real.pi * M)) (continuous_eval_const (t, x)))
  have hzero : IsClosed {z : C(ℝ × ℝ, ℂ) | ∀ x, z (0, x) = 0} := by
    simpa only [Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ => isClosed_eq (continuous_eval_const (0, x)) continuous_const)
  have hlin : IsClosed (linSpace M) := hclamp.inter (hperiod.inter hzero)
  have hconst : Continuous (fun q : C(ℝ, ℂ) × C(ℝ × ℝ, ℂ) => constPath q.1) :=
    (ContinuousMap.continuous_precomp ⟨Prod.snd, continuous_snd⟩).comp continuous_fst
  exact (continuousOn_shePsi p M hp hM).measurable_piecewise hconst.continuousOn
    (hper.prod hlin).measurableSet

end InfiniteVolume.Stochastic
