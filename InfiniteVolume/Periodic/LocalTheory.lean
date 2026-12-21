module

public import InfiniteVolume.Periodic.Sobolev
public import InfiniteVolume.Periodic.SpaceY
public import InfiniteVolume.Periodic.Duhamel
public import InfiniteVolume.Periodic.NonlinearY

import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import InfiniteVolume.Periodic.NonlinearEstimates

/-!
# Local existence and uniqueness for periodic strong solutions

The `Y` estimates give local existence by Picard iteration and unconditional uniqueness
by a clopen argument. Representatives patch on arbitrary overlapping intervals. Applying
a bounded Fourier functional to Duhamel gives the scalar coefficient equation through
absolute continuity, requiring only integrability of the nonlinear term. Section 5 of
`docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `γ = (p - 1)/θ` (§5). -/
noncomputable def localExponent (p : ℝ) : ℝ := (p - 1) / theta p

/-- `δ(K) = min{1, c₀ K^{-γ}}` (§5), with the constant `c₀` supplied by the theorems. -/
noncomputable def localTime (c₀ γ K : ℝ) : ℝ := min 1 (c₀ * K ^ (-γ))

/-- Definition 5.1: `u` is a `Q`-strong solution on `J` with `u(t₀) = ψ` and `C`-representative
`w` (one representative on all of `J`; `Q` is the projection onto the modes `Λ`). Intended for an
interval `J` (`J.OrdConnected`): otherwise the oriented Duhamel integral over `[t₀, t]` can leave
`J` and is then the junk value `0`; every theorem about a general `J` assumes `J.OrdConnected`. -/
def IsStrongSol (p L : ℝ) (Λ : Set ℤ) (J : Set ℝ) (t₀ : ℝ) (ψ : Hsig) (u : ℝ → Hsig)
    (w : ℝ → ℝ →ᵇ ℂ) : Prop :=
  t₀ ∈ J ∧ (∀ a b, Set.Icc a b ⊆ J → IsYRep L (Set.Icc a b) u w) ∧
    ∀ t ∈ J, u t = prop L (t - t₀) ψ + duhamel L t₀ (fun s ↦ nonlinH p L Λ (w s)) t

end InfiniteVolume.Periodic

end

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace InfiniteVolume.Periodic

/-- The Duhamel formula attains its prescribed initial value. -/
theorem IsStrongSol.apply_initial {p L : ℝ} {Λ : Set ℤ} {J : Set ℝ} {t₀ : ℝ} {ψ : Hsig}
    {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ} (h : IsStrongSol p L Λ J t₀ ψ u w) : u t₀ = ψ := by
  have hh := h.2.2 t₀ h.1
  simpa only [sub_self, prop_zero, ContinuousLinearMap.id_apply, duhamel,
    intervalIntegral.integral_same, smul_zero, neg_zero, add_zero] using hh

private theorem mode_eq_zero_of_nonpos (L : ℝ) (hL : L ≤ 0) (k : ℤ) (x : ℝ) :
    mode L k x = 0 := by
  have hb : 2 * Real.pi * L ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hL
  have hr : (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) = 0 := by
    rw [Real.rpow_def_of_nonpos hb]
    rw [ite_eq_right (by norm_num : -(1 / 2 : ℝ) ≠ 0)]
    split_ifs
    · rfl
    · rw [show -(1 / 2 : ℝ) * Real.pi = -(Real.pi / 2) by ring,
        Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  change (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * _ = 0
  rw [hr, Complex.ofReal_zero, zero_mul]

private theorem nonlinH_eq_zero_of_nonpos (p L : ℝ) (hL : L ≤ 0) (Λ : Set ℤ)
    (f : ℝ → ℂ) : nonlinH p L Λ f = 0 := by
  classical
  have hc (k : ℤ) : coeff L k (fun x ↦ nlsNonlin p (f x)) = 0 := by
    unfold coeff
    simp only [mode_eq_zero_of_nonpos L hL, map_zero, mul_zero, intervalIntegral.integral_zero]
  have he : (Λ.indicator (fun k ↦ coeff L k (fun x ↦ nlsNonlin p (f x)))) = 0 := by
    funext k
    simp only [Set.indicator, hc]
    split_ifs <;> rfl
  unfold nonlinH
  rw [he]
  unfold ofCoeff
  have hm : Memℓp (fun k : ℤ ↦ (((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ)) * (0 : ℤ → ℂ) k) 2 := by
    simp only [Pi.zero_apply, mul_zero]
    rw [show (fun _ : ℤ ↦ (0 : ℂ)) = (0 : ℤ → ℂ) from funext fun _ ↦ rfl]
    simpa only [lp.coeFn_zero] using lp.memℓp (0 : Hsig)
  rw [dite_eq_left hm]
  apply Subtype.ext
  funext k
  simp only [Pi.zero_apply, mul_zero, lp.coeFn_zero]

/-- Changing a compatible representative preserves the strong-solution formula. -/
theorem IsStrongSol.congr_rep {p L : ℝ} {Λ : Set ℤ} {J : Set ℝ} {t₀ : ℝ} {ψ : Hsig}
    {u : ℝ → Hsig} {w w' : ℝ → ℝ →ᵇ ℂ} (hJ : J.OrdConnected)
    (h : IsStrongSol p L Λ J t₀ ψ u w)
    (h' : ∀ a b, Set.Icc a b ⊆ J → IsYRep L (Set.Icc a b) u w') :
    IsStrongSol p L Λ J t₀ ψ u w' := by
  refine ⟨h.1, h', fun t ht ↦ ?_⟩
  rw [h.2.2 t ht]
  refine congrArg (HAdd.hAdd _) ?_
  unfold duhamel
  congr 2
  by_cases hL : 0 < L
  · have hsub : Set.uIcc t₀ t ⊆ J := hJ.uIcc_subset h.1 ht
    have heq := (h.2.1 (min t₀ t) (max t₀ t) hsub).ae_eq hL
      (h' (min t₀ t) (max t₀ t) hsub)
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp heq] with s hs
    intro hst
    rw [hs (Set.uIoc_subset_uIcc hst)]
  · have hL' : L ≤ 0 := le_of_not_gt hL
    simp only [nonlinH_eq_zero_of_nonpos p L hL', map_zero, intervalIntegral.integral_zero]

private theorem continuous_prop_joint_aux (L : ℝ) :
    Continuous (fun z : ℝ × Hsig ↦ prop L z.1 z.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro t
    apply Isometry.lipschitzWith
    apply Isometry.of_dist_eq
    intro f g
    rw [dist_eq_norm, ← map_sub, norm_prop, dist_eq_norm]
  · exact continuous_prop_apply L

private theorem integrable_prop_aux (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (G : ℝ → Hsig) (μ : Measure ℝ) (hG : Integrable G μ) :
    Integrable (fun s ↦ prop L (f s) (G s)) μ := by
  have hm : AEStronglyMeasurable (fun s ↦ prop L (f s) (G s)) μ :=
    (continuous_prop_joint_aux L).comp_aestronglyMeasurable (f := fun s ↦ (f s, G s))
      (hf.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)
  exact hG.norm.mono' hm (Eventually.of_forall fun s ↦ (norm_prop L (f s) (G s)).le)

private theorem intervalIntegrable_prop_aux (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (G : ℝ → Hsig) (a b : ℝ) (hG : IntervalIntegrable G volume a b) :
    IntervalIntegrable (fun s ↦ prop L (f s) (G s)) volume a b :=
  ⟨integrable_prop_aux L f hf G _ hG.1, integrable_prop_aux L f hf G _ hG.2⟩

private theorem duhamel_recenter_aux (L t₀ t₁ t : ℝ) (G : ℝ → Hsig)
    (h₀ : IntervalIntegrable G volume t₀ t₁) (h₁ : IntervalIntegrable G volume t₁ t) :
    duhamel L t₀ G t = prop L (t - t₁) (duhamel L t₀ G t₁) + duhamel L t₁ G t := by
  have hi₀ := intervalIntegrable_prop_aux L (fun s ↦ t₁ - s) (by fun_prop) G t₀ t₁ h₀
  have hi₀' := intervalIntegrable_prop_aux L (fun s ↦ t - s) (by fun_prop) G t₀ t₁ h₀
  have hi₁ := intervalIntegrable_prop_aux L (fun s ↦ t - s) (by fun_prop) G t₁ t h₁
  unfold duhamel
  rw [map_neg, map_smul, ← (prop L (t - t₁)).intervalIntegral_comp_comm hi₀]
  have he : (fun s ↦ prop L (t - t₁) (prop L (t₁ - s) (G s))) =
      fun s ↦ prop L (t - s) (G s) := by
    funext s
    rw [← ContinuousLinearMap.comp_apply, ← prop_add,
      show t - t₁ + (t₁ - s) = t - s by ring]
  rw [he, ← neg_add, ← smul_add, intervalIntegral.integral_add_adjacent_intervals hi₀' hi₁]

private theorem strong_nonlin_interval {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) {Λ : Set ℤ} {J : Set ℝ} {t₀ : ℝ} {ψ : Hsig}
    {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ} (h : IsStrongSol p L Λ J t₀ ψ u w)
    (a b : ℝ) (hab : Set.uIcc a b ⊆ J) :
    IntervalIntegrable (fun s ↦ nonlinH p L Λ (w s)) volume a b := by
  obtain ⟨C, _, hC⟩ := lintegral_nonlinH_le p hp3 hp5
  exact ((hC L hL (min a b) (max a b) min_le_max Λ u w
    (h.2.1 _ _ hab)).1).intervalIntegrable

/-- A strong solution may be re-centered and restricted to an interval. -/
theorem IsStrongSol.recenter {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L) {Λ : Set ℤ}
    {J J' : Set ℝ} {t₀ : ℝ} {ψ : Hsig} {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (h : IsStrongSol p L Λ J t₀ ψ u w) (hJ : J.OrdConnected) (hJ' : J'.OrdConnected)
    (hJ'J : J' ⊆ J) {t₁ : ℝ} (ht₁ : t₁ ∈ J') : IsStrongSol p L Λ J' t₁ (u t₁) u w := by
  refine ⟨ht₁, fun a b hab ↦ h.2.1 a b (hab.trans hJ'J), fun t ht ↦ ?_⟩
  have h₀ := strong_nonlin_interval hp3 hp5 hL h t₀ t₁ (hJ.uIcc_subset h.1 (hJ'J ht₁))
  have h₁ := strong_nonlin_interval hp3 hp5 hL h t₁ t
    ((hJ'.uIcc_subset ht₁ ht).trans hJ'J)
  have hd := duhamel_recenter_aux L t₀ t₁ t (fun s ↦ nonlinH p L Λ (w s)) h₀ h₁
  rw [h.2.2 t (hJ'J ht), h.2.2 t₁ (hJ'J ht₁), map_add,
    ← ContinuousLinearMap.comp_apply, ← prop_add,
    show t - t₁ + (t₁ - t₀) = t - t₀ by ring, hd]
  abel

private theorem yNorm_neg_aux (I : Set ℝ) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ) :
    yNorm I (-u) (-w) = yNorm I u w := by
  unfold yNorm
  simp only [Pi.neg_apply, enorm_neg, eLpNorm_neg]

private theorem yNorm_sub_le_aux {L : ℝ} {I : Set ℝ} {u v : ℝ → Hsig}
    {w z : ℝ → ℝ →ᵇ ℂ} (hu : IsYRep L I u w) (hv : IsYRep L I v z) :
    yNorm I (u - v) (w - z) ≤ yNorm I u w + yNorm I v z := by
  have hh := yNorm_add_le hu (hv.const_smul (-1))
  simpa only [neg_one_smul, ← sub_eq_add_neg, yNorm_neg_aux] using hh

private theorem yNorm_sub_comm_aux (I : Set ℝ) (u v : ℝ → Hsig)
    (w z : ℝ → ℝ →ᵇ ℂ) : yNorm I (u - v) (w - z) = yNorm I (v - u) (z - w) := by
  rw [← yNorm_neg_aux I (u - v) (w - z), neg_sub, neg_sub]

private theorem yNorm_finite_aux {L a b : ℝ} {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (h : IsYRep L (Set.Icc a b) u w) : yNorm (Set.Icc a b) u w < ⊤ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.1
  have hs : (⨆ t ∈ Set.Icc a b, ‖u t‖ₑ) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB t ht)
  exact ENNReal.add_lt_top.mpr ⟨hs.trans_lt ENNReal.ofReal_lt_top, h.2.2.2.1⟩

private theorem point_le_yNorm_aux (a b : ℝ) (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ)
    (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖u t‖ₑ ≤ yNorm (Set.Icc a b) u w := by
  apply le_add_right
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

private theorem yNorm_le_of_rep_aux {L a b : ℝ} (hL : 0 < L)
    {u v : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ} {B : ℝ≥0∞}
    (hrep : IsYRep L (Set.Icc a b) u w) (heq : Set.EqOn v u (Set.Icc a b))
    (hb : ∃ z, IsYRep L (Set.Icc a b) v z ∧ yNorm (Set.Icc a b) v z ≤ B) :
    yNorm (Set.Icc a b) u w ≤ B := by
  obtain ⟨z, hz, hbound⟩ := hb
  have he := hrep.ae_eq hL (hz.congr heq)
  unfold yNorm
  rw [eLpNorm_congr_ae he]
  change yNorm (Set.Icc a b) u z ≤ B
  rw [← yNorm_congr heq]
  exact hbound

private theorem strong_difference_bound_aux {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) (C₁ Cₙ : ℝ)
    (hduh : ∀ a b t₀ : ℝ, t₀ ∈ Set.Icc a b → b - a ≤ 2 → ∀ G : ℝ → Hsig,
      IntegrableOn G (Set.Icc a b) → ∃ w, IsYRep L (Set.Icc a b) (duhamel L t₀ G) w ∧
        yNorm (Set.Icc a b) (duhamel L t₀ G) w ≤
          ENNReal.ofReal C₁ * ∫⁻ s in Set.Icc a b, ‖G s‖ₑ)
    (hsub : ∀ a b : ℝ, a ≤ b → ∀ (Λ : Set ℤ) (u v : ℝ → Hsig)
      (w z : ℝ → ℝ →ᵇ ℂ), IsYRep L (Set.Icc a b) u w → IsYRep L (Set.Icc a b) v z →
        ∫⁻ s in Set.Icc a b, ‖nonlinH p L Λ (w s) - nonlinH p L Λ (z s)‖ₑ ≤
          ENNReal.ofReal Cₙ * ENNReal.ofReal ((b - a) ^ theta p) *
            (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1) *
              yNorm (Set.Icc a b) (u - v) (w - z))
    {Λ : Set ℤ} {a b t₀ : ℝ} {ψ : Hsig} {u v : ℝ → Hsig} {w z : ℝ → ℝ →ᵇ ℂ}
    (hu : IsStrongSol p L Λ (Set.Icc a b) t₀ ψ u w)
    (hv : IsStrongSol p L Λ (Set.Icc a b) t₀ ψ v z) (hba : b - a ≤ 2) :
    yNorm (Set.Icc a b) (u - v) (w - z) ≤
      ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ * ENNReal.ofReal ((b - a) ^ theta p) *
        (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1) *
          yNorm (Set.Icc a b) (u - v) (w - z) := by
  let F := fun s ↦ nonlinH p L Λ (w s)
  let G := fun s ↦ nonlinH p L Λ (z s)
  have hiF := strong_nonlin_interval hp3 hp5 hL hu a b
    (by rw [Set.uIcc_of_le (hu.1.1.trans hu.1.2)])
  have hiG := strong_nonlin_interval hp3 hp5 hL hv a b
    (by rw [Set.uIcc_of_le (hv.1.1.trans hv.1.2)])
  have hF : IntegrableOn F (Set.Icc a b) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hu.1.1.trans hu.1.2)).mp hiF
  have hG : IntegrableOn G (Set.Icc a b) := by
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (hv.1.1.trans hv.1.2)).mp hiG
  have heq : Set.EqOn (duhamel L t₀ (F - G)) (u - v) (Set.Icc a b) := by
    intro t ht
    rw [duhamel_sub L t₀ a b F G hF hG hu.1 t ht]
    change _ = u t - v t
    rw [hu.2.2 t ht, hv.2.2 t ht]
    abel
  apply (yNorm_le_of_rep_aux hL ((hu.2.1 a b Set.Subset.rfl).sub
    (hv.2.1 a b Set.Subset.rfl)) heq (hduh a b t₀ hu.1 hba (F - G) (hF.sub hG))).trans
  have hh := hsub a b (hu.1.1.trans hu.1.2) Λ u v w z
    (hu.2.1 a b Set.Subset.rfl) (hv.2.1 a b Set.Subset.rfl)
  calc
    _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal Cₙ * ENNReal.ofReal ((b - a) ^ theta p) *
        (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1) *
          yNorm (Set.Icc a b) (u - v) (w - z)) := by
      gcongr
      exact hh
    _ = _ := by ac_rfl

private theorem small_interval_aux {p : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (C₁ Cₙ : ℝ)
    (R : ℝ≥0∞) (hR : R < ⊤) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ ℓ : ℝ, 0 ≤ ℓ → ℓ ≤ 2 * δ →
      ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ * ENNReal.ofReal (ℓ ^ theta p) *
        R ^ (p - 1) < 1 := by
  have hθ : 0 < theta p := by unfold theta; linarith
  let A := ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ * R ^ (p - 1)
  have hA : A ≠ ⊤ := by
    apply ENNReal.mul_ne_top
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    · exact (ENNReal.rpow_lt_top_of_nonneg (by linarith : 0 ≤ p - 1) hR.ne).ne
  obtain ⟨ε, hε, hεA⟩ := ENNReal.exists_nnreal_pos_mul_lt hA (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
  let δ := min 1 ((ε : ℝ) ^ (theta p)⁻¹) / 2
  have he : (0 : ℝ) < ε := hε
  have hd : 0 < δ := half_pos (lt_min zero_lt_one (Real.rpow_pos_of_pos he _))
  refine ⟨δ, hd, ?_, ?_⟩
  · dsimp [δ]; linarith [min_le_left (1 : ℝ) ((ε : ℝ) ^ (theta p)⁻¹)]
  · intro ℓ hℓ hl
    have hl' : ℓ ≤ (ε : ℝ) ^ (theta p)⁻¹ := by
      dsimp [δ] at hl
      linarith [min_le_right (1 : ℝ) ((ε : ℝ) ^ (theta p)⁻¹)]
    have hr : ℓ ^ theta p ≤ (ε : ℝ) := by
      calc
        _ ≤ ((ε : ℝ) ^ (theta p)⁻¹) ^ theta p :=
          Real.rpow_le_rpow hℓ hl' hθ.le
        _ = _ := Real.rpow_inv_rpow he.le hθ.ne'
    calc
      _ ≤ ENNReal.ofReal (ε : ℝ) * A := by
        dsimp [A]
        calc
          _ ≤ ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ * ENNReal.ofReal (ε : ℝ) *
              R ^ (p - 1) := by gcongr
          _ = _ := by ac_rfl
      _ < 1 := by simpa only [ENNReal.ofReal_coe_nnreal] using hεA

private theorem strong_eqOn_compact_aux {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) {Λ : Set ℤ} {a b t₀ t₀' : ℝ} {ψ ψ' : Hsig}
    {u v : ℝ → Hsig} {w z : ℝ → ℝ →ᵇ ℂ}
    (hu : IsStrongSol p L Λ (Set.Icc a b) t₀ ψ u w)
    (hv : IsStrongSol p L Λ (Set.Icc a b) t₀' ψ' v z)
    {t₁ : ℝ} (ht₁ : t₁ ∈ Set.Icc a b) (heq : u t₁ = v t₁) :
    Set.EqOn u v (Set.Icc a b) := by
  obtain ⟨C₁, _, hduh⟩ := exists_isYRep_duhamel L hL
  obtain ⟨Cₙ, _, hsub⟩ := lintegral_nonlinH_sub_le p hp3 hp5
  have hwu := hu.2.1 a b Set.Subset.rfl
  have hwv := hv.2.1 a b Set.Subset.rfl
  let R := yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z
  have hR : R < ⊤ := ENNReal.add_lt_top.mpr
    ⟨yNorm_finite_aux hwu, yNorm_finite_aux hwv⟩
  obtain ⟨δ, hδ, hδ1, hsmall⟩ := small_interval_aux hp3 hp5 C₁ Cₙ R hR
  let S : Set (Set.Icc a b) := {t | u t = v t}
  have hclosed : IsClosed S := isClosed_eq hwu.1.domRestrict
    hwv.1.domRestrict
  have hopen : IsOpen S := by
    apply Metric.isOpen_iff.mpr
    intro s hs
    refine ⟨δ, hδ, ?_⟩
    let c := max a (s - δ)
    let d := min b (s + δ)
    have hsubI : Set.Icc c d ⊆ Set.Icc a b := by
      intro t ht
      exact ⟨(le_max_left _ _).trans ht.1, ht.2.trans (min_le_left _ _)⟩
    have hsI : (s : ℝ) ∈ Set.Icc c d := by
      constructor
      · exact max_le s.property.1 (by linarith)
      · exact le_min s.property.2 (by linarith)
    have hlen : d - c ≤ 2 * δ := by
      dsimp [c, d]
      linarith [min_le_right b ((s : ℝ) + δ), le_max_right a ((s : ℝ) - δ)]
    have hu' := hu.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc
      hsubI hsI
    have hv' := hv.recenter hp3 hp5 hL Set.ordConnected_Icc Set.ordConnected_Icc
      hsubI hsI
    have hs' : u s = v s := hs
    rw [← hs'] at hv'
    have hbound := strong_difference_bound_aux hp3 hp5 hL C₁ Cₙ hduh
      (hsub L hL) hu' hv' (hlen.trans (by linarith))
    let D := yNorm (Set.Icc c d) (u - v) (w - z)
    have hD : D < ⊤ := yNorm_finite_aux ((hwu.mono hsubI).sub (hwv.mono hsubI))
    have hfactor : ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ *
        ENNReal.ofReal ((d - c) ^ theta p) *
          (yNorm (Set.Icc c d) u w + yNorm (Set.Icc c d) v z) ^ (p - 1) < 1 := by
      apply lt_of_le_of_lt _ (hsmall (d - c) (sub_nonneg.mpr (hsI.1.trans hsI.2)) hlen)
      gcongr
      · linarith
      · exact add_le_add (yNorm_mono hsubI u w) (yNorm_mono hsubI v z)
    have hzero : D = 0 := by
      by_contra hn
      exact (not_lt_of_ge hbound) (by
        simpa only [one_mul] using ENNReal.mul_lt_mul_left hn hD.ne hfactor)
    intro t ht
    have ht' : |(t : ℝ) - s| < δ := by
      simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using ht
    have htI : (t : ℝ) ∈ Set.Icc c d := by
      constructor
      · exact max_le t.property.1 (by linarith [(abs_lt.mp ht').1])
      · exact le_min t.property.2 (by linarith [(abs_lt.mp ht').2])
    have hpt := point_le_yNorm_aux c d (u - v) (w - z) t htI
    change ‖u t - v t‖ₑ ≤ D at hpt
    rw [hzero] at hpt
    exact sub_eq_zero.mp (enorm_eq_zero.mp (le_antisymm hpt zero_le))
  have : PreconnectedSpace (Set.Icc a b) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hall : S = Set.univ := (show IsClopen S from ⟨hclosed, hopen⟩).eq_univ
    ⟨⟨t₁, ht₁⟩, heq⟩
  intro t ht
  have hmem : (⟨t, ht⟩ : Set.Icc a b) ∈ S := by rw [hall]; trivial
  exact hmem

/-- Two strong solutions agreeing at one time agree throughout their interval. -/
theorem IsStrongSol.eqOn {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L) {Λ : Set ℤ}
    {J : Set ℝ} (hJ : J.OrdConnected) {t₀ t₀' : ℝ} {ψ ψ' : Hsig} {u v : ℝ → Hsig}
    {w w' : ℝ → ℝ →ᵇ ℂ} (hu : IsStrongSol p L Λ J t₀ ψ u w)
    (hv : IsStrongSol p L Λ J t₀' ψ' v w') {t₁ : ℝ} (ht₁ : t₁ ∈ J) (h : u t₁ = v t₁) :
    Set.EqOn u v J := by
  intro t ht
  have hsub : Set.Icc (min t₁ t) (max t₁ t) ⊆ J := hJ.uIcc_subset ht₁ ht
  have hm : t₁ ∈ Set.Icc (min t₁ t) (max t₁ t) := Set.left_mem_uIcc
  have hu' := hu.recenter hp3 hp5 hL hJ Set.ordConnected_Icc hsub hm
  have hv' := hv.recenter hp3 hp5 hL hJ Set.ordConnected_Icc hsub hm
  exact strong_eqOn_compact_aux hp3 hp5 hL hu' hv' hm h Set.right_mem_uIcc

private theorem yNorm_zero_aux (I : Set ℝ) :
    yNorm I (0 : ℝ → Hsig) (0 : ℝ → ℝ →ᵇ ℂ) = 0 := by
  simp only [yNorm, Pi.zero_apply, enorm_zero, eLpNorm_zero, add_zero]
  exact le_antisymm (iSup_le fun _ ↦ iSup_le fun _ ↦ le_rfl) zero_le

private theorem yNorm_triangle_aux {L : ℝ} {I : Set ℝ} {u v z : ℝ → Hsig}
    {w w' w'' : ℝ → ℝ →ᵇ ℂ} (hu : IsYRep L I u w) (hv : IsYRep L I v w')
    (hz : IsYRep L I z w'') :
    yNorm I (u - z) (w - w'') ≤
      yNorm I (u - v) (w - w') + yNorm I (v - z) (w' - w'') := by
  simpa only [sub_add_sub_cancel] using yNorm_add_le (hu.sub hv) (hv.sub hz)

private theorem yNorm_tendsto_point_aux {a b : ℝ} (u : ℕ → ℝ → Hsig)
    (w : ℕ → ℝ → ℝ →ᵇ ℂ) (v : ℝ → Hsig) (z : ℝ → ℝ →ᵇ ℂ)
    (hlim : Tendsto (fun n ↦ yNorm (Set.Icc a b) (u n - v) (w n - z))
      atTop (𝓝 0)) (t : ℝ) (ht : t ∈ Set.Icc a b) :
    Tendsto (fun n ↦ u n t) atTop (𝓝 (v t)) := by
  apply tendsto_iff_edist_tendsto_0.mpr
  simp only [edist_eq_enorm_sub]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ zero_le) (fun n ↦ point_le_yNorm_aux a b (u n - v) (w n - z) t ht)

private theorem contraction_limit_aux {L a b : ℝ} {B : ℝ≥0∞}
    (hB : B < ⊤)
    (A : Type) (U : A → ℝ → Hsig) (W : A → ℝ → ℝ →ᵇ ℂ)
    (hrep : ∀ q, IsYRep L (Set.Icc a b) (U q) (W q))
    (hball : ∀ q, yNorm (Set.Icc a b) (U q) (W q) ≤ B)
    (lift : ∀ u w, IsYRep L (Set.Icc a b) u w → yNorm (Set.Icc a b) u w ≤ B →
      ∃ q, Set.EqOn (U q) u (Set.Icc a b) ∧ W q = w)
    (Γ : A → A) (q₀ : A)
    (hc : ∀ q r, yNorm (Set.Icc a b) (U (Γ q) - U (Γ r)) (W (Γ q) - W (Γ r)) ≤
      (1 / 2 : ℝ≥0∞) * yNorm (Set.Icc a b) (U q - U r) (W q - W r)) :
    ∃ q, Set.EqOn (U q) (U (Γ q)) (Set.Icc a b) := by
  classical
  let d := fun q r ↦ yNorm (Set.Icc a b) (U q - U r) (W q - W r)
  let : PseudoEMetricSpace A := PseudoEMetricSpace.ofEDist d
    (fun q ↦ by simp only [d, sub_self, yNorm_zero_aux])
    (fun q r ↦ yNorm_sub_comm_aux _ _ _ _ _)
    (fun q r s ↦ yNorm_triangle_aux (hrep q) (hrep r) (hrep s))
  let q : ℕ → A := fun n ↦ Γ^[n] q₀
  have hq (n : ℕ) : q (n + 1) = Γ (q n) := Function.iterate_succ_apply' Γ n q₀
  have hstep (n : ℕ) : edist (q n) (q (n + 1)) ≤
      d q₀ (Γ q₀) * (1 / 2 : ℝ≥0∞) ^ n := by
    induction n with
    | zero =>
      change d q₀ (Γ q₀) ≤ d q₀ (Γ q₀) * (1 / 2 : ℝ≥0∞) ^ 0
      rw [pow_zero, mul_one]
    | succ n ih =>
      change d (q n) (q (n + 1)) ≤ _ at ih
      change d (q (n + 1)) (q (n + 2)) ≤ _
      rw [hq n, hq (n + 1)]
      calc
        _ ≤ (1 / 2 : ℝ≥0∞) * d (q n) (q (n + 1)) := hc _ _
        _ ≤ (1 / 2 : ℝ≥0∞) * (d q₀ (Γ q₀) * (1 / 2 : ℝ≥0∞) ^ n) := by
          gcongr
        _ = _ := by rw [pow_succ]; ac_rfl
  have hd : d q₀ (Γ q₀) ≠ ⊤ := (lt_of_le_of_lt
    (yNorm_sub_le_aux (hrep q₀) (hrep (Γ q₀)))
    (ENNReal.add_lt_top.mpr ⟨(hball q₀).trans_lt hB, (hball (Γ q₀)).trans_lt hB⟩)).ne
  have hC := cauchySeq_of_edist_le_geometric (1 / 2 : ℝ≥0∞) (d q₀ (Γ q₀))
    (by norm_num) hd hstep
  obtain ⟨u, w, hu, hlim⟩ := exists_isYRep_limit (fun n ↦ U (q n))
    (fun n ↦ W (q n)) (fun n ↦ hrep (q n)) (by
      intro ε hε
      obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hC ε hε
      exact ⟨N, fun m n hm hn ↦ hN m hm n hn⟩)
  have hnorm : yNorm (Set.Icc a b) u w ≤ B := by
    have hb (n : ℕ) : yNorm (Set.Icc a b) u w ≤
        yNorm (Set.Icc a b) (U (q n) - u) (W (q n) - w) + B := by
      have hh := yNorm_add_le (hu.sub (hrep (q n))) (hrep (q n))
      rw [sub_add_cancel, sub_add_cancel, yNorm_sub_comm_aux] at hh
      exact hh.trans (add_le_add le_rfl (hball (q n)))
    have ht := hlim.add_const B
    rw [zero_add] at ht
    exact ge_of_tendsto' ht hb
  obtain ⟨r, hr, hwr⟩ := lift u w hu hnorm
  have hlimr : Tendsto (fun n ↦ d (q n) r) atTop (𝓝 0) := by
    have he (n : ℕ) : d (q n) r =
        yNorm (Set.Icc a b) (U (q n) - u) (W (q n) - w) := by
      dsimp [d]
      rw [hwr]
      apply yNorm_congr
      intro t ht
      change U (q n) t - U r t = U (q n) t - u t
      rw [hr ht]
    simpa only [he] using hlim
  have hlimΓ : Tendsto (fun n ↦ d (Γ (q n)) (Γ r)) atTop (𝓝 0) := by
    have hh := ENNReal.Tendsto.const_mul hlimr (Or.inr (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun _ ↦ zero_le) (fun n ↦ hc (q n) r)
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc a b) :
      Tendsto (fun n ↦ U (q n) t) atTop (𝓝 (U r t)) :=
    yNorm_tendsto_point_aux (fun n ↦ U (q n)) (fun n ↦ W (q n)) (U r) (W r) hlimr t ht
  refine ⟨r, ?_⟩
  intro t ht
  have hpointΓ : Tendsto (fun n ↦ U (Γ (q n)) t) atTop (𝓝 (U (Γ r) t)) :=
    yNorm_tendsto_point_aux (fun n ↦ U (Γ (q n))) (fun n ↦ W (Γ (q n)))
      (U (Γ r)) (W (Γ r)) hlimΓ t ht
  have hs := (hpoint t ht).comp (tendsto_add_atTop_nat 1)
  change Tendsto (fun n ↦ U (q (n + 1)) t) atTop (𝓝 (U r t)) at hs
  simp only [hq] at hs
  exact tendsto_nhds_unique hs hpointΓ

private theorem local_smallness_aux {p : ℝ} (_hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    {C₁ Cₙ : ℝ} (hC₁ : 0 < C₁) (hCₙ : 0 < Cₙ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ K : ℝ, 1 ≤ K → ∀ ℓ : ℝ, 0 ≤ ℓ →
      ℓ ≤ 2 * localTime c₀ (localExponent p) K →
        C₁ * Cₙ * ℓ ^ theta p * (4 * C₁ * K) ^ (p - 1) ≤ 1 / 2 := by
  have hθ : 0 < theta p := by unfold theta; linarith
  let D := 2 * C₁ * Cₙ * (4 * C₁) ^ (p - 1)
  have hD : 0 < D := by dsimp [D]; positivity
  let c₀ := D ^ (-(theta p)⁻¹) / 2
  refine ⟨c₀, half_pos (Real.rpow_pos_of_pos hD _), ?_⟩
  intro K hK ℓ hℓ hlen
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hl : ℓ ≤ 2 * c₀ * K ^ (-localExponent p) := by
    have hm := min_le_right (1 : ℝ) (c₀ * K ^ (-localExponent p))
    change ℓ ≤ 2 * min 1 (c₀ * K ^ (-localExponent p)) at hlen
    nlinarith
  have hroot : (2 * c₀) ^ theta p = D⁻¹ := by
    change (2 * (D ^ (-(theta p)⁻¹) / 2)) ^ theta p = _
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_mul hD.le]
    rw [neg_mul, inv_mul_cancel₀ hθ.ne', Real.rpow_neg_one]
  have hpow : (-localExponent p) * theta p = -(p - 1) := by
    unfold localExponent
    field_simp
  calc
    _ ≤ C₁ * Cₙ * (2 * c₀ * K ^ (-localExponent p)) ^ theta p *
        (4 * C₁ * K) ^ (p - 1) := by gcongr
    _ = C₁ * Cₙ * D⁻¹ * (4 * C₁) ^ (p - 1) *
        (K ^ (-(p - 1)) * K ^ (p - 1)) := by
      rw [Real.mul_rpow (by dsimp [c₀]; positivity) (Real.rpow_nonneg hK0.le _),
        ← Real.rpow_mul hK0.le, hpow, hroot,
        Real.mul_rpow (by positivity : 0 ≤ 4 * C₁) hK0.le]
      ring
    _ = 1 / 2 := by
      rw [← Real.rpow_add hK0, neg_add_cancel, Real.rpow_zero, mul_one]
      dsimp [D]
      field_simp

private theorem power_ball_aux {p : ℝ} (hp3 : 3 ≤ p) {A B : ℝ≥0∞}
    (hs : A * (4 * B) ^ (p - 1) ≤ 1 / 2) : A * (2 * B) ^ p ≤ B := by
  have hr : (2 * B) ^ p = (2 * B) ^ (p - 1) * (2 * B) := by
    simpa only [sub_add_cancel, ENNReal.rpow_one] using
      ENNReal.rpow_add_of_nonneg (x := 2 * B) (p - 1) 1 (by linarith) (by norm_num)
  rw [hr, ← mul_assoc]
  calc
    _ ≤ (A * (4 * B) ^ (p - 1)) * (2 * B) := by
      have h24 : (2 : ℝ≥0∞) * B ≤ 4 * B := mul_le_mul' (by norm_num) le_rfl
      exact mul_le_mul' (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow h24
        (by linarith : 0 ≤ p - 1))) le_rfl
    _ ≤ (1 / 2 : ℝ≥0∞) * (2 * B) := by gcongr
    _ = B := by rw [← mul_assoc, one_div, ENNReal.inv_mul_cancel (by norm_num)
      (by norm_num), one_mul]

private theorem local_exists_interval_aux {p L : ℝ} (hp3 : 3 ≤ p) (_hp5 : p ≤ 5)
    (hL : 0 < L) {Λ : Set ℤ} {a b t₀ : ℝ} {ψ : Hsig}
    (ht₀ : t₀ ∈ Set.Icc a b) (_hlen : b - a ≤ 2)
    {C₁ Cₙ K : ℝ} (hC₁ : 0 < C₁) (hK : 0 < K)
    (_hψ : ‖ψ‖ ≤ K)
    (hfree : ∃ w, IsYRep L (Set.Icc a b) (fun t ↦ prop L (t - t₀) ψ) w ∧
      yNorm (Set.Icc a b) (fun t ↦ prop L (t - t₀) ψ) w ≤ ENNReal.ofReal (C₁ * K))
    (hduh : ∀ G : ℝ → Hsig, IntegrableOn G (Set.Icc a b) →
      ∃ w, IsYRep L (Set.Icc a b) (duhamel L t₀ G) w ∧
        yNorm (Set.Icc a b) (duhamel L t₀ G) w ≤
          ENNReal.ofReal C₁ * ∫⁻ s in Set.Icc a b, ‖G s‖ₑ)
    (hF : ∀ u w, IsYRep L (Set.Icc a b) u w →
      IntegrableOn (fun s ↦ nonlinH p L Λ (w s)) (Set.Icc a b) ∧
        ∫⁻ s in Set.Icc a b, ‖nonlinH p L Λ (w s)‖ₑ ≤
          ENNReal.ofReal Cₙ * ENNReal.ofReal ((b - a) ^ theta p) *
            yNorm (Set.Icc a b) u w ^ p)
    (hsub : ∀ u v w z, IsYRep L (Set.Icc a b) u w → IsYRep L (Set.Icc a b) v z →
      ∫⁻ s in Set.Icc a b, ‖nonlinH p L Λ (w s) - nonlinH p L Λ (z s)‖ₑ ≤
        ENNReal.ofReal Cₙ * ENNReal.ofReal ((b - a) ^ theta p) *
          (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1) *
            yNorm (Set.Icc a b) (u - v) (w - z))
    (hsmall : ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ *
      ENNReal.ofReal ((b - a) ^ theta p) * ENNReal.ofReal (4 * C₁ * K) ^ (p - 1) ≤ 1 / 2) :
    ∃ u w, IsStrongSol p L Λ (Set.Icc a b) t₀ ψ u w ∧
      yNorm (Set.Icc a b) u w ≤ ENNReal.ofReal (2 * C₁ * K) := by
  classical
  let I := Set.Icc a b
  let B := ENNReal.ofReal (C₁ * K)
  let R := ENNReal.ofReal (2 * C₁ * K)
  have hR : R = 2 * B := by dsimp [R, B]; rw [mul_assoc, ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hS : ENNReal.ofReal (4 * C₁ * K) = 4 * B := by
    dsimp [B]; rw [mul_assoc, ENNReal.ofReal_mul (by norm_num)]; norm_num
  let A := {q : (ℝ → Hsig) × (ℝ → ℝ →ᵇ ℂ) // IsYRep L I q.1 q.2 ∧ yNorm I q.1 q.2 ≤ R}
  obtain ⟨wf, hfrep, hfb⟩ := hfree
  have hfbR : yNorm I (fun t ↦ prop L (t - t₀) ψ) wf ≤ R := by
    apply hfb.trans
    dsimp [B, R]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  let q₀ : A := ⟨⟨fun t ↦ prop L (t - t₀) ψ, wf⟩, hfrep, hfbR⟩
  have hD (q : A) := hduh (fun s ↦ nonlinH p L Λ (q.1.2 s)) (hF _ _ q.2.1).1
  let Z (q : A) := Classical.choose (hD q)
  have hZ (q : A) := Classical.choose_spec (hD q)
  have hΓrep (q : A) : IsYRep L I
      ((fun t ↦ prop L (t - t₀) ψ) + duhamel L t₀ (fun s ↦ nonlinH p L Λ (q.1.2 s)))
      (wf + Z q) := hfrep.add (hZ q).1
  have hΓball (q : A) : yNorm I
      ((fun t ↦ prop L (t - t₀) ψ) + duhamel L t₀ (fun s ↦ nonlinH p L Λ (q.1.2 s)))
      (wf + Z q) ≤ R := by
    have hn := (hF _ _ q.2.1).2
    have hd := (hZ q).2
    have hp : ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ *
        ENNReal.ofReal ((b - a) ^ theta p) * R ^ p ≤ B := by
      rw [hR]
      apply power_ball_aux hp3
      simpa only [hS] using hsmall
    calc
      _ ≤ yNorm I (fun t ↦ prop L (t - t₀) ψ) wf +
          yNorm I (duhamel L t₀ (fun s ↦ nonlinH p L Λ (q.1.2 s))) (Z q) :=
        yNorm_add_le hfrep (hZ q).1
      _ ≤ B + ENNReal.ofReal C₁ * (ENNReal.ofReal Cₙ *
          ENNReal.ofReal ((b - a) ^ theta p) * R ^ p) := by
        apply add_le_add hfb
        apply hd.trans
        gcongr
        exact hn.trans (by gcongr; exact q.2.2)
      _ ≤ B + B := by rw [← mul_assoc, ← mul_assoc]; exact add_le_add le_rfl hp
      _ = R := by rw [hR, two_mul]
  let Γ (q : A) : A := ⟨⟨(fun t ↦ prop L (t - t₀) ψ) +
    duhamel L t₀ (fun s ↦ nonlinH p L Λ (q.1.2 s)), wf + Z q⟩, hΓrep q, hΓball q⟩
  have hc (q r : A) : yNorm I ((Γ q).1.1 - (Γ r).1.1) ((Γ q).1.2 - (Γ r).1.2) ≤
      (1 / 2 : ℝ≥0∞) * yNorm I (q.1.1 - r.1.1) (q.1.2 - r.1.2) := by
    let F := fun s ↦ nonlinH p L Λ (q.1.2 s)
    let G := fun s ↦ nonlinH p L Λ (r.1.2 s)
    have hFi := (hF _ _ q.2.1).1
    have hGi := (hF _ _ r.2.1).1
    have heq : Set.EqOn (duhamel L t₀ (F - G)) ((Γ q).1.1 - (Γ r).1.1) I := by
      intro t ht
      rw [duhamel_sub L t₀ a b F G hFi hGi ht₀ t ht]
      change _ = (prop L (t - t₀) ψ + duhamel L t₀ F t) -
        (prop L (t - t₀) ψ + duhamel L t₀ G t)
      abel
    have hh := yNorm_le_of_rep_aux hL ((Γ q).2.1.sub (Γ r).2.1) heq
      (hduh (F - G) (hFi.sub hGi))
    have hn := hsub _ _ _ _ q.2.1 r.2.1
    have hs : yNorm I q.1.1 q.1.2 + yNorm I r.1.1 r.1.2 ≤
        ENNReal.ofReal (4 * C₁ * K) := by
      calc
        _ ≤ R + R := add_le_add q.2.2 r.2.2
        _ = _ := by rw [hR, hS, ← two_mul, ← mul_assoc]; norm_num
    calc
      _ ≤ ENNReal.ofReal C₁ * ∫⁻ s in I, ‖(F - G) s‖ₑ := hh
      _ ≤ (ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ *
          ENNReal.ofReal ((b - a) ^ theta p) * ENNReal.ofReal (4 * C₁ * K) ^ (p - 1)) *
            yNorm I (q.1.1 - r.1.1) (q.1.2 - r.1.2) := by
        calc
          _ ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal Cₙ *
              ENNReal.ofReal ((b - a) ^ theta p) *
                (yNorm I q.1.1 q.1.2 + yNorm I r.1.1 r.1.2) ^ (p - 1) *
                  yNorm I (q.1.1 - r.1.1) (q.1.2 - r.1.2)) := by
            gcongr
            exact hn
          _ ≤ _ := by rw [← mul_assoc, ← mul_assoc, ← mul_assoc]; gcongr; linarith
      _ ≤ _ := by gcongr
  obtain ⟨q, hq⟩ := contraction_limit_aux (B := R) ENNReal.ofReal_lt_top A
    (fun q ↦ q.1.1) (fun q ↦ q.1.2) (fun q ↦ q.2.1) (fun q ↦ q.2.2)
    (fun u w hr hb ↦ ⟨⟨⟨u, w⟩, hr, hb⟩, fun _ _ ↦ rfl, rfl⟩) Γ q₀ hc
  refine ⟨q.1.1, q.1.2, ⟨ht₀, ?_, ?_⟩, q.2.2⟩
  · intro c d hcd
    exact q.2.1.mono hcd
  · intro t ht
    exact hq ht

/-- Proposition 5.2 (local existence by Picard iteration), with the consequence of Lemma 5.4
(its local-existence consequence): every `Q`-strong solution from `(t₀, ψ)` on such an
interval has `Y`-norm `≤ CK`. `C, c₀` depend only on `p, L`; `γ = localExponent p`. -/
theorem local_existence (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (Λ : Set ℤ) (K : ℝ), 1 ≤ K → ∀ (t₀ : ℝ) (ψ : Hsig),
      ‖ψ‖ ≤ K → ∀ a b : ℝ, t₀ ∈ Set.Icc a b →
        Set.Icc a b ⊆ Set.Icc (t₀ - localTime c₀ (localExponent p) K)
          (t₀ + localTime c₀ (localExponent p) K) →
        (∃ u w, IsStrongSol p L Λ (Set.Icc a b) t₀ ψ u w) ∧
          ∀ u w, IsStrongSol p L Λ (Set.Icc a b) t₀ ψ u w →
            yNorm (Set.Icc a b) u w ≤ ENNReal.ofReal (C * K) := by
  obtain ⟨Cₚ, hCₚ, hprop⟩ := exists_isYRep_prop L hL
  obtain ⟨Cd, hCd, hduh⟩ := exists_isYRep_duhamel L hL
  obtain ⟨Cf, hCf, hF⟩ := lintegral_nonlinH_le p hp3 hp5
  obtain ⟨Cs, hCs, hsub⟩ := lintegral_nonlinH_sub_le p hp3 hp5
  let C₁ := max Cₚ Cd
  let Cₙ := max Cf Cs
  have hC₁ : 0 < C₁ := hCₚ.trans_le (le_max_left _ _)
  have hCₙ : 0 < Cₙ := hCf.trans_le (le_max_left _ _)
  obtain ⟨c₀, hc₀, hsmall⟩ := local_smallness_aux hp3 hp5 hC₁ hCₙ
  refine ⟨2 * C₁, c₀, by positivity, hc₀, ?_⟩
  intro Λ K hK t₀ ψ hψ a b ht₀ hI
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hlen : b - a ≤ 2 * localTime c₀ (localExponent p) K := by
    have ha := (hI ⟨le_rfl, hab⟩).1
    have hb := (hI ⟨hab, le_rfl⟩).2
    linarith
  have hlen2 : b - a ≤ 2 := by
    have hm := min_le_left (1 : ℝ) (c₀ * K ^ (-localExponent p))
    change min 1 _ ≤ 1 at hm
    change b - a ≤ 2 * min 1 _ at hlen
    linarith
  have hs : ENNReal.ofReal C₁ * ENNReal.ofReal Cₙ *
      ENNReal.ofReal ((b - a) ^ theta p) * ENNReal.ofReal (4 * C₁ * K) ^ (p - 1) ≤
        1 / 2 := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith : 0 ≤ p - 1),
      ← ENNReal.ofReal_mul hC₁.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal (hsmall K hK (b - a) (sub_nonneg.mpr hab) hlen)).trans
      (by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num)
  have hf : ∃ w, IsYRep L (Set.Icc a b) (fun t ↦ prop L (t - t₀) ψ) w ∧
      yNorm (Set.Icc a b) (fun t ↦ prop L (t - t₀) ψ) w ≤ ENNReal.ofReal (C₁ * K) := by
    obtain ⟨w, hw, hb⟩ := hprop a b hab hlen2 t₀ ψ
    refine ⟨w, hw, hb.trans ?_⟩
    rw [← ofReal_norm, ← ENNReal.ofReal_mul hCₚ.le]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul (le_max_left _ _) hψ (norm_nonneg _) hC₁.le
  have hd : ∀ G : ℝ → Hsig, IntegrableOn G (Set.Icc a b) →
      ∃ w, IsYRep L (Set.Icc a b) (duhamel L t₀ G) w ∧
        yNorm (Set.Icc a b) (duhamel L t₀ G) w ≤
          ENNReal.ofReal C₁ * ∫⁻ s in Set.Icc a b, ‖G s‖ₑ := by
    intro G hG
    obtain ⟨w, hw, hb⟩ := hduh a b t₀ ht₀ hlen2 G hG
    refine ⟨w, hw, hb.trans ?_⟩
    gcongr
    exact le_max_right _ _
  have hn (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ) (hw : IsYRep L (Set.Icc a b) u w) :=
    hF L hL a b hab Λ u w hw
  have hsn (u v : ℝ → Hsig) (w z : ℝ → ℝ →ᵇ ℂ)
      (hu : IsYRep L (Set.Icc a b) u w) (hv : IsYRep L (Set.Icc a b) v z) :=
    hsub L hL a b hab Λ u v w z hu hv
  obtain ⟨u, w, hu, hb⟩ := local_exists_interval_aux hp3 hp5 hL ht₀ hlen2 hC₁ hK0 hψ hf hd
    (fun u w hw ↦ ⟨(hn u w hw).1, (hn u w hw).2.trans (by
      gcongr
      exact le_max_left _ _)⟩)
    (fun u v w z hu hv ↦ (hsn u v w z hu hv).trans (by
      gcongr
      exact le_max_right _ _)) hs
  refine ⟨⟨u, w, hu⟩, ?_⟩
  intro v z hv
  have heq := hv.eqOn hp3 hp5 hL Set.ordConnected_Icc hu ht₀
    (hv.apply_initial.trans hu.apply_initial.symm)
  exact yNorm_le_of_rep_aux hL (hv.2.1 a b Set.Subset.rfl) heq.symm
    ⟨w, hu.2.1 a b Set.Subset.rfl, hb⟩

private theorem rep_union_aux {L : ℝ} {J₁ J₂ : Set ℝ} (hJ₁ : J₁.OrdConnected)
    (hJ₂ : J₂.OrdConnected) {t₁ : ℝ} (ht₁ : t₁ ∈ J₁ ∩ J₂)
    {u u₁ u₂ : ℝ → Hsig} {w₁ w₂ : ℝ → ℝ →ᵇ ℂ}
    (h₁ : ∀ a b, Set.Icc a b ⊆ J₁ → IsYRep L (Set.Icc a b) u₁ w₁)
    (h₂ : ∀ a b, Set.Icc a b ⊆ J₂ → IsYRep L (Set.Icc a b) u₂ w₂)
    (he₁ : Set.EqOn u u₁ J₁) (he₂ : Set.EqOn u u₂ J₂) (a b : ℝ)
    (hI : Set.Icc a b ⊆ J₁ ∪ J₂) : ∃ w, IsYRep L (Set.Icc a b) u w := by
  have hr₁ (c d : ℝ) (hcd : Set.Icc c d ⊆ J₁) : IsYRep L (Set.Icc c d) u w₁ :=
    (h₁ c d hcd).congr (fun t ht ↦ (he₁ (hcd ht)).symm)
  have hr₂ (c d : ℝ) (hcd : Set.Icc c d ⊆ J₂) : IsYRep L (Set.Icc c d) u w₂ :=
    (h₂ c d hcd).congr (fun t ht ↦ (he₂ (hcd ht)).symm)
  by_cases hab : a ≤ b
  swap
  · refine ⟨w₁, (hr₁ t₁ t₁ (by
      intro t ht
      have he : t = t₁ := le_antisymm ht.2 ht.1
      simpa only [he] using ht₁.1)).mono ?_⟩
    intro t ht
    exact (hab (ht.1.trans ht.2)).elim
  have ha := hI ⟨le_rfl, hab⟩
  have hb := hI ⟨hab, le_rfl⟩
  have one (hJa : a ∈ J₁) (hJb : b ∈ J₁) : ∃ w, IsYRep L (Set.Icc a b) u w :=
    ⟨w₁, hr₁ a b (hJ₁.out hJa hJb)⟩
  have two (hJa : a ∈ J₂) (hJb : b ∈ J₂) : ∃ w, IsYRep L (Set.Icc a b) u w :=
    ⟨w₂, hr₂ a b (hJ₂.out hJa hJb)⟩
  have cross (hJa : a ∈ J₁) (hJb : b ∈ J₂) :
      ∃ w, IsYRep L (Set.Icc a b) u w := by
    by_cases hta : t₁ ≤ a
    · exact two (hJ₂.out ht₁.2 hJb ⟨hta, hab⟩) hJb
    by_cases hbt : b ≤ t₁
    · exact one hJa (hJ₁.out hJa ht₁.1 ⟨hab, hbt⟩)
    have hat : a ≤ t₁ := le_of_not_ge hta
    have htb : t₁ ≤ b := le_of_not_ge hbt
    obtain ⟨w, hw, _⟩ := (hr₁ a t₁ (hJ₁.out hJa ht₁.1)).union
      (hr₂ t₁ b (hJ₂.out ht₁.2 hJb)) ⟨t₁, ⟨hat, le_rfl⟩, ⟨le_rfl, htb⟩⟩
    rw [Set.Icc_union_Icc_eq_Icc hat htb] at hw
    exact ⟨w, hw⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact one ha hb
  · exact cross ha hb
  · by_cases hta : t₁ ≤ a
    · exact one (hJ₁.out ht₁.1 hb ⟨hta, hab⟩) hb
    by_cases hbt : b ≤ t₁
    · exact two ha (hJ₂.out ha ht₁.2 ⟨hab, hbt⟩)
    have hat : a ≤ t₁ := le_of_not_ge hta
    have htb : t₁ ≤ b := le_of_not_ge hbt
    obtain ⟨w, hw, _⟩ := (hr₂ a t₁ (hJ₂.out ha ht₁.2)).union
      (hr₁ t₁ b (hJ₁.out ht₁.1 hb)) ⟨t₁, ⟨hat, le_rfl⟩, ⟨le_rfl, htb⟩⟩
    rw [Set.Icc_union_Icc_eq_Icc hat htb] at hw
    exact ⟨w, hw⟩
  · exact two ha hb

private theorem strong_congr_path_aux {p L : ℝ} {Λ : Set ℤ} {J : Set ℝ} {t₀ : ℝ}
    {ψ : Hsig} {u v : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (h : IsStrongSol p L Λ J t₀ ψ u w) (heq : Set.EqOn u v J) :
    IsStrongSol p L Λ J t₀ ψ v w := by
  refine ⟨h.1, fun a b hab ↦ (h.2.1 a b hab).congr (heq.mono hab), ?_⟩
  intro t ht
  rw [← heq ht]
  exact h.2.2 t ht

/-- Strong solutions agreeing at one overlap time glue with one global representative. -/
theorem IsStrongSol.glue {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L) {Λ : Set ℤ}
    {J₁ J₂ : Set ℝ} (hJ₁ : J₁.OrdConnected) (hJ₂ : J₂.OrdConnected) {t₀ t₂ t₁ : ℝ}
    {ψ ψ₂ : Hsig} {u₁ u₂ : ℝ → Hsig} {w₁ w₂ : ℝ → ℝ →ᵇ ℂ}
    (h₁ : IsStrongSol p L Λ J₁ t₀ ψ u₁ w₁) (h₂ : IsStrongSol p L Λ J₂ t₂ ψ₂ u₂ w₂)
    (ht₁ : t₁ ∈ J₁ ∩ J₂) (heq : u₂ t₁ = u₁ t₁) :
    Set.EqOn u₁ u₂ (J₁ ∩ J₂) ∧
      ∃ u w, IsStrongSol p L Λ (J₁ ∪ J₂) t₀ ψ u w ∧ Set.EqOn u u₁ J₁ ∧ Set.EqOn u u₂ J₂ := by
  classical
  have hi₁ := h₁.recenter hp3 hp5 hL hJ₁ (hJ₁.inter hJ₂) Set.inter_subset_left ht₁
  have hi₂ := h₂.recenter hp3 hp5 hL hJ₂ (hJ₁.inter hJ₂) Set.inter_subset_right ht₁
  have hi := hi₁.eqOn hp3 hp5 hL (hJ₁.inter hJ₂) hi₂ ht₁ heq.symm
  refine ⟨hi, ?_⟩
  let u : ℝ → Hsig := fun t ↦ if t ∈ J₁ then u₁ t else u₂ t
  have he₁ : Set.EqOn u u₁ J₁ := fun t ht ↦ ite_eq_left ht
  have he₂ : Set.EqOn u u₂ J₂ := by
    intro t ht
    dsimp only [u]
    split_ifs with ht'
    · exact hi ⟨ht', ht⟩
    · rfl
  have hJU : (J₁ ∪ J₂).OrdConnected := by
    apply Set.ordConnected_of_uIcc_subset_left (x := t₁)
    intro t ht
    rcases ht with ht | ht
    · exact (hJ₁.uIcc_subset ht₁.1 ht).trans Set.subset_union_left
    · exact (hJ₂.uIcc_subset ht₁.2 ht).trans Set.subset_union_right
  obtain ⟨w, hw⟩ := exists_isYRep_of_forall_Icc hL (J₁ ∪ J₂) hJU u
    (rep_union_aux hJ₁ hJ₂ ht₁ h₁.2.1 h₂.2.1 he₁ he₂)
  have hs₁ := (strong_congr_path_aux h₁ he₁.symm).congr_rep hJ₁
    (fun a b hab ↦ hw a b (hab.trans Set.subset_union_left))
  have hs₂ := (strong_congr_path_aux h₂ he₂.symm).congr_rep hJ₂
    (fun a b hab ↦ hw a b (hab.trans Set.subset_union_right))
  have hs₂' := hs₂.recenter hp3 hp5 hL hJ₂ hJ₂ Set.Subset.rfl ht₁.2
  let G := fun r ↦ nonlinH p L Λ (w r)
  have hInt (s t : ℝ) (hs : s ∈ J₁ ∪ J₂) (ht : t ∈ J₁ ∪ J₂) :
      IntervalIntegrable G volume s t := by
    obtain ⟨C, _, hb⟩ := lintegral_nonlinH_le p hp3 hp5
    have hr := hw (min s t) (max s t) (hJU.uIcc_subset hs ht)
    exact (hb L hL _ _ (min_le_max) Λ u w hr).1.intervalIntegrable
  refine ⟨u, w, ⟨Set.mem_union_left _ h₁.1, hw, ?_⟩, he₁, he₂⟩
  intro t ht
  rcases ht with ht | ht
  · exact hs₁.2.2 t ht
  · have hd := duhamel_recenter_aux L t₀ t₁ t G
      (hInt t₀ t₁ (Set.mem_union_left _ h₁.1) (Set.mem_union_left _ ht₁.1))
      (hInt t₁ t (Set.mem_union_right _ ht₁.2) (Set.mem_union_right _ ht))
    have he := hs₁.2.2 t₁ ht₁.1
    have ht' := hs₂'.2.2 t ht
    change u t = prop L (t - t₁) (u t₁) + duhamel L t₁ G t at ht'
    change u t₁ = prop L (t₁ - t₀) ψ + duhamel L t₀ G t₁ at he
    change u t = prop L (t - t₀) ψ + duhamel L t₀ G t
    rw [ht', he, map_add, ← ContinuousLinearMap.comp_apply, ← prop_add,
      show t - t₁ + (t₁ - t₀) = t - t₀ by ring, hd]
    abel

private theorem complex_primitive_ac_aux {a b c : ℝ} {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume a b) (hc : c ∈ Set.uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ r in c..x, g r) a b := by
  have hrI : IntervalIntegrable (fun x ↦ (g x).re) volume a b :=
    ⟨Complex.reCLM.integrable_comp hg.1, Complex.reCLM.integrable_comp hg.2⟩
  have hr := hrI.absolutelyContinuousOnInterval_intervalIntegral hc
  have hiI : IntervalIntegrable (fun x ↦ (g x).im) volume a b :=
    ⟨Complex.imCLM.integrable_comp hg.1, Complex.imCLM.integrable_comp hg.2⟩
  have hi := hiI.absolutelyContinuousOnInterval_intervalIntegral hc
  have hr' := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hr
  have hi' := Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval hi
  have hh := hr'.add (hi'.const_smul Complex.I)
  apply hh.congr
  intro x hx
  have hxg : IntervalIntegrable g volume c x := hg.mono_set (Set.uIcc_subset_uIcc hc hx)
  change ((∫ v in c..x, (g v).re : ℝ) : ℂ) +
    Complex.I * ((∫ v in c..x, (g v).im : ℝ) : ℂ) = _
  have hre := intervalIntegral.intervalIntegral_re hxg
  have him := intervalIntegral.intervalIntegral_im hxg
  change (∫ v in c..x, (g v).re) = (∫ v in c..x, g v).re at hre
  change (∫ v in c..x, (g v).im) = (∫ v in c..x, g v).im at him
  rw [hre, him]
  rw [mul_comm Complex.I, Complex.re_add_im]

private theorem complex_ac_integral_aux {a b : ℝ} {f g : ℝ → ℂ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : IntervalIntegrable g volume a b)
    (hd : ∀ᵐ x, x ∈ Set.uIcc a b → HasDerivAt f (g x) x) :
    f b - f a = ∫ r in a..b, g r := by
  have hp := complex_primitive_ac_aux hg Set.left_mem_uIcc
  have hz : ∀ᵐ x, x ∈ Set.uIcc a b →
      HasDerivAt (fun x ↦ f x - ∫ r in a..x, g r) 0 x := by
    filter_upwards [hd, hg.ae_hasDerivAt_integral] with x hdx hpx hx
    convert (hdx hx).sub (hpx hx a Set.left_mem_uIcc) using 1
    exact (sub_self _).symm
  obtain ⟨C, hC⟩ := (hf.sub hp).const_of_ae_hasDerivAt_zero hz
  have ha := hC a Set.left_mem_uIcc
  have hb := hC b Set.right_mem_uIcc
  simp only [Pi.sub_apply, intervalIntegral.integral_same, sub_zero] at ha
  change f b - (∫ r in a..b, g r) = C at hb
  linear_combination hb - ha

private theorem scalar_variation_aux (c : ℂ) (s t : ℝ) (f g : ℝ → ℂ)
    (hg : IntervalIntegrable g volume s t)
    (hform : ∀ r ∈ Set.uIcc s t, f r = Complex.exp (c * (r : ℂ)) *
      (Complex.exp (-c * (s : ℂ)) * f s - Complex.I *
        ∫ q in s..r, Complex.exp (-c * (q : ℂ)) * g q)) :
    f t - f s = ∫ r in s..t, (c * f r - Complex.I * g r) := by
  let H := fun r : ℝ ↦ Complex.exp (-c * (r : ℂ)) * g r
  let q := fun r : ℝ ↦ Complex.exp (c * (r : ℂ)) *
    (Complex.exp (-c * (s : ℂ)) * f s - Complex.I * ∫ v in s..r, H v)
  have hHi : IntervalIntegrable H volume s t := hg.continuousOn_mul (by fun_prop)
  have hEa : AbsolutelyContinuousOnInterval (fun r : ℝ ↦ Complex.exp (c * (r : ℂ))) s t :=
    ((Complex.contDiff_exp.comp ((contDiff_const).mul
      Complex.ofRealCLM.contDiff))).contDiffOn.absolutelyContinuousOnInterval
  have hconst : AbsolutelyContinuousOnInterval
      (fun _ : ℝ ↦ Complex.exp (-c * (s : ℂ)) * f s) s t :=
    contDiff_const.contDiffOn.absolutelyContinuousOnInterval
  have hqa : AbsolutelyContinuousOnInterval q s t :=
    hEa.smul (hconst.sub ((complex_primitive_ac_aux hHi Set.left_mem_uIcc).const_smul Complex.I))
  have hqi : IntervalIntegrable (fun r ↦ c * q r - Complex.I * g r) volume s t :=
    (hqa.continuousOn.intervalIntegrable.const_mul c).sub (hg.const_mul Complex.I)
  have hqd : ∀ᵐ r, r ∈ Set.uIcc s t → HasDerivAt q (c * q r - Complex.I * g r) r := by
    filter_upwards [hHi.ae_hasDerivAt_integral] with r hr hri
    have he := (Complex.hasDerivAt_exp (c * (r : ℂ))).comp r
      (((hasDerivAt_id r).ofReal_comp).const_mul c)
    have hp := hr hri s Set.left_mem_uIcc
    have hd := he.mul ((hasDerivAt_const r (Complex.exp (-c * (s : ℂ)) * f s)).sub
      (hp.const_mul Complex.I))
    have hex : Complex.exp (c * (r : ℂ)) * Complex.exp (-c * (r : ℂ)) = 1 := by
      rw [← Complex.exp_add, show c * (r : ℂ) + -c * (r : ℂ) = 0 by ring, Complex.exp_zero]
    have hv : Complex.exp (c * (r : ℂ)) * c *
        (Complex.exp (-c * (s : ℂ)) * f s - Complex.I * ∫ v in s..r, H v) +
          Complex.exp (c * (r : ℂ)) * (0 - Complex.I * H r) =
        c * q r - Complex.I * g r := by
      dsimp [q, H]
      linear_combination -Complex.I * g r * hex
    convert hd using 1
    · funext x
      rfl
    · simpa only [Complex.ofReal_one, mul_one, Pi.sub_apply, Function.comp_apply,
        id_eq] using hv.symm
  have hh := complex_ac_integral_aux hqa hqi hqd
  have he (r : ℝ) (hr : r ∈ Set.uIcc s t) : f r = q r := hform r hr
  rw [he t Set.right_mem_uIcc, he s Set.left_mem_uIcc, hh]
  apply intervalIntegral.integral_congr
  intro r hr
  change c * q r - Complex.I * g r = c * f r - Complex.I * g r
  rw [he r hr]

private noncomputable def hcoeffCLM_aux (L : ℝ) (k : ℤ) : Hsig →L[ℂ] ℂ :=
  ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) • lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k

private theorem continuousOn_of_compacts_aux {J : Set ℝ} (hJ : J.OrdConnected)
    (u : ℝ → Hsig) (hu : ∀ a b, Set.Icc a b ⊆ J → ContinuousOn u (Set.Icc a b)) :
    ContinuousOn u J := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply continuous_iff_seqContinuous.mpr
  intro f x hf
  have hf' : Tendsto (fun n ↦ (f n : ℝ)) atTop (𝓝 (x : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp hf
  let S := Set.insert (x : ℝ) (Set.range fun n ↦ (f n : ℝ))
  have hS : IsCompact S := hf'.isCompact_insert_range
  have hne : S.Nonempty := ⟨x, Set.mem_insert _ _⟩
  have hSJ : S ⊆ J := by
    rintro t (rfl | ⟨n, rfl⟩)
    · exact x.property
    · exact (f n).property
  obtain ⟨a, ha⟩ := hS.exists_isLeast hne
  obtain ⟨b, hb⟩ := hS.exists_isGreatest hne
  have hI := hu a b (hJ.out (hSJ ha.1) (hSJ hb.1))
  apply (hI x ⟨ha.2 (Set.mem_insert _ _), hb.2 (Set.mem_insert _ _)⟩).tendsto.comp
  exact tendsto_nhdsWithin_iff.mpr ⟨hf', Filter.Eventually.of_forall fun n ↦
    ⟨ha.2 (Set.mem_insert_of_mem _ ⟨n, rfl⟩), hb.2 (Set.mem_insert_of_mem _ ⟨n, rfl⟩)⟩⟩

/-- Fourier coefficients of a strong solution satisfy the integrated scalar equation. -/
theorem IsStrongSol.coeff_eq {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L) {Λ : Set ℤ}
    {J : Set ℝ} (hJ : J.OrdConnected) {t₀ : ℝ} {ψ : Hsig} {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (h : IsStrongSol p L Λ J t₀ ψ u w) (k : ℤ) :
    ContinuousOn (fun t ↦ hcoeff L (u t) k) J ∧
      (∀ r, ‖Λ.indicator (fun j ↦ coeff L j fun x ↦ nlsNonlin p (w r x)) k‖ₑ ≤
        supNorm (w r) ^ (p - 1) * l2Norm L (w r)) ∧
      (∀ a b, Set.Icc a b ⊆ J →
        IntegrableOn (fun r ↦ Λ.indicator (fun j ↦ coeff L j fun x ↦ nlsNonlin p (w r x)) k)
          (Set.Icc a b)) ∧
      ∀ s ∈ J, ∀ t ∈ J, hcoeff L (u t) k - hcoeff L (u s) k =
        ∫ r in s..t, (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ) * hcoeff L (u r) k) -
          Complex.I * Λ.indicator (fun j ↦ coeff L j fun x ↦ nlsNonlin p (w r x)) k) := by
  classical
  let H := hcoeffCLM_aux L k
  let G := fun r ↦ nonlinH p L Λ (w r)
  let g := fun r ↦ Λ.indicator (fun j ↦ coeff L j fun x ↦ nlsNonlin p (w r x)) k
  have hH (f : Hsig) : H f = hcoeff L f k := rfl
  have hu := continuousOn_of_compacts_aux hJ u (fun a b hab ↦ (h.2.1 a b hab).1)
  refine ⟨H.continuous.comp_continuousOn hu, ?_, ?_, ?_⟩
  · intro r
    obtain ⟨C, _, hC⟩ := sobolevNorm_nlsNonlin_le p hp3
    have hf := (continuous_nlsNonlin p (by linarith)).comp (w r).continuous
    have hb := (enorm_coeff_le_l2Norm L hL _ hf k).trans
      (hC L hL (w r) (w r).continuous ((h.2.1 t₀ t₀ (by
        intro t ht
        have he : t = t₀ := le_antisymm ht.2 ht.1
        simpa only [he] using h.1)).2.1 r)).1
    by_cases hk : k ∈ Λ
    · rw [Set.indicator_of_mem hk]
      exact hb
    · rw [Set.indicator_of_notMem hk, enorm_zero]
      exact zero_le
  · intro a b hab
    obtain ⟨C, _, hC⟩ := lintegral_nonlinH_le p hp3 hp5
    by_cases hle : a ≤ b
    · have hr := h.2.1 a b hab
      have hGi := (hC L hL a b hle Λ u w hr).1
      have hge := (hr.aestronglyMeasurable_nonlinH hp3 hL Λ).2
      exact (H.integrable_comp hGi).congr (hge.mono fun r hr ↦ hr k)
    · rw [Set.Icc_eq_empty_of_lt (lt_of_not_ge hle)]
      exact integrableOn_empty
  · intro s hs t ht
    let c : ℂ := -(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ))
    have hI : Set.Icc (min s t) (max s t) ⊆ J := hJ.uIcc_subset hs ht
    have hr := h.2.1 (min s t) (max s t) hI
    have hGi := strong_nonlin_interval hp3 hp5 hL h s t hI
    have hge := (ae_restrict_iff' measurableSet_Icc).mp
      ((hr.aestronglyMeasurable_nonlinH hp3 hL Λ).2.mono fun r hr ↦ hr k)
    have hgc : IntervalIntegrable g volume s t :=
      (show IntervalIntegrable (fun r ↦ H (G r)) volume s t from
        ⟨H.integrable_comp hGi.1, H.integrable_comp hGi.2⟩).congr_ae (by
          apply (ae_restrict_iff' measurableSet_uIoc).mpr
          filter_upwards [hge] with r hr hri
          exact hr (Set.uIoc_subset_uIcc hri))
    have hex (a b : ℝ) : Complex.exp
        (((-(a * ((k : ℝ) / L) ^ 2) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (c * (b : ℂ)) * Complex.exp (-c * ((b - a : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp [c]
      push_cast
      ring
    have hrec := h.recenter hp3 hp5 hL hJ Set.ordConnected_Icc hI Set.left_mem_uIcc
    have hform (r : ℝ) (hri : r ∈ Set.uIcc s t) : hcoeff L (u r) k =
        Complex.exp (c * (r : ℂ)) * (Complex.exp (-c * (s : ℂ)) * hcoeff L (u s) k -
          Complex.I * ∫ q in s..r, Complex.exp (-c * (q : ℂ)) * g q) := by
      have hGr := hGi.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hri)
      have hpr := intervalIntegrable_prop_aux L (fun q ↦ r - q) (by fun_prop) G s r hGr
      have hh := congrArg H (hrec.2.2 r hri)
      rw [map_add, duhamel, map_neg, map_smul, ← H.intervalIntegral_comp_comm hpr] at hh
      have hi : (∫ q in s..r, H (prop L (r - q) (G q))) =
          Complex.exp (c * (r : ℂ)) * ∫ q in s..r, Complex.exp (-c * (q : ℂ)) * g q := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr_ae
        filter_upwards [hge] with q hq hqi
        rw [hH, hcoeff_prop, hex (r - q) r,
          show r - (r - q) = q by ring, hq ((Set.uIcc_subset_uIcc Set.left_mem_uIcc hri)
            (Set.uIoc_subset_uIcc hqi))]
        ring
      rw [hi, hH, hH, hcoeff_prop, hex (r - s) r,
        show r - (r - s) = s by ring] at hh
      change hcoeff L (u r) k = _ at hh
      rw [hh]
      ring
    have hv := scalar_variation_aux c s t (fun r ↦ hcoeff L (u r) k) g hgc hform
    simpa only [c, g, neg_mul] using hv

end InfiniteVolume.Periodic

end
