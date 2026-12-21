module

public import InfiniteVolume.Periodic.Sobolev
public import InfiniteVolume.Periodic.SpaceY
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import InfiniteVolume.Periodic.Strichartz
import InfiniteVolume.Measure.MinkowskiIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Free evolution and the Duhamel operator in `Y`

Free evolution and Duhamel estimates from the finite-mode Strichartz bound and integral
Minkowski inequality. Dyadic projections, dominated convergence, and completeness extend
the estimates to general data and integrable inputs.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- The Duhamel operator `𝒟_{t₀}G(t) = -i ∫_{t₀}^t S(t-s) G(s) ds` (Lemma 3.6). -/
noncomputable def duhamel (L t₀ : ℝ) (G : ℝ → Hsig) (t : ℝ) : Hsig :=
  -(Complex.I • ∫ s in t₀..t, prop L (t - s) (G s))

end InfiniteVolume.Periodic

end

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace InfiniteVolume.Periodic

private theorem continuous_prop_joint (L : ℝ) :
    Continuous (fun z : ℝ × Hsig ↦ prop L z.1 z.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro t
    apply Isometry.lipschitzWith
    apply Isometry.of_dist_eq
    intro f g
    rw [dist_eq_norm, ← map_sub, norm_prop, dist_eq_norm]
  · exact continuous_prop_apply L

private theorem integrable_prop_apply (L : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (G : ℝ → Hsig) (a b : ℝ) (hG : IntegrableOn G (Set.Icc a b)) :
    IntegrableOn (fun s ↦ prop L (f s) (G s)) (Set.Icc a b) := by
  have hm : AEStronglyMeasurable (fun s ↦ prop L (f s) (G s))
      (volume.restrict (Set.Icc a b)) :=
    (continuous_prop_joint L).comp_aestronglyMeasurable (f := fun s ↦ (f s, G s))
      (hf.aestronglyMeasurable.prodMk hG.aestronglyMeasurable)
  exact hG.norm.mono' hm (Eventually.of_forall fun s ↦ (norm_prop L (f s) (G s)).le)

private theorem interval_integrable_of_mem {a b s t : ℝ} (G : ℝ → Hsig)
    (hG : IntegrableOn G (Set.Icc a b)) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    IntervalIntegrable G volume s t := by
  apply IntegrableOn.intervalIntegrable
  apply hG.mono_set
  exact Set.uIcc_subset_Icc hs ht

private theorem duhamel_factor (L t₀ a b : ℝ) (G : ℝ → Hsig)
    (hG : IntegrableOn G (Set.Icc a b)) (ht₀ : t₀ ∈ Set.Icc a b) (t : ℝ)
    (ht : t ∈ Set.Icc a b) :
    duhamel L t₀ G t = -(Complex.I • prop L t (∫ s in t₀..t, prop L (-s) (G s))) := by
  unfold duhamel
  congr 2
  have hi := interval_integrable_of_mem _
    (integrable_prop_apply L (fun s ↦ -s) continuous_neg G a b hG) ht₀ ht
  rw [← (prop L t).intervalIntegral_comp_comm hi]
  apply intervalIntegral.integral_congr
  intro s _
  change prop L (t - s) (G s) = prop L t (prop L (-s) (G s))
  rw [show t - s = t + (-s) by ring, prop_add, ContinuousLinearMap.comp_apply]

private theorem enorm_interval_integral_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (f : ℝ → E) (a b s t : ℝ)
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    ‖∫ x in s..t, f x‖ₑ ≤ ∫⁻ x in Set.Icc a b, ‖f x‖ₑ := by
  by_cases hst : s ≤ t
  · rw [intervalIntegral.integral_of_le hst]
    apply (enorm_integral_le_lintegral_enorm _).trans
    exact lintegral_mono' (Measure.restrict_mono_set volume
      (show Set.Ioc s t ⊆ Set.Icc a b from
        fun x hx ↦ ⟨hs.1.trans hx.1.le, hx.2.trans ht.2⟩)) le_rfl
  · rw [intervalIntegral.integral_symm, enorm_neg,
      intervalIntegral.integral_of_le (le_of_not_ge hst)]
    apply (enorm_integral_le_lintegral_enorm _).trans
    exact lintegral_mono' (Measure.restrict_mono_set volume
      (show Set.Ioc t s ⊆ Set.Icc a b from
        fun x hx ↦ ⟨ht.1.trans hx.1.le, hx.2.trans hs.2⟩)) le_rfl

/-- The Duhamel path is continuous in `H^σ`, with its `L¹` bound. -/
theorem continuousOn_duhamel (L t₀ a b : ℝ) (G : ℝ → Hsig)
    (hG : IntegrableOn G (Set.Icc a b)) (ht₀ : t₀ ∈ Set.Icc a b) :
    ContinuousOn (duhamel L t₀ G) (Set.Icc a b) ∧
      ∀ t ∈ Set.Icc a b, ‖duhamel L t₀ G t‖ₑ ≤ ∫⁻ s in Set.Icc a b, ‖G s‖ₑ := by
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hi := integrable_prop_apply L (fun s ↦ -s) continuous_neg G a b hG
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    ((Set.uIcc_of_le hab).symm ▸ hi).intervalIntegrable
    (show t₀ ∈ Set.uIcc a b by rwa [Set.uIcc_of_le hab])
  rw [Set.uIcc_of_le hab] at hprim
  constructor
  · have hc := ((continuous_prop_joint L).comp_continuousOn
      (continuousOn_id.prodMk hprim)).const_smul Complex.I |>.neg
    apply hc.congr
    exact fun t ht ↦ duhamel_factor L t₀ a b G hG ht₀ t ht
  · intro t ht
    unfold duhamel
    rw [← ofReal_norm, norm_neg, norm_smul, Complex.norm_I, one_mul, ofReal_norm]
    have hh := enorm_interval_integral_le (fun s ↦ prop L (t - s) (G s)) a b t₀ t ht₀ ht
    simpa only [← ofReal_norm, norm_prop] using hh

/-- Linearity of Duhamel on integrable inputs, in subtraction form. -/
theorem duhamel_sub (L t₀ a b : ℝ) (G G' : ℝ → Hsig)
    (hG : IntegrableOn G (Set.Icc a b)) (hG' : IntegrableOn G' (Set.Icc a b))
    (ht₀ : t₀ ∈ Set.Icc a b) :
    ∀ t ∈ Set.Icc a b, duhamel L t₀ (G - G') t = duhamel L t₀ G t - duhamel L t₀ G' t := by
  intro t ht
  have hi := interval_integrable_of_mem _
    (integrable_prop_apply L (fun s ↦ t - s) (by fun_prop) G a b hG) ht₀ ht
  have hi' := interval_integrable_of_mem _
    (integrable_prop_apply L (fun s ↦ t - s) (by fun_prop) G' a b hG') ht₀ ht
  unfold duhamel
  simp only [Pi.sub_apply, map_sub]
  rw [intervalIntegral.integral_sub hi hi', smul_sub, neg_sub_neg]
  abel

private theorem weighted_hcoeff_sq (L : ℝ) (f : Hsig) (k : ℤ) :
    jp ((k : ℝ) / L) ^ (2 * sigma) * ‖hcoeff L f k‖ ^ 2 = ‖f k‖ ^ 2 := by
  have hj : 0 < jp ((k : ℝ) / L) := by unfold jp; positivity
  rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.rpow_pos_of_pos hj _), mul_pow]
  rw [← Real.rpow_mul_natCast hj.le, ← mul_assoc, ← Real.rpow_add hj]
  rw [show 2 * sigma + -sigma * (2 : ℕ) = 0 by push_cast; ring, Real.rpow_zero, one_mul]

private theorem finite_energy_le (L : ℝ) (S : Finset ℤ) (f : Hsig) :
    (∑ k ∈ S, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖hcoeff L f k‖ₑ ^ 2) ≤
      ‖f‖ₑ ^ 2 := by
  have hr : (∑ k ∈ S, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖hcoeff L f k‖ ^ 2) ≤ ‖f‖ ^ 2 := by
    simp_rw [weighted_hcoeff_sq]
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.sum_rpow_le_norm_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f S
  have hj (k : ℤ) : 0 ≤ jp ((k : ℝ) / L) ^ (2 * sigma) :=
    Real.rpow_nonneg (by unfold jp; positivity) _
  have he (k : ℤ) : ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) *
      ‖hcoeff L f k‖ₑ ^ 2 =
      ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma) * ‖hcoeff L f k‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (hj k), ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  simp_rw [he]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ mul_nonneg (hj k) (sq_nonneg _)),
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _) 2]
  exact ENNReal.ofReal_le_ofReal hr

private theorem eighth_root_bound (C B X : ℝ≥0∞) (h : X ≤ C * B ^ 8) :
    X ^ (1 / 8 : ℝ) ≤ C ^ (1 / 8 : ℝ) * B := by
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 8)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at hh
  norm_num only [Nat.cast_ofNat, mul_one_div_cancel (by norm_num : (8 : ℝ) ≠ 0),
    ENNReal.rpow_one] at hh
  exact hh

private theorem free_finite_bound (L : ℝ) (hL : 0 < L) (C : ℝ) (hC : 0 < C)
    (hstr : ∀ a b : ℝ, a ≤ b → b - a ≤ 2 → ∀ (S : Finset ℤ) (c : ℤ → ℂ),
      ∫⁻ t in Set.Icc a b, ‖freeSynth L S c t‖ₑ ^ 8 ≤ ENNReal.ofReal C *
        (∑ k ∈ S, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖c k‖ₑ ^ 2) ^ 4)
    (a b t₀ : ℝ) (hab : a ≤ b) (hba : b - a ≤ 2) (S : Finset ℤ) (f : Hsig)
    (hf : ∀ k ∉ S, hcoeff L f k = 0) :
    let u := fun t ↦ prop L (t - t₀) f
    let w := fun t ↦ synthB L S (hcoeff L (u t))
    IsYRep L (Set.Icc a b) u w ∧
      yNorm (Set.Icc a b) u w ≤ ENNReal.ofReal (1 + C ^ (1 / 8 : ℝ)) * ‖f‖ₑ := by
  dsimp only
  have hrep := isYRep_finiteModes L hL a b S (fun t ↦ prop L (t - t₀) f)
    (((continuous_prop_apply L f).comp (by fun_prop)).continuousOn) (fun t _ k hk ↦ by
      rw [hcoeff_prop, hf k hk, mul_zero])
  refine ⟨hrep, ?_⟩
  have heq (t : ℝ) : synthB L S (hcoeff L (prop L (t - t₀) f)) =
      freeSynth L S (hcoeff L (prop L (-t₀) f)) t := by
    unfold freeSynth
    congr 1
    funext k
    rw [show t - t₀ = t + (-t₀) by ring, prop_add, ContinuousLinearMap.comp_apply, hcoeff_prop]
  have h₈ : ∫⁻ t in Set.Icc a b, ‖synthB L S (hcoeff L (prop L (t - t₀) f))‖ₑ ^ 8 ≤
      ENNReal.ofReal C * ‖f‖ₑ ^ 8 := by
    simp_rw [heq]
    have hh := (hstr a b hab hba S (hcoeff L (prop L (-t₀) f))).trans
      (show ENNReal.ofReal C * _ ≤ ENNReal.ofReal C * (‖prop L (-t₀) f‖ₑ ^ 2) ^ 4 by
        gcongr
        exact finite_energy_le L S (prop L (-t₀) f))
    simpa only [← pow_mul, ← ofReal_norm, norm_prop] using hh
  have hlp : eLpNorm (fun t ↦ synthB L S (hcoeff L (prop L (t - t₀) f))) 8
      (volume.restrict (Set.Icc a b)) ≤ ENNReal.ofReal (C ^ (1 / 8 : ℝ)) * ‖f‖ₑ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hrep.2.2.1]
    norm_num only [ENNReal.toReal_ofNat]
    have he : (∫⁻ t in Set.Icc a b, ‖synthB L S (hcoeff L (prop L (t - t₀) f))‖ₑ ^ (8 : ℝ)) =
        ∫⁻ t in Set.Icc a b, ‖synthB L S (hcoeff L (prop L (t - t₀) f))‖ₑ ^ (8 : ℕ) := by
      exact lintegral_congr fun t ↦ ENNReal.rpow_natCast _ 8
    rw [he]
    simpa only [← ENNReal.ofReal_rpow_of_pos hC] using eighth_root_bound _ _ _ h₈
  have hs : (⨆ t ∈ Set.Icc a b, ‖prop L (t - t₀) f‖ₑ) ≤ ‖f‖ₑ := by
    apply iSup_le
    intro t
    apply iSup_le
    intro _
    simp only [← ofReal_norm, norm_prop, le_refl]
  apply (add_le_add hs hlp).trans_eq
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

private theorem yNorm_triangle_sub (I : Set ℝ) (u v : ℝ → Hsig)
    (w z : ℝ → ℝ →ᵇ ℂ) :
    yNorm I v z ≤ yNorm I u w + yNorm I (u - v) (w - z) := by
  have hs : (⨆ t ∈ I, ‖v t‖ₑ) ≤ (⨆ t ∈ I, ‖u t‖ₑ) + ⨆ t ∈ I, ‖(u - v) t‖ₑ := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    have hh : ‖v t‖ₑ ≤ ‖u t‖ₑ + ‖u t - v t‖ₑ := by
      have he : u t - (u t - v t) = v t := sub_sub_cancel _ _
      calc
        _ = ‖u t - (u t - v t)‖ₑ := by rw [he]
        _ ≤ _ := enorm_sub_le
    exact hh.trans (add_le_add (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
      (le_iSup_of_le t (le_iSup_of_le ht le_rfl)))
  have hlp : eLpNorm z 8 (volume.restrict I) ≤
      eLpNorm w 8 (volume.restrict I) + eLpNorm (w - z) 8 (volume.restrict I) := by
    calc
      _ = eLpNorm (w - (w - z)) 8 (volume.restrict I) := by rw [sub_sub_cancel]
      _ ≤ _ := eLpNorm_sub_le (by norm_num)
  exact (add_le_add hs hlp).trans_eq (by unfold yNorm; ac_rfl)

private theorem yNorm_congr_rep {I : Set ℝ} (u : ℝ → Hsig) {w z : ℝ → ℝ →ᵇ ℂ}
    (h : w =ᵐ[volume.restrict I] z) : yNorm I u w = yNorm I u z := by
  unfold yNorm
  rw [eLpNorm_congr_ae h]

private theorem y_cauchy_of_bound {E : Type*} [PseudoEMetricSpace E]
    (X : ℕ → E) (hX : CauchySeq X) (a b K : ℝ)
    (u : ℕ → ℝ → Hsig) (w : ℕ → ℝ → ℝ →ᵇ ℂ)
    (hbound : ∀ m n, yNorm (Set.Icc a b) (u m - u n) (w m - w n) ≤
      ENNReal.ofReal K * edist (X m) (X n)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℕ, ∀ m n, M ≤ m → M ≤ n →
      yNorm (Set.Icc a b) (u m - u n) (w m - w n) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_nnreal_pos_mul_lt
    (ENNReal.ofReal_ne_top (r := K)) hε.ne'
  obtain ⟨M, hM⟩ := EMetric.cauchySeq_iff.mp hX (δ : ℝ≥0∞) (by exact_mod_cast hδ)
  refine ⟨M, fun m n hm hn ↦ (hbound m n).trans_lt ?_⟩
  apply lt_of_le_of_lt _ hδε
  rw [mul_comm]
  gcongr
  exact (hM m hm n hn).le

private theorem exists_rep_of_approx {L a b : ℝ}
    (u : ℕ → ℝ → Hsig) (w : ℕ → ℝ → ℝ →ᵇ ℂ)
    (hrep : ∀ m, IsYRep L (Set.Icc a b) (u m) (w m))
    (hcauchy : ∀ ε : ℝ≥0∞, 0 < ε → ∃ M : ℕ, ∀ m n, M ≤ m → M ≤ n →
      yNorm (Set.Icc a b) (u m - u n) (w m - w n) < ε)
    (v : ℝ → Hsig)
    (hv : ∀ t ∈ Set.Icc a b, Tendsto (fun m ↦ u m t) atTop (𝓝 (v t)))
    (B : ℝ≥0∞) (hbound : ∀ m, yNorm (Set.Icc a b) (u m) (w m) ≤ B) :
    ∃ z, IsYRep L (Set.Icc a b) v z ∧ yNorm (Set.Icc a b) v z ≤ B := by
  obtain ⟨u', w', hrep', hlim⟩ := exists_isYRep_limit u w hrep hcauchy
  have heq : Set.EqOn u' v (Set.Icc a b) := by
    intro t ht
    have he : Tendsto (fun m ↦ ‖u m t - u' t‖ₑ) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
        (fun m ↦ zero_le)
      intro m
      apply le_add_right
      exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)
    have hc : Tendsto (fun m ↦ u m t) atTop (𝓝 (u' t)) :=
      tendsto_iff_edist_tendsto_0.mpr (by simpa only [edist_eq_enorm_sub] using he)
    exact tendsto_nhds_unique hc (hv t ht)
  refine ⟨w', hrep'.congr heq, ?_⟩
  rw [← yNorm_congr heq]
  have hle (m : ℕ) : yNorm (Set.Icc a b) u' w' ≤
      B + yNorm (Set.Icc a b) (u m - u') (w m - w') :=
    (yNorm_triangle_sub _ _ _ _ _).trans (add_le_add (hbound m) le_rfl)
  have hh := ge_of_tendsto' (tendsto_const_nhds.add hlim) hle
  simpa only [add_zero] using hh

private theorem hcoeff_sub_aux (L : ℝ) (f g : Hsig) (k : ℤ) :
    hcoeff L (f - g) k = hcoeff L f k - hcoeff L g k := by
  simp only [hcoeff, lp.coeFn_sub, Pi.sub_apply, mul_sub]

/-- Free evolution belongs to `Y`, uniformly on time intervals of length at most two. -/
theorem exists_isYRep_prop (L : ℝ) (hL : 0 < L) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ a b : ℝ, a ≤ b → b - a ≤ 2 → ∀ (t₀ : ℝ) (ψ : Hsig),
      ∃ w, IsYRep L (Set.Icc a b) (fun t ↦ prop L (t - t₀) ψ) w ∧
        yNorm (Set.Icc a b) (fun t ↦ prop L (t - t₀) ψ) w ≤ ENNReal.ofReal C₁ * ‖ψ‖ₑ := by
  obtain ⟨C, hC, hstr⟩ := l8_estimate L hL 2 (by norm_num)
  let K := 1 + C ^ (1 / 8 : ℝ)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro a b hab hba t₀ ψ
  let f := fun m : ℕ ↦ hproj L (2 ^ m) ψ
  let S := fun m : ℕ ↦ modes L (2 ^ m)
  let u := fun m t ↦ prop L (t - t₀) (f m)
  let w := fun m t ↦ synthB L (S m) (hcoeff L (u m t))
  have hf (m : ℕ) (k : ℤ) (hk : k ∉ S m) : hcoeff L (f m) k = 0 := by
    rw [hcoeff_hproj, ite_eq_right hk]
  have hm (m : ℕ) := free_finite_bound L hL C hC hstr a b t₀ hab hba (S m) (f m) (hf m)
  have hrep (m : ℕ) : IsYRep L (Set.Icc a b) (u m) (w m) := (hm m).1
  have hdiff (m n : ℕ) : yNorm (Set.Icc a b) (u m - u n) (w m - w n) ≤
      ENNReal.ofReal K * edist (f m) (f n) := by
    have hfs (k : ℤ) (hk : k ∉ S m ∪ S n) : hcoeff L (f m - f n) k = 0 := by
      rw [hcoeff_sub_aux, hf m k (fun h ↦ hk (Finset.mem_union_left _ h)),
        hf n k (fun h ↦ hk (Finset.mem_union_right _ h)), sub_self]
    obtain ⟨hz, hb⟩ := free_finite_bound L hL C hC hstr a b t₀ hab hba
      (S m ∪ S n) (f m - f n) hfs
    have he : (fun t ↦ prop L (t - t₀) (f m - f n)) = u m - u n := by
      funext t
      exact map_sub _ _ _
    rw [he] at hz hb
    have heq := yNorm_congr_rep (u m - u n) (((hrep m).sub (hrep n)).ae_eq hL hz)
    rw [heq, edist_eq_enorm_sub]
    exact hb
  have hc := y_cauchy_of_bound f (tendsto_hproj L hL ψ).cauchySeq
    a b K u w hdiff
  apply exists_rep_of_approx u w hrep hc (fun t ↦ prop L (t - t₀) ψ)
  · intro t _
    exact (prop L (t - t₀)).continuous.tendsto ψ |>.comp (tendsto_hproj L hL ψ)
  · intro m
    apply (hm m).2.trans
    have hh : ‖f m‖ₑ ≤ ‖ψ‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_hproj_le L _ ψ)
    gcongr

private noncomputable def hcoeffCLM (L : ℝ) (k : ℤ) : Hsig →L[ℂ] ℂ :=
  (((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ)) • lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k

private theorem hcoeffCLM_apply (L : ℝ) (k : ℤ) (f : Hsig) :
    hcoeffCLM L k f = hcoeff L f k := rfl

private noncomputable def synthCLM (L : ℝ) (S : Finset ℤ) : Hsig →L[ℂ] (ℝ →ᵇ ℂ) :=
  ∑ k ∈ S, (hcoeffCLM L k).smulRight (modeB L k)

private theorem synthCLM_apply (L : ℝ) (S : Finset ℤ) (f : Hsig) :
    synthCLM L S f = synthB L S (hcoeff L f) := by
  simp only [synthCLM, sum_apply, ContinuousLinearMap.smulRight_apply,
    hcoeffCLM_apply, synthB]

private theorem synth_prop_eq (L : ℝ) (S : Finset ℤ) (f : Hsig) (t s : ℝ) :
    synthCLM L S (prop L (t - s) f) = freeSynth L S (hcoeff L (prop L (-s) f)) t := by
  rw [synthCLM_apply]
  unfold freeSynth
  congr 1
  funext k
  rw [show t - s = t + (-s) by ring, prop_add, ContinuousLinearMap.comp_apply, hcoeff_prop]

private theorem duhamel_support (L t₀ a b : ℝ) (G : ℝ → Hsig)
    (hG : IntegrableOn G (Set.Icc a b)) (ht₀ : t₀ ∈ Set.Icc a b) (S : Finset ℤ)
    (hS : ∀ᵐ s ∂volume.restrict (Set.Icc a b), ∀ k ∉ S, hcoeff L (G s) k = 0) :
    ∀ t ∈ Set.Icc a b, ∀ k ∉ S, hcoeff L (duhamel L t₀ G t) k = 0 := by
  intro t ht k hk
  have hi := interval_integrable_of_mem _
    (integrable_prop_apply L (fun s ↦ t - s) (by fun_prop) G a b hG) ht₀ ht
  change hcoeffCLM L k (-(Complex.I • ∫ s in t₀..t, prop L (t - s) (G s))) = 0
  rw [map_neg, map_smul, ← (hcoeffCLM L k).intervalIntegral_comp_comm hi]
  have hz : (∫ s in t₀..t, hcoeffCLM L k (prop L (t - s) (G s))) = 0 := by
    apply intervalIntegral.integral_zero_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hS] with s hs
    intro hst
    have hsI : s ∈ Set.Icc a b :=
      Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hst)
    rw [hcoeffCLM_apply, hcoeff_prop, hs hsI k hk, mul_zero]
  rw [hz, smul_zero, neg_zero]

private theorem finite_duhamel_bound (L : ℝ) (hL : 0 < L) (C : ℝ) (hC : 0 < C)
    (hstr : ∀ a b : ℝ, a ≤ b → b - a ≤ 2 → ∀ (S : Finset ℤ) (c : ℤ → ℂ),
      ∫⁻ t in Set.Icc a b, ‖freeSynth L S c t‖ₑ ^ 8 ≤ ENNReal.ofReal C *
        (∑ k ∈ S, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖c k‖ₑ ^ 2) ^ 4)
    (a b t₀ : ℝ) (ht₀ : t₀ ∈ Set.Icc a b) (hba : b - a ≤ 2)
    (G : ℝ → Hsig) (hGs : StronglyMeasurable G) (hG : IntegrableOn G (Set.Icc a b))
    (S : Finset ℤ)
    (hS : ∀ᵐ s ∂volume.restrict (Set.Icc a b), ∀ k ∉ S, hcoeff L (G s) k = 0) :
    let w := fun t ↦ synthB L S (hcoeff L (duhamel L t₀ G t))
    IsYRep L (Set.Icc a b) (duhamel L t₀ G) w ∧
      yNorm (Set.Icc a b) (duhamel L t₀ G) w ≤
        ENNReal.ofReal (1 + C ^ (1 / 8 : ℝ)) * ∫⁻ s in Set.Icc a b, ‖G s‖ₑ := by
  dsimp only
  let μ := volume.restrict (Set.Icc a b)
  let B := synthCLM L S
  let k := fun t s ↦ ‖B (prop L (t - s) (G s))‖ₑ
  have hrep := isYRep_finiteModes L hL a b S (duhamel L t₀ G)
    (continuousOn_duhamel L t₀ a b G hG ht₀).1 (duhamel_support L t₀ a b G hG ht₀ S hS)
  have hk : Measurable (Function.uncurry k) := by
    have hm : StronglyMeasurable (fun z : ℝ × ℝ ↦ B (prop L (z.1 - z.2) (G z.2))) :=
      B.continuous.comp_stronglyMeasurable ((continuous_prop_joint L).comp_stronglyMeasurable
        (f := fun z : ℝ × ℝ ↦ (z.1 - z.2, G z.2))
        ((continuous_fst.sub continuous_snd).stronglyMeasurable.prodMk
          (hGs.comp_measurable measurable_snd)))
    exact hm.enorm
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ‖synthB L S (hcoeff L (duhamel L t₀ G t))‖ₑ ≤ ∫⁻ s in Set.Icc a b, k t s := by
    have hi := interval_integrable_of_mem _
      (integrable_prop_apply L (fun s ↦ t - s) (by fun_prop) G a b hG) ht₀ ht
    rw [← synthCLM_apply]
    change ‖B (-(Complex.I • ∫ s in t₀..t, prop L (t - s) (G s)))‖ₑ ≤ _
    rw [map_neg, map_smul, ← B.intervalIntegral_comp_comm hi]
    rw [← ofReal_norm, norm_neg, norm_smul, Complex.norm_I, one_mul, ofReal_norm]
    exact enorm_interval_integral_le _ a b t₀ t ht₀ ht
  have hslice (s : ℝ) : (∫⁻ t, k t s ^ (8 : ℝ) ∂μ) ^ (1 / 8 : ℝ) ≤
      ENNReal.ofReal (C ^ (1 / 8 : ℝ)) * ‖G s‖ₑ := by
    have h₈ : ∫⁻ t in Set.Icc a b, ‖B (prop L (t - s) (G s))‖ₑ ^ (8 : ℕ) ≤
        ENNReal.ofReal C * ‖G s‖ₑ ^ 8 := by
      simp_rw [show ∀ t, B (prop L (t - s) (G s)) =
        freeSynth L S (hcoeff L (prop L (-s) (G s))) t from
        fun t ↦ synth_prop_eq L S (G s) t s]
      have hh := (hstr a b (ht₀.1.trans ht₀.2) hba S
        (hcoeff L (prop L (-s) (G s)))).trans
        (show ENNReal.ofReal C * _ ≤ ENNReal.ofReal C * (‖prop L (-s) (G s)‖ₑ ^ 2) ^ 4 by
          gcongr
          exact finite_energy_le L S (prop L (-s) (G s)))
      simpa only [← pow_mul, ← ofReal_norm, norm_prop] using hh
    have he : (∫⁻ t, k t s ^ (8 : ℝ) ∂μ) =
        ∫⁻ t in Set.Icc a b, ‖B (prop L (t - s) (G s))‖ₑ ^ (8 : ℕ) :=
      lintegral_congr fun t ↦ ENNReal.rpow_natCast _ 8
    rw [he]
    simpa only [← ENNReal.ofReal_rpow_of_pos hC] using eighth_root_bound _ _ _ h₈
  have hlp : eLpNorm (fun t ↦ synthB L S (hcoeff L (duhamel L t₀ G t))) 8 μ ≤
      ENNReal.ofReal (C ^ (1 / 8 : ℝ)) * ∫⁻ s, ‖G s‖ₑ ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hrep.2.2.1]
    norm_num only [ENNReal.toReal_ofNat]
    calc
      _ ≤ (∫⁻ t, (∫⁻ s, k t s ∂μ) ^ (8 : ℝ) ∂μ) ^ (1 / 8 : ℝ) := by
        apply ENNReal.rpow_le_rpow _ (by norm_num)
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact ENNReal.rpow_le_rpow (hpoint t ht) (by norm_num)
      _ ≤ ∫⁻ s, (∫⁻ t, k t s ^ (8 : ℝ) ∂μ) ^ (1 / 8 : ℝ) ∂μ :=
        InfiniteVolume.lintegral_lintegral_rpow_le μ μ k hk 8 (by norm_num)
      _ ≤ ∫⁻ s, ENNReal.ofReal (C ^ (1 / 8 : ℝ)) * ‖G s‖ₑ ∂μ := lintegral_mono hslice
      _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  refine ⟨hrep, ?_⟩
  have hs : (⨆ t ∈ Set.Icc a b, ‖duhamel L t₀ G t‖ₑ) ≤ ∫⁻ s, ‖G s‖ₑ ∂μ :=
    iSup_le fun t ↦ iSup_le fun ht ↦ (continuousOn_duhamel L t₀ a b G hG ht₀).2 t ht
  apply (add_le_add hs hlp).trans_eq
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, add_mul, one_mul]

private theorem duhamel_congr_ae (L t₀ a b : ℝ) (G F : ℝ → Hsig)
    (h : G =ᵐ[volume.restrict (Set.Icc a b)] F) (ht₀ : t₀ ∈ Set.Icc a b) :
    Set.EqOn (duhamel L t₀ G) (duhamel L t₀ F) (Set.Icc a b) := by
  intro t ht
  unfold duhamel
  congr 2
  apply intervalIntegral.integral_congr_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h] with s hs
  intro hst
  rw [hs (Set.uIcc_subset_Icc ht₀ ht (Set.uIoc_subset_uIcc hst))]

/-- Duhamel maps integrable `H^σ` inputs to `Y`, with a uniform `L¹` bound. -/
theorem exists_isYRep_duhamel (L : ℝ) (hL : 0 < L) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ a b t₀ : ℝ, t₀ ∈ Set.Icc a b → b - a ≤ 2 → ∀ G : ℝ → Hsig,
      IntegrableOn G (Set.Icc a b) →
      ∃ w, IsYRep L (Set.Icc a b) (duhamel L t₀ G) w ∧
        yNorm (Set.Icc a b) (duhamel L t₀ G) w ≤
          ENNReal.ofReal C₁ * ∫⁻ s in Set.Icc a b, ‖G s‖ₑ := by
  classical
  obtain ⟨C, hC, hstr⟩ := l8_estimate L hL 2 (by norm_num)
  let K := 1 + C ^ (1 / 8 : ℝ)
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro a b t₀ ht₀ hba G hG
  let μ := volume.restrict (Set.Icc a b)
  let F := hG.aestronglyMeasurable.mk G
  have hFs : StronglyMeasurable F := hG.aestronglyMeasurable.stronglyMeasurable_mk
  have hGF : G =ᵐ[μ] F := hG.aestronglyMeasurable.ae_eq_mk
  have hF : Integrable F μ := hG.congr hGF
  let S := fun m : ℕ ↦ modes L (2 ^ m)
  let g := fun m s ↦ hproj L (2 ^ m) (F s)
  have hgs (m : ℕ) : StronglyMeasurable (g m) :=
    (hproj L (2 ^ m)).continuous.comp_stronglyMeasurable hFs
  have hgi (m : ℕ) : Integrable (g m) μ :=
    hF.norm.mono' (hgs m).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ norm_hproj_le L (2 ^ m) (F s))
  have hsupport (m : ℕ) (s : ℝ) (k : ℤ) (hk : k ∉ S m) : hcoeff L (g m s) k = 0 := by
    rw [hcoeff_hproj, ite_eq_right hk]
  let u := fun m ↦ duhamel L t₀ (g m)
  let w := fun m t ↦ synthB L (S m) (hcoeff L (u m t))
  have hm (m : ℕ) := finite_duhamel_bound L hL C hC hstr a b t₀ ht₀ hba
    (g m) (hgs m) (hgi m) (S m) (Eventually.of_forall (hsupport m))
  have hrep (m : ℕ) : IsYRep L (Set.Icc a b) (u m) (w m) := (hm m).1
  -- The projections converge in `L¹` by dominated convergence, without a global `Lp` instance.
  have hdelta : Tendsto (fun m ↦ eLpNorm (g m - F) 1 μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun m ↦ ∫ s, ‖g m s - F s‖ ∂μ) atTop (𝓝 0) := by
      have hh := tendsto_integral_of_dominated_convergence (μ := μ)
        (F := fun m s ↦ ‖g m s - F s‖) (f := fun _ ↦ (0 : ℝ)) (fun s ↦ 2 * ‖F s‖)
        (fun m ↦ ((hgs m).aestronglyMeasurable.sub hFs.aestronglyMeasurable).norm)
        (hF.norm.const_mul 2)
        (fun m ↦ Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact (norm_sub_le _ _).trans (by linarith [norm_hproj_le L (2 ^ m) (F s)]))
        (Eventually.of_forall fun s ↦ by
          have hp := ((tendsto_hproj L hL (F s)).sub
            (tendsto_const_nhds (x := F s))).norm
          simpa only [sub_self, norm_zero] using hp)
      simpa only [integral_zero] using hh
    have he (m : ℕ) : eLpNorm (g m - F) 1 μ =
        ENNReal.ofReal (∫ s, ‖g m s - F s‖ ∂μ) := by
      change eLpNorm (g m - F) 1 μ = ENNReal.ofReal (∫ s, ‖(g m - F) s‖ ∂μ)
      rw [eLpNorm_one_eq_lintegral_enorm ((hgi m).sub hF).aestronglyMeasurable,
        ofReal_integral_norm_eq_lintegral_enorm ((hgi m).sub hF)]
    simp_rw [he]
    have hh := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim
    change Tendsto (fun m ↦ ENNReal.ofReal (∫ s, ‖g m s - F s‖ ∂μ)) atTop
      (𝓝 (ENNReal.ofReal 0)) at hh
    simpa only [ENNReal.ofReal_zero] using hh
  have hgLp (m : ℕ) : MemLp (g m) 1 μ := memLp_one_iff_integrable.mpr (hgi m)
  have hFLp : MemLp F 1 μ := memLp_one_iff_integrable.mpr hF
  let X : ℕ → Lp Hsig 1 μ := fun m ↦ (hgLp m).toLp (g m)
  have hX : CauchySeq X :=
    ((Lp.tendsto_Lp_iff_tendsto_eLpNorm'' g hgLp F hFLp).mpr hdelta).cauchySeq
  have hdiff (m n : ℕ) : yNorm (Set.Icc a b) (u m - u n) (w m - w n) ≤
      ENNReal.ofReal K * edist (X m) (X n) := by
    have hs : ∀ᵐ s ∂μ, ∀ k ∉ S m ∪ S n, hcoeff L ((g m - g n) s) k = 0 := by
      apply Eventually.of_forall
      intro s k hk
      rw [Pi.sub_apply, hcoeff_sub_aux,
        hsupport m s k (fun h ↦ hk (Finset.mem_union_left _ h)),
        hsupport n s k (fun h ↦ hk (Finset.mem_union_right _ h)), sub_self]
    obtain ⟨hz, hb⟩ := finite_duhamel_bound L hL C hC hstr a b t₀ ht₀ hba (g m - g n)
      ((hgs m).sub (hgs n)) ((hgi m).sub (hgi n)) (S m ∪ S n) hs
    have he : Set.EqOn (duhamel L t₀ (g m - g n)) (u m - u n) (Set.Icc a b) :=
      duhamel_sub L t₀ a b (g m) (g n) (hgi m) (hgi n) ht₀
    have hz' := hz.congr he
    rw [yNorm_congr_rep (u m - u n) (((hrep m).sub (hrep n)).ae_eq hL hz'),
      ← yNorm_congr he]
    rw [Lp.edist_toLp_toLp (g m) (g n) (hgLp m) (hgLp n),
      eLpNorm_one_eq_lintegral_enorm ((hgi m).sub (hgi n)).aestronglyMeasurable]
    exact hb
  have hc := y_cauchy_of_bound X hX a b K u w hdiff
  apply exists_rep_of_approx u w hrep hc (duhamel L t₀ G)
  · intro t ht
    have heq := duhamel_congr_ae L t₀ a b G F hGF ht₀ ht
    rw [heq]
    apply tendsto_iff_edist_tendsto_0.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdelta
      (fun m ↦ zero_le)
    intro m
    change edist (duhamel L t₀ (g m) t) (duhamel L t₀ F t) ≤ eLpNorm (g m - F) 1 μ
    rw [edist_eq_enorm_sub, ← duhamel_sub L t₀ a b (g m) F (hgi m) hF ht₀ t ht,
      eLpNorm_one_eq_lintegral_enorm ((hgi m).sub hF).aestronglyMeasurable]
    exact (continuousOn_duhamel L t₀ a b (g m - F) ((hgi m).sub hF) ht₀).2 t ht
  · intro m
    apply (hm m).2.trans
    have hnorm : ∫⁻ s, ‖g m s‖ₑ ∂μ ≤ ∫⁻ s, ‖F s‖ₑ ∂μ := by
      apply lintegral_mono
      intro s
      change ‖g m s‖ₑ ≤ ‖F s‖ₑ
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_hproj_le L (2 ^ m) (F s))
    have heq : (∫⁻ s, ‖F s‖ₑ ∂μ) = ∫⁻ s, ‖G s‖ₑ ∂μ :=
      lintegral_congr_ae (hGF.symm.fun_comp (fun f : Hsig ↦ ‖f‖ₑ))
    rw [heq] at hnorm
    gcongr

end InfiniteVolume.Periodic

end
