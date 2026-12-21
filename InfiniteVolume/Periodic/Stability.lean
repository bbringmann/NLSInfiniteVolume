module

public import InfiniteVolume.Periodic.Galerkin
public import InfiniteVolume.Periodic.Sobolev
public import InfiniteVolume.Periodic.LocalTheory

import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability

Stability and Galerkin convergence: Lemmas 5.7, 5.8 and the truncated case of Proposition 5.2 of
`docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `v_N(t) = Ψ^N_t(P_N φ)` in `H^σ`. -/
noncomputable def galSol (p L N t : ℝ) (φ : Hsig) : Hsig :=
  ofGal L N (galFlow p L N t (toGal L N (hcoeff L φ)))

/-- The `C`-representative of `v_N(t)`: the trigonometric polynomial itself. -/
noncomputable def galRep (p L N t : ℝ) (φ : Hsig) : ℝ →ᵇ ℂ :=
  ofGalB L N (galFlow p L N t (toGal L N (hcoeff L φ)))

private lemma memℓp_finiteModes_aux (S : Finset ℤ) (f : ℤ → ℂ)
    (hf : ∀ k ∉ S, f k = 0) : Memℓp f 2 := by
  apply memℓp_gen
  have hs : Summable (fun k : ℤ ↦ ‖f k‖ ^ (2 : ℝ)) := by
    apply (hasSum_sum_of_ne_finset_zero (s := S) ?_).summable
    intro k hk
    rw [hf k hk]
    simp
  simpa only [ENNReal.toReal_ofNat] using hs

private lemma hcoeff_ofGal_aux (L N : ℝ) (a : GalSpace L N) (k : ℤ) :
    hcoeff L (ofGal L N a) k = galExt L N a k := by
  have hmem : Memℓp
      (fun j : ℤ ↦ ((jp ((j : ℝ) / L) ^ sigma : ℝ) : ℂ) * galExt L N a j) 2 := by
    apply memℓp_finiteModes_aux (modes L N)
    intro j hj
    simp [galExt, hj]
  exact hcoeff_ofCoeff L (galExt L N a) hmem k

private lemma hcoeff_add_ofGal_aux (L N : ℝ) (a b : GalSpace L N) (k : ℤ) :
    hcoeff L (ofGal L N a + ofGal L N b) k = galExt L N a k + galExt L N b k := by
  have ha := hcoeff_ofGal_aux L N a k
  have hb := hcoeff_ofGal_aux L N b k
  change ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) *
    (ofGal L N a k + ofGal L N b k) = galExt L N a k + galExt L N b k
  change ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * ofGal L N a k = _ at ha
  change ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * ofGal L N b k = _ at hb
  calc
    _ = ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * ofGal L N a k +
        ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * ofGal L N b k := by rw [mul_add]
    _ = _ := by rw [ha, hb]

private lemma hcoeff_smul_ofGal_aux (L N : ℝ) (c : ℂ) (a : GalSpace L N) (k : ℤ) :
    hcoeff L (c • ofGal L N a) k = c * galExt L N a k := by
  have ha := hcoeff_ofGal_aux L N a k
  change ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) *
    (c * ofGal L N a k) = c * galExt L N a k
  change ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * ofGal L N a k = _ at ha
  calc
    _ = c * (((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * ofGal L N a k) := by ring
    _ = _ := by rw [ha]

private lemma galExt_add_aux (L N : ℝ) (a b : GalSpace L N) (k : ℤ) :
    galExt L N (a + b) k = galExt L N a k + galExt L N b k := by
  by_cases hk : k ∈ modes L N <;> simp [galExt, hk]

private lemma galExt_smul_aux (L N : ℝ) (c : ℂ) (a : GalSpace L N) (k : ℤ) :
    galExt L N (c • a) k = c * galExt L N a k := by
  by_cases hk : k ∈ modes L N <;> simp [galExt, hk]

private noncomputable def ofGalLinear_aux (L N : ℝ) : GalSpace L N →ₗ[ℂ] Hsig where
  toFun := ofGal L N
  map_add' a b := by
    apply hsig_ext L
    intro k
    rw [hcoeff_ofGal_aux L N (a + b) k, galExt_add_aux]
    exact (hcoeff_add_ofGal_aux L N a b k).symm
  map_smul' c a := by
    apply hsig_ext L
    intro k
    rw [hcoeff_ofGal_aux L N (c • a) k, galExt_smul_aux]
    exact (hcoeff_smul_ofGal_aux L N c a k).symm

private theorem continuous_ofGal_aux (L N : ℝ) :
    Continuous (fun a : GalSpace L N ↦ ofGal L N a) := by
  exact (ofGalLinear_aux L N).continuous_of_finiteDimensional

private lemma galExt_eq_of_mem_aux (L N : ℝ) (a : GalSpace L N) (k : ℤ)
    (hk : k ∈ modes L N) : galExt L N a k = a ⟨k, hk⟩ := by
  simp [galExt, hk]

private lemma galExt_eq_zero_of_not_mem_aux (L N : ℝ) (a : GalSpace L N) (k : ℤ)
    (hk : k ∉ modes L N) : galExt L N a k = 0 := by
  simp [galExt, hk]

private theorem galSol_continuous_aux (p L N : ℝ) (hp3 : 3 ≤ p) (hL : 0 < L)
    (φ : Hsig) : Continuous (fun t ↦ galSol p L N t φ) := by
  let a := toGal L N (hcoeff L φ)
  change Continuous (fun t ↦ ofGal L N (galFlow p L N t a))
  exact (continuous_ofGal_aux L N).comp
    ((continuous_galFlow p hp3 L hL N).comp (continuous_id.prodMk continuous_const))

private theorem galSol_support_aux (p L N t : ℝ) (φ : Hsig) (k : ℤ)
    (hk : k ∉ modes L N) : hcoeff L (galSol p L N t φ) k = 0 := by
  rw [galSol, hcoeff_ofGal_aux]
  exact galExt_eq_zero_of_not_mem_aux L N _ k hk

private theorem galSol_rep_aux (p L N t : ℝ) (φ : Hsig) :
    galRep p L N t φ = synthB L (modes L N) (hcoeff L (galSol p L N t φ)) := by
  apply BoundedContinuousFunction.ext
  intro x
  simp only [galRep, galSol, ofGalB, synthB]
  simp only [sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [hcoeff_ofGal_aux]

private theorem galSol_isYRep_aux (p L N : ℝ) (hp3 : 3 ≤ p) (hL : 0 < L) (φ : Hsig)
    (a b : ℝ) : IsYRep L (Set.Icc a b) (fun t ↦ galSol p L N t φ)
      (fun t ↦ galRep p L N t φ) := by
  have hrepeq : (fun t ↦ galRep p L N t φ) =
      (fun t ↦ synthB L (modes L N) (hcoeff L (galSol p L N t φ))) := by
    funext t
    exact galSol_rep_aux p L N t φ
  rw [hrepeq]
  apply isYRep_finiteModes L hL a b (modes L N) _
    (galSol_continuous_aux p L N hp3 hL φ).continuousOn
  intro t ht k hk
  exact galSol_support_aux p L N t φ k hk

private theorem scalar_variation_from_deriv_aux (c : ℂ) (s t : ℝ) (f g : ℝ → ℂ)
    (hg : IntervalIntegrable g volume s t)
    (hd : ∀ r ∈ Set.uIcc s t, HasDerivAt f (c * f r - Complex.I * g r) r) :
    f t = Complex.exp (c * (t : ℂ)) *
      (Complex.exp (-c * (s : ℂ)) * f s - Complex.I *
        ∫ q in s..t, Complex.exp (-c * (q : ℂ)) * g q) := by
  let H := fun r : ℝ ↦ Complex.exp (-c * (r : ℂ)) * g r
  let F := fun r : ℝ ↦ Complex.exp (-c * (r : ℂ)) * f r
  have hHi : IntervalIntegrable H volume s t := hg.continuousOn_mul (by fun_prop)
  have hInt : IntervalIntegrable (fun r ↦ -Complex.I * H r) volume s t := hHi.const_mul _
  have hder (r : ℝ) (hr : r ∈ Set.uIcc s t) :
      HasDerivAt F (-Complex.I * H r) r := by
    have hE := (Complex.hasDerivAt_exp (-c * (r : ℂ))).comp r
      (((hasDerivAt_id r).ofReal_comp).const_mul (-c))
    have hP := hE.mul (hd r hr)
    convert hP using 1
    · funext x
      rfl
    · dsimp [H]
      ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hInt
  have hrel : Complex.exp (-c * (t : ℂ)) * f t =
      Complex.exp (-c * (s : ℂ)) * f s - Complex.I *
        ∫ q in s..t, Complex.exp (-c * (q : ℂ)) * g q := by
    have hh : (∫ q in s..t, -Complex.I * H q) = F t - F s := hFTC
    dsimp [F, H] at hh
    rw [intervalIntegral.integral_const_mul] at hh
    linear_combination -hh
  have hcancel : Complex.exp (c * (t : ℂ)) * Complex.exp (-c * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    rw [show c * (t : ℂ) + -c * (t : ℂ) = 0 by ring, Complex.exp_zero]
  calc
    f t = Complex.exp (c * (t : ℂ)) *
        (Complex.exp (-c * (t : ℂ)) * f t) := by rw [← mul_assoc, hcancel, one_mul]
    _ = _ := by rw [hrel]

private noncomputable def galCoordCLM_aux (L N : ℝ) (k : ℤ) (hk : k ∈ modes L N) :
    GalSpace L N →L[ℝ] ℂ := by
  let i : ↥(modes L N) := ⟨k, hk⟩
  exact
    { toFun := fun a ↦ a i
      map_add' := fun a b ↦ rfl
      map_smul' := fun c a ↦ rfl
      cont := continuous_apply i }

private theorem galFlow_coord_deriv_aux (p L N : ℝ) (hp3 : 3 ≤ p) (hL : 0 < L)
    (a : GalSpace L N) (k : ℤ) (hk : k ∈ modes L N) (t : ℝ) :
    HasDerivAt (fun r ↦ galFlow p L N r a ⟨k, hk⟩)
      (galField p L N (galFlow p L N t a) ⟨k, hk⟩) t := by
  let P := galCoordCLM_aux L N k hk
  have hv := (galFlow_spec p hp3 L hL N a).2 t
  have hc := (P.hasFDerivAt).comp t hv.hasFDerivAt
  have hh := hc.hasDerivAt
  convert hh using 1
  · funext r
    rfl
  · simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul,
      ContinuousLinearMap.comp_apply]
    rfl

private noncomputable def hcoeffCLM_stability_aux (L : ℝ) (k : ℤ) : Hsig →L[ℂ] ℂ :=
  ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) • lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k

private theorem hcoeff_add_stability_aux (L : ℝ) (f g : Hsig) (k : ℤ) :
    hcoeff L (f + g) k = hcoeff L f k + hcoeff L g k := by
  simp only [hcoeff, lp.coeFn_add, Pi.add_apply, mul_add]

private theorem continuous_prop_joint_stability_aux (L : ℝ) :
    Continuous (fun z : ℝ × Hsig ↦ prop L z.1 z.2) := by
  apply continuous_prod_of_continuous_lipschitzWith' _ 1
  · intro t
    apply Isometry.lipschitzWith
    apply Isometry.of_dist_eq
    intro f g
    rw [dist_eq_norm, ← map_sub, norm_prop, dist_eq_norm]
  · exact continuous_prop_apply L

private theorem integrable_prop_apply_stability_aux (L a b t : ℝ) (G : ℝ → Hsig)
    (hG : IntegrableOn G (Set.Icc a b)) :
    IntegrableOn (fun s ↦ prop L (t - s) (G s)) (Set.Icc a b) := by
  have hpair : AEStronglyMeasurable (fun s ↦ (t - s, G s))
      (volume.restrict (Set.Icc a b)) :=
    (continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hG.aestronglyMeasurable
  have hm : AEStronglyMeasurable (fun s ↦ prop L (t - s) (G s))
      (volume.restrict (Set.Icc a b)) :=
    Continuous.comp_aestronglyMeasurable (g := fun z : ℝ × Hsig ↦ prop L z.1 z.2)
      (f := fun s ↦ (t - s, G s)) (continuous_prop_joint_stability_aux L) hpair
  exact hG.norm.mono' hm (Eventually.of_forall fun s ↦
    (norm_prop L (t - s) (G s)).le)

private theorem intervalIntegrable_of_Icc_stability_aux {a b s t : ℝ} (G : ℝ → Hsig)
    (hG : IntegrableOn G (Set.Icc a b)) (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    IntervalIntegrable G volume s t := by
  apply IntegrableOn.intervalIntegrable
  apply hG.mono_set
  exact Set.uIcc_subset_Icc hs ht

private theorem hcoeff_duhamel_stability_aux (L t₀ a b t : ℝ) (G : ℝ → Hsig)
    (hG : IntegrableOn G (Set.Icc a b)) (ht₀ : t₀ ∈ Set.Icc a b)
    (ht : t ∈ Set.Icc a b) (k : ℤ) :
    hcoeff L (duhamel L t₀ G t) k = -Complex.I *
      ∫ s in t₀..t,
        Complex.exp (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)) * (t - s : ℂ)) *
          hcoeff L (G s) k := by
  let H := hcoeffCLM_stability_aux L k
  have hi := intervalIntegrable_of_Icc_stability_aux _
    (integrable_prop_apply_stability_aux L a b t G hG) ht₀ ht
  change H (-(Complex.I • ∫ s in t₀..t, prop L (t - s) (G s))) = _
  rw [map_neg, map_smul, ← H.intervalIntegral_comp_comm hi]
  have heq : (∫ s in t₀..t, H (prop L (t - s) (G s))) =
      ∫ s in t₀..t,
        Complex.exp (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)) * (t - s : ℂ)) *
          hcoeff L (G s) k := by
    apply intervalIntegral.integral_congr
    intro s hs
    change hcoeff L (prop L (t - s) (G s)) k = _
    rw [hcoeff_prop]
    have hex : Complex.exp (((-((t - s) * ((k : ℝ) / L) ^ 2) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)) * (t - s : ℂ)) := by
      congr 1
      push_cast
      ring
    rw [hex]
  rw [heq, smul_eq_mul]
  ring

private theorem galFlow_scalar_deriv_aux (p L N : ℝ) (hp3 : 3 ≤ p) (hL : 0 < L)
    (a : GalSpace L N) (k : ℤ) (hk : k ∈ modes L N) (t : ℝ) :
    HasDerivAt (fun r ↦ galFlow p L N r a ⟨k, hk⟩)
      (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)) *
        galFlow p L N t a ⟨k, hk⟩ - Complex.I *
          coeff L k (fun x ↦ nlsNonlin p (ofGalB L N (galFlow p L N t a) x))) t := by
  convert galFlow_coord_deriv_aux p L N hp3 hL a k hk t using 1
  · simp only [galField]
    ring

/-- Lemma 5.2's truncated solution is the finite dimensional Galerkin orbit. -/
theorem isStrongSol_galSol (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) (N : ℝ)
    (φ : Hsig) :
    IsStrongSol p L ↑(modes L N) Set.univ 0 (hproj L N φ) (fun t ↦ galSol p L N t φ)
      (fun t ↦ galRep p L N t φ) := by
  classical
  let u := fun t ↦ galSol p L N t φ
  let w := fun t ↦ galRep p L N t φ
  let Λ : Set ℤ := ↑(modes L N)
  let a₀ := toGal L N (hcoeff L φ)
  let G := fun r ↦ nonlinH p L Λ (w r)
  have hrep (a b : ℝ) : IsYRep L (Set.Icc a b) u w := by
    exact galSol_isYRep_aux p L N hp3 hL φ a b
  refine ⟨Set.mem_univ 0, ?_, ?_⟩
  · intro a b hab
    exact hrep a b
  · intro t ht
    apply hsig_ext L
    intro k
    let s := min 0 t
    let q := max 0 t
    have hs : 0 ∈ Set.Icc s q := ⟨min_le_left _ _, le_max_left _ _⟩
    have htq : t ∈ Set.Icc s q := ⟨min_le_right _ _, le_max_right _ _⟩
    have hsq : s ≤ q := min_le_max
    obtain ⟨C, hC, hnonlin⟩ := lintegral_nonlinH_le p hp3 hp5
    have hG : IntegrableOn G (Set.Icc s q) :=
      (hnonlin L hL s q hsq Λ u w (hrep s q)).1
    have hGae := (hrep s q).aestronglyMeasurable_nonlinH hp3 hL Λ
    have hGi := intervalIntegrable_of_Icc_stability_aux G hG hs htq
    have hcoefI : IntervalIntegrable (fun r ↦ hcoeff L (G r) k) volume 0 t := by
      have hI : IntervalIntegrable (fun r ↦ hcoeffCLM_stability_aux L k (G r)) volume 0 t :=
        ⟨hcoeffCLM_stability_aux L k |>.integrable_comp hGi.1,
          hcoeffCLM_stability_aux L k |>.integrable_comp hGi.2⟩
      exact hI.congr (by intro r hr; rfl)
    let c : ℂ := -(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ))
    by_cases hk : k ∈ modes L N
    · let f := fun r ↦ galFlow p L N r a₀ ⟨k, hk⟩
      let g := fun r ↦ coeff L k (fun x ↦ nlsNonlin p (w r x))
      have hge : ∀ᵐ r ∂volume.restrict (Set.Icc s q), hcoeff L (G r) k = g r := by
        filter_upwards [hGae.2] with r hr
        simpa only [G, w, Λ, Set.indicator_of_mem hk] using hr k
      have hgc : IntervalIntegrable g volume 0 t := hcoefI.congr_ae (by
        apply (ae_restrict_iff' measurableSet_uIoc).mpr
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hge] with r hr hri
        exact hr (Set.uIoc_subset_uIcc hri))
      have hder (r : ℝ) (hr : r ∈ Set.uIcc 0 t) :
          HasDerivAt f (c * f r - Complex.I * g r) r := by
        simpa only [f, c, g, w, galRep] using
          galFlow_scalar_deriv_aux p L N hp3 hL a₀ k hk r
      have hvar := scalar_variation_from_deriv_aux c 0 t f g hgc hder
      have hinit : f 0 = hcoeff L (hproj L N φ) k := by
        have hh := (galFlow_spec p hp3 L hL N a₀).1
        simp only [f, hh, a₀, toGal]
        rw [hcoeff_hproj]
        simp only [hk, ite_true]
      have hkernel : Complex.exp (c * (t : ℂ)) *
          ∫ r in 0..t, Complex.exp (-c * (r : ℂ)) * g r =
            ∫ r in 0..t, Complex.exp (c * ((t - r : ℝ) : ℂ)) * g r := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro r hr
        have he : Complex.exp (c * (t : ℂ)) * Complex.exp (-c * (r : ℂ)) =
            Complex.exp (c * ((t - r : ℝ) : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        change Complex.exp (c * (t : ℂ)) *
          (Complex.exp (-c * (r : ℂ)) * g r) =
          Complex.exp (c * ((t - r : ℝ) : ℂ)) * g r
        rw [← mul_assoc, he]
      have hsource : ∫ r in 0..t,
          Complex.exp (c * ((t - r : ℝ) : ℂ)) * hcoeff L (G r) k =
            ∫ r in 0..t, Complex.exp (c * ((t - r : ℝ) : ℂ)) * g r := by
        apply intervalIntegral.integral_congr_ae
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hge] with r hr hri
        rw [hr (Set.uIoc_subset_uIcc hri)]
      have hduh := hcoeff_duhamel_stability_aux L 0 s q t G hG hs htq k
      have hfree : hcoeff L (prop L t (hproj L N φ)) k =
          Complex.exp (c * (t : ℂ)) * f 0 := by
        rw [hcoeff_prop]
        have he : Complex.exp (((-(t * ((k : ℝ) / L) ^ 2) : ℝ) : ℂ) * Complex.I) =
            Complex.exp (c * (t : ℂ)) := by
          dsimp [c]
          congr 1
          push_cast
          ring
        rw [he, hinit]
      have hleft : hcoeff L (u t) k = f t := by
        change hcoeff L (galSol p L N t φ) k = galFlow p L N t a₀ ⟨k, hk⟩
        rw [galSol, hcoeff_ofGal_aux, galExt_eq_of_mem_aux L N _ k hk]
      simp only [sub_zero]
      change hcoeff L (u t) k =
        hcoeff L (prop L t (hproj L N φ) + duhamel L 0 G t) k
      rw [hcoeff_add_stability_aux, hleft, hfree, hduh]
      have hsource' := hsource
      simp only [c] at hsource'
      simp only [Complex.ofReal_sub] at hsource'
      rw [hsource']
      have hkernel' := hkernel
      simp only [c, Complex.ofReal_sub] at hkernel'
      have hkernel'' := congrArg (fun z : ℂ ↦ -Complex.I * z) hkernel'
      rw [hvar, hinit]
      simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
      calc
        _ = Complex.exp (c * (t : ℂ)) * hcoeff L (hproj L N φ) k +
            -Complex.I * (Complex.exp (c * (t : ℂ)) *
              ∫ r in 0..t, Complex.exp (-c * (r : ℂ)) * g r) := by ring
        _ = _ := by rw [hkernel'']
    · have hzero : ∀ᵐ r ∂volume.restrict (Set.Icc s q), hcoeff L (G r) k = 0 := by
        filter_upwards [hGae.2] with r hr
        simpa only [G, w, Λ, Set.indicator_of_notMem hk] using hr k
      have hsource : ∫ r in 0..t,
          Complex.exp (-(Complex.I * ((((k : ℝ) / L) ^ 2 : ℝ) : ℂ)) *
            (t - r : ℂ)) * hcoeff L (G r) k = 0 := by
        calc
          _ = ∫ r in 0..t, (0 : ℂ) := by
            apply intervalIntegral.integral_congr_ae
            filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hzero] with r hr hri
            rw [hr (Set.uIoc_subset_uIcc hri), mul_zero]
          _ = 0 := intervalIntegral.integral_zero
      have hduh := hcoeff_duhamel_stability_aux L 0 s q t G hG hs htq k
      simp only [sub_zero]
      change hcoeff L (u t) k =
        hcoeff L (prop L t (hproj L N φ) + duhamel L 0 G t) k
      rw [hcoeff_add_stability_aux, galSol_support_aux p L N t φ k hk, hduh, hsource]
      simp only [hcoeff_prop, hcoeff_hproj, hk, ite_false, mul_zero, zero_add,
        mul_zero, zero_add]

private theorem toGal_ofGal_stability_aux (L N : ℝ) (a : GalSpace L N) :
    toGal L N (hcoeff L (ofGal L N a)) = a := by
  ext i
  change hcoeff L (ofGal L N a) i = a i
  rw [hcoeff_ofGal_aux]
  simp [galExt, i.2]

private theorem ofGal_toGal_stability_aux (L N : ℝ) (φ : Hsig) :
    ofGal L N (toGal L N (hcoeff L φ)) = hproj L N φ := by
  apply hsig_ext L
  intro k
  rw [hcoeff_ofGal_aux, hcoeff_hproj]
  by_cases hk : k ∈ modes L N
  · simp [toGal, galExt, hk]
  · simp [galExt, hk]

/-- Proposition 5.2: every truncated strong solution is the Galerkin orbit. -/
theorem IsStrongSol.eq_galFlow {p L : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (hL : 0 < L) {N : ℝ}
    {J : Set ℝ} (hJ : J.OrdConnected) {t₀ : ℝ} {ψ : Hsig} {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (h : IsStrongSol p L ↑(modes L N) J t₀ ψ u w) (hψ : ∀ k ∉ modes L N, hcoeff L ψ k = 0) :
    ∀ t ∈ J, u t = ofGal L N (galFlow p L N (t - t₀) (toGal L N (hcoeff L ψ))) := by
  let a₀ := toGal L N (hcoeff L ψ)
  let φ₁ := ofGal L N (galFlow p L N (-t₀) a₀)
  have hprojψ : hproj L N ψ = ψ := by
    apply hsig_ext L
    intro k
    rw [hcoeff_hproj]
    by_cases hk : k ∈ modes L N
    · simp [hk]
    · simp [hk, hψ k hk]
  have hprojφ₁ : hproj L N φ₁ = φ₁ := by
    apply hsig_ext L
    intro k
    rw [hcoeff_hproj, hcoeff_ofGal_aux]
    by_cases hk : k ∈ modes L N
    · simp [hk, galExt]
    · simp [hk, galExt]
  have hgal₀ := isStrongSol_galSol p hp3 hp5 L hL N φ₁
  have hgal : IsStrongSol p L ↑(modes L N) Set.univ 0 φ₁
      (fun t ↦ galSol p L N t φ₁) (fun t ↦ galRep p L N t φ₁) := by
    simpa only [hprojφ₁] using hgal₀
  have hdata : toGal L N (hcoeff L φ₁) = galFlow p L N (-t₀) a₀ :=
    toGal_ofGal_stability_aux L N (galFlow p L N (-t₀) a₀)
  have hcenter : galSol p L N t₀ φ₁ = ψ := by
    calc
      galSol p L N t₀ φ₁ = ofGal L N
          (galFlow p L N t₀ (toGal L N (hcoeff L φ₁))) := rfl
      _ = ofGal L N (galFlow p L N t₀ (galFlow p L N (-t₀) a₀)) := by rw [hdata]
      _ = ofGal L N (galFlow p L N 0 a₀) := by
        rw [← galFlow_add p hp3 L hL N t₀ (-t₀) a₀]
        simp only [add_neg_cancel]
      _ = ofGal L N a₀ := by rw [(galFlow_spec p hp3 L hL N a₀).1]
      _ = hproj L N ψ := ofGal_toGal_stability_aux L N ψ
      _ = ψ := hprojψ
  have hgal' : IsStrongSol p L ↑(modes L N) Set.univ t₀ ψ
      (fun t ↦ galSol p L N t φ₁) (fun t ↦ galRep p L N t φ₁) := by
    have hh := hgal.recenter hp3 hp5 hL Set.ordConnected_univ Set.ordConnected_univ
      (by intro t ht; exact Set.mem_univ t) (t₁ := t₀) (Set.mem_univ t₀)
    simpa only [hcenter] using hh
  have hgalJ := hgal'.recenter hp3 hp5 hL Set.ordConnected_univ hJ
    (by intro t ht; exact Set.mem_univ t) (t₁ := t₀) h.1
  have hgalJ' : IsStrongSol p L ↑(modes L N) J t₀ ψ
      (fun t ↦ galSol p L N t φ₁) (fun t ↦ galRep p L N t φ₁) := by
    simpa only [hgal'.apply_initial] using hgalJ
  have heq := h.eqOn hp3 hp5 hL hJ hgalJ' h.1
    (h.apply_initial.trans hgalJ'.apply_initial.symm)
  intro t ht
  rw [heq ht]
  change ofGal L N (galFlow p L N t (toGal L N (hcoeff L φ₁))) =
    ofGal L N (galFlow p L N (t - t₀) a₀)
  rw [hdata]
  congr 1
  simpa only [sub_eq_add_neg] using
    (galFlow_add p hp3 L hL N t (-t₀) a₀).symm

private theorem yNorm_eq_of_representatives_stability_aux {L a b : ℝ} {u v : ℝ → Hsig}
    {w z : ℝ → ℝ →ᵇ ℂ} (hL : 0 < L) (hu : IsYRep L (Set.Icc a b) u w)
    (hv : IsYRep L (Set.Icc a b) v z) (heq : Set.EqOn u v (Set.Icc a b)) :
    yNorm (Set.Icc a b) u w = yNorm (Set.Icc a b) v z := by
  have hae := hu.ae_eq hL (hv.congr heq.symm)
  calc
    yNorm (Set.Icc a b) u w = yNorm (Set.Icc a b) u z := by
      unfold yNorm
      rw [eLpNorm_congr_ae hae]
    _ = yNorm (Set.Icc a b) v z := yNorm_congr heq z

private theorem stability_smallness_aux {p : ℝ} (_hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    {Cd Cn Cy : ℝ} (hCd : 0 < Cd) (hCn : 0 < Cn) (hCy : 0 < Cy) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ K : ℝ, 1 ≤ K → ∀ ℓ : ℝ, 0 ≤ ℓ →
      ℓ ≤ 2 * localTime c₀ (localExponent p) K →
        Cd * Cn * ℓ ^ theta p * (2 * Cy * K) ^ (p - 1) ≤ 1 / 2 := by
  have hθ : 0 < theta p := by unfold theta; linarith
  let D := 2 * Cd * Cn * (2 * Cy) ^ (p - 1)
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
    _ ≤ Cd * Cn * (2 * c₀ * K ^ (-localExponent p)) ^ theta p *
        (2 * Cy * K) ^ (p - 1) := by gcongr
    _ = Cd * Cn * D⁻¹ * (2 * Cy) ^ (p - 1) *
        (K ^ (-(p - 1)) * K ^ (p - 1)) := by
      rw [Real.mul_rpow (by dsimp [c₀]; positivity) (Real.rpow_nonneg hK0.le _),
        ← Real.rpow_mul hK0.le, hpow, hroot,
        Real.mul_rpow (by positivity : 0 ≤ 2 * Cy) hK0.le]
      ring
    _ = 1 / 2 := by
      rw [← Real.rpow_add hK0, neg_add_cancel, Real.rpow_zero, mul_one]
      dsimp [D]
      field_simp

private theorem yNorm_neg_stability_aux (I : Set ℝ) (u : ℝ → Hsig)
    (w : ℝ → ℝ →ᵇ ℂ) : yNorm I (-u) (-w) = yNorm I u w := by
  unfold yNorm
  simp only [Pi.neg_apply, enorm_neg, eLpNorm_neg]

private theorem stability_interval_bound_aux {p L a b t₀ : ℝ} (hp3 : 3 ≤ p)
    (hp5 : p ≤ 5) (hL : 0 < L) {Cp Cd Cn Cy : ℝ} (_hCp : 0 < Cp) (_hCd : 0 < Cd)
    (_hCn : 0 < Cn) (hCy : 0 < Cy)
    (hprop : ∀ a b : ℝ, a ≤ b → b - a ≤ 2 → ∀ t₀ : ℝ, ∀ ψ : Hsig,
      ∃ w, IsYRep L (Set.Icc a b) (fun t ↦ prop L (t - t₀) ψ) w ∧
        yNorm (Set.Icc a b) (fun t ↦ prop L (t - t₀) ψ) w ≤ ENNReal.ofReal Cp * ‖ψ‖ₑ)
    (hduh : ∀ a b t₀ : ℝ, t₀ ∈ Set.Icc a b → b - a ≤ 2 → ∀ G : ℝ → Hsig,
      IntegrableOn G (Set.Icc a b) → ∃ w, IsYRep L (Set.Icc a b) (duhamel L t₀ G) w ∧
        yNorm (Set.Icc a b) (duhamel L t₀ G) w ≤
          ENNReal.ofReal Cd * ∫⁻ s in Set.Icc a b, ‖G s‖ₑ)
    (hsub : ∀ a b : ℝ, a ≤ b → ∀ (Λ : Set ℤ) (u v : ℝ → Hsig)
      (w z : ℝ → ℝ →ᵇ ℂ), IsYRep L (Set.Icc a b) u w → IsYRep L (Set.Icc a b) v z →
        ∫⁻ s in Set.Icc a b, ‖nonlinH p L Λ (w s) - nonlinH p L Λ (z s)‖ₑ ≤
          ENNReal.ofReal Cn * ENNReal.ofReal ((b - a) ^ theta p) *
            (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1) *
              yNorm (Set.Icc a b) (u - v) (w - z))
    {m : ℕ} {K : ℝ} {u v : ℝ → Hsig} {w z : ℝ → ℝ →ᵇ ℂ}
    (hab : a ≤ b) (hlen : b - a ≤ 2) (hK : 1 ≤ K)
    (ht₀ : t₀ ∈ Set.Icc a b)
    (hu : IsStrongSol p L Set.univ (Set.Icc a b) t₀ (u t₀) u w)
    (hv : IsStrongSol p L ↑(modes L (2 ^ m)) (Set.Icc a b) t₀ (v t₀) v z)
    (hYu : yNorm (Set.Icc a b) u w ≤ ENNReal.ofReal (Cy * K))
    (hYv : yNorm (Set.Icc a b) v z ≤ ENNReal.ofReal (Cy * K))
    (hsmall : ENNReal.ofReal Cd * ENNReal.ofReal Cn *
      ENNReal.ofReal ((b - a) ^ theta p) *
        (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1) ≤ 1 / 2) :
    yNorm (Set.Icc a b) (u - v) (w - z) ≤
      ENNReal.ofReal (2 * max Cp Cd) * (‖u t₀ - v t₀‖ₑ +
        ∫⁻ s in Set.Icc a b,
          ‖nonlinH p L Set.univ (w s) - nonlinH p L ↑(modes L (2 ^ m)) (w s)‖ₑ) := by
  classical
  let μ := volume.restrict (Set.Icc a b)
  let F := fun s ↦ nonlinH p L Set.univ (w s)
  let G := fun s ↦ nonlinH p L ↑(modes L (2 ^ m)) (z s)
  let Fz := fun s ↦ nonlinH p L ↑(modes L (2 ^ m)) (w s)
  let δ := ‖u t₀ - v t₀‖ₑ
  let E := ∫⁻ s in Set.Icc a b, ‖F s - Fz s‖ₑ
  obtain ⟨Cf, _, hFbound⟩ := lintegral_nonlinH_le p hp3 hp5
  have hwu := hu.2.1 a b Set.Subset.rfl
  have hwv := hv.2.1 a b Set.Subset.rfl
  have hF : IntegrableOn F (Set.Icc a b) :=
    (hFbound L hL a b hab Set.univ u w hwu).1
  have hG : IntegrableOn G (Set.Icc a b) :=
    (hFbound L hL a b hab ↑(modes L (2 ^ m)) v z hwv).1
  have hFG : IntegrableOn (F - G) (Set.Icc a b) := hF.sub hG
  obtain ⟨wf, hwf, hwfb⟩ := hprop a b hab hlen t₀ (u t₀ - v t₀)
  obtain ⟨wd, hwd, hwdb⟩ := hduh a b t₀ ht₀ hlen (F - G) hFG
  have hduhSub := duhamel_sub L t₀ a b F G hF hG ht₀
  have heq : Set.EqOn (u - v)
      (fun t ↦ prop L (t - t₀) (u t₀ - v t₀) + duhamel L t₀ (F - G) t)
      (Set.Icc a b) := by
    intro t ht
    change u t - v t = prop L (t - t₀) (u t₀ - v t₀) + duhamel L t₀ (F - G) t
    rw [hu.2.2 t ht, hv.2.2 t ht]
    have hD := hduhSub t ht
    calc
      _ = (prop L (t - t₀) (u t₀) - prop L (t - t₀) (v t₀)) +
          (duhamel L t₀ F t - duhamel L t₀ G t) := by abel
      _ = _ := by rw [← (prop L (t - t₀)).map_sub, ← hD]
  have hdiffRep := hwu.sub hwv
  have hsumRep := hwf.add hwd
  have hrepEq := yNorm_eq_of_representatives_stability_aux hL hdiffRep hsumRep heq
  have hfreeDuh := yNorm_add_le hwf hwd
  have hsubFull := hsub a b hab ↑(modes L (2 ^ m)) u v w z hwu hwv
  have hAemeas : AEMeasurable
      (fun s ↦ ‖F s - Fz s‖ₑ) μ :=
    ((hwu.aestronglyMeasurable_nonlinH hp3 hL Set.univ).1.sub
      (hwu.aestronglyMeasurable_nonlinH hp3 hL ↑(modes L (2 ^ m))).1).enorm
  have htriangle (s : ℝ) : ‖F s - G s‖ₑ ≤ ‖F s - Fz s‖ₑ + ‖Fz s - G s‖ₑ := by
    calc
      _ = ‖(F s - Fz s) + (Fz s - G s)‖ₑ := by congr 1; abel
      _ ≤ _ := enorm_add_le _ _
  let Nbound := ENNReal.ofReal Cn * ENNReal.ofReal ((b - a) ^ theta p) *
    (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1) *
      yNorm (Set.Icc a b) (u - v) (w - z)
  have hsource : ∫⁻ s in Set.Icc a b, ‖F s - G s‖ₑ ≤ Nbound + E := by
    calc
      _ ≤ ∫⁻ s in Set.Icc a b, ‖F s - Fz s‖ₑ + ‖Fz s - G s‖ₑ :=
        lintegral_mono (fun s ↦ htriangle s)
      _ = _ := by rw [lintegral_add_left' hAemeas]
      _ ≤ _ := by
        simpa [E, μ, add_comm] using add_le_add le_rfl hsubFull
  have hbase : yNorm (Set.Icc a b) (u - v) (w - z) ≤
      ENNReal.ofReal Cp * δ + ENNReal.ofReal Cd * ∫⁻ s in Set.Icc a b, ‖F s - G s‖ₑ := by
    calc
      _ = yNorm (Set.Icc a b)
          (fun t ↦ prop L (t - t₀) (u t₀ - v t₀) + duhamel L t₀ (F - G) t)
          (wf + wd) := hrepEq
      _ ≤ _ := yNorm_add_le hwf hwd
      _ ≤ _ := add_le_add hwfb hwdb
  have hbound : yNorm (Set.Icc a b) (u - v) (w - z) ≤
      ENNReal.ofReal Cp * δ + ENNReal.ofReal Cd *
        (ENNReal.ofReal Cn * ENNReal.ofReal ((b - a) ^ theta p) *
          (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1) *
            yNorm (Set.Icc a b) (u - v) (w - z) + E) := by
    apply hbase.trans
    gcongr
  have hY : yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z ≤
      ENNReal.ofReal (2 * Cy * K) := by
    calc
      _ ≤ ENNReal.ofReal (Cy * K) + ENNReal.ofReal (Cy * K) := add_le_add hYu hYv
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  let A := ENNReal.ofReal Cd * ENNReal.ofReal Cn *
    ENNReal.ofReal ((b - a) ^ theta p) *
      (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z) ^ (p - 1)
  let B := ENNReal.ofReal Cp * δ + ENNReal.ofReal Cd * E
  have hineq : yNorm (Set.Icc a b) (u - v) (w - z) ≤
      A * yNorm (Set.Icc a b) (u - v) (w - z) + B := by
    calc
      _ ≤ ENNReal.ofReal Cp * δ + ENNReal.ofReal Cd * (Nbound + E) := hbound
      _ = A * yNorm (Set.Icc a b) (u - v) (w - z) + B := by
        dsimp [A, B, δ, E, Nbound]
        ring
  have hDfinite : yNorm (Set.Icc a b) (u - v) (w - z) < ⊤ := by
    have hneg := yNorm_add_le hwu (hwv.const_smul (-1))
    have hneg' : yNorm (Set.Icc a b) ((u - v)) (w - z) ≤
        yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) (-v) (-z) := by
      simpa only [neg_one_smul, sub_eq_add_neg] using hneg
    rw [yNorm_neg_stability_aux] at hneg'
    have hYuTop := hYu.trans_lt ENNReal.ofReal_lt_top
    have hYvTop := hYv.trans_lt ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hneg' (ENNReal.add_lt_top.mpr ⟨hYuTop, hYvTop⟩)
  have hhalfEq : yNorm (Set.Icc a b) (u - v) (w - z) / 2 +
      yNorm (Set.Icc a b) (u - v) (w - z) / 2 =
        yNorm (Set.Icc a b) (u - v) (w - z) := by
    calc
      _ = (yNorm (Set.Icc a b) (u - v) (w - z) / 2) * 2 := by
        rw [← two_mul, mul_comm]
      _ = _ := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  have hhalf : yNorm (Set.Icc a b) (u - v) (w - z) / 2 ≤ B := by
    have hsmallHalf : A * yNorm (Set.Icc a b) (u - v) (w - z) ≤
        yNorm (Set.Icc a b) (u - v) (w - z) / 2 := by
      have hA : A ≤ (1 / 2 : ℝ≥0∞) := by simpa only [A] using hsmall
      calc
        _ ≤ (1 / 2 : ℝ≥0∞) * yNorm (Set.Icc a b) (u - v) (w - z) :=
          mul_le_mul hA le_rfl (by positivity) (by positivity)
        _ = _ := by
          simpa only [div_eq_mul_inv, one_div, one_mul] using
            (mul_comm (2⁻¹ : ℝ≥0∞) (yNorm (Set.Icc a b) (u - v) (w - z)))
    have hineqHalf : yNorm (Set.Icc a b) (u - v) (w - z) / 2 +
        yNorm (Set.Icc a b) (u - v) (w - z) / 2 ≤
          yNorm (Set.Icc a b) (u - v) (w - z) / 2 + B := by
      calc
        _ = yNorm (Set.Icc a b) (u - v) (w - z) := hhalfEq
        _ ≤ A * yNorm (Set.Icc a b) (u - v) (w - z) + B := hineq
        _ ≤ _ := add_le_add hsmallHalf le_rfl
    exact ENNReal.le_of_add_le_add_left (by finiteness) hineqHalf
  have habs : yNorm (Set.Icc a b) (u - v) (w - z) ≤ 2 * B := by
    calc
      _ = _ := hhalfEq.symm
      _ ≤ B + B := add_le_add hhalf hhalf
      _ = _ := by rw [two_mul]
  have hfinalbound : yNorm (Set.Icc a b) (u - v) (w - z) ≤
      ENNReal.ofReal (2 * max Cp Cd) * (δ + E) := by
    calc
      _ ≤ 2 * B := habs
      _ ≤ ENNReal.ofReal (2 * max Cp Cd) * (δ + E) := by
        let M := max Cp Cd
        calc
          _ = 2 * (ENNReal.ofReal Cp * δ + ENNReal.ofReal Cd * E) := rfl
          _ ≤ 2 * (ENNReal.ofReal M * δ + ENNReal.ofReal M * E) := by
            have h1 : ENNReal.ofReal Cp ≤ ENNReal.ofReal M :=
              ENNReal.ofReal_le_ofReal (le_max_left Cp Cd)
            have h2 : ENNReal.ofReal Cd ≤ ENNReal.ofReal M :=
              ENNReal.ofReal_le_ofReal (le_max_right Cp Cd)
            gcongr
          _ = ENNReal.ofReal (2 * M) * (δ + E) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            simp only [ENNReal.ofReal_ofNat, mul_add]
            ring_nf
  calc
    _ ≤ _ := hfinalbound
    _ = _ := by rfl

/-- Lemma 5.7: stability of the full flow under Galerkin truncation. -/
theorem stability (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) (L : ℝ) (hL : 0 < L) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ K : ℝ, 1 ≤ K → ∀ (m : ℕ) (t₀ a b : ℝ),
      t₀ ∈ Set.Icc a b → Set.Icc a b ⊆ Set.Icc (t₀ - localTime c₀ (localExponent p) K)
        (t₀ + localTime c₀ (localExponent p) K) →
      ∀ (u v : ℝ → Hsig) (w w' : ℝ → ℝ →ᵇ ℂ),
        IsStrongSol p L Set.univ (Set.Icc a b) t₀ (u t₀) u w →
        IsStrongSol p L ↑(modes L (2 ^ m)) (Set.Icc a b) t₀ (v t₀) v w' →
        ‖u t₀‖ ≤ K → ‖v t₀‖ ≤ K →
        yNorm (Set.Icc a b) u w ≤ ENNReal.ofReal (C * K) ∧
          yNorm (Set.Icc a b) v w' ≤ ENNReal.ofReal (C * K) ∧
          yNorm (Set.Icc a b) (u - v) (w - w') ≤ ENNReal.ofReal C * (‖u t₀ - v t₀‖ₑ +
            ∫⁻ s in Set.Icc a b,
              ‖nonlinH p L Set.univ (w s) - nonlinH p L ↑(modes L (2 ^ m)) (w s)‖ₑ) := by
  obtain ⟨Cp, hCp, hprop⟩ := exists_isYRep_prop L hL
  obtain ⟨Cd, hCd, hduh⟩ := exists_isYRep_duhamel L hL
  obtain ⟨Cn, hCn, hsub⟩ := lintegral_nonlinH_sub_le p hp3 hp5
  obtain ⟨Cy, cLoc, hCy, hcLoc, hLocal⟩ := local_existence p hp3 hp5 L hL
  obtain ⟨cSmall, hcSmall, hsmallReal⟩ :=
    stability_smallness_aux hp3 hp5 hCd hCn hCy
  let C := Cy + 2 * max Cp Cd
  let c₀ := min cLoc cSmall
  have hC : 0 < C := by dsimp [C]; positivity
  have hc₀ : 0 < c₀ := by dsimp [c₀]; exact lt_min hcLoc hcSmall
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro K hK m t₀ a b ht₀ hI u v w w' hu hv huK hvK
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hab : a ≤ b := ht₀.1.trans ht₀.2
  have hlen : b - a ≤ 2 * localTime c₀ (localExponent p) K := by
    have ha := (hI ⟨le_rfl, hab⟩).1
    have hb := (hI ⟨hab, le_rfl⟩).2
    linarith
  have hmono (c d : ℝ) (hcd : c ≤ d) :
      localTime c (localExponent p) K ≤ localTime d (localExponent p) K := by
    unfold localTime
    apply min_le_min_left
    exact mul_le_mul_of_nonneg_right hcd (Real.rpow_nonneg hK0.le _)
  have hLocSmall := hmono c₀ cLoc (min_le_left _ _)
  have hSmallSmall := hmono c₀ cSmall (min_le_right _ _)
  have hlenLoc : b - a ≤ 2 * localTime cLoc (localExponent p) K := by
    exact hlen.trans (mul_le_mul_of_nonneg_left hLocSmall (by norm_num))
  have hlenSmall : b - a ≤ 2 * localTime cSmall (localExponent p) K := by
    exact hlen.trans (mul_le_mul_of_nonneg_left hSmallSmall (by norm_num))
  have hIlocal : Set.Icc a b ⊆ Set.Icc
      (t₀ - localTime cLoc (localExponent p) K)
      (t₀ + localTime cLoc (localExponent p) K) := by
    intro t ht
    have ht' := hI ht
    constructor <;> linarith [ht'.1, ht'.2, hLocSmall]
  have hYu : yNorm (Set.Icc a b) u w ≤ ENNReal.ofReal (Cy * K) :=
    (hLocal Set.univ K hK t₀ (u t₀) huK a b ht₀ hIlocal).2 u w hu
  have hYv : yNorm (Set.Icc a b) v w' ≤ ENNReal.ofReal (Cy * K) :=
    (hLocal ↑(modes L (2 ^ m)) K hK t₀ (v t₀) hvK a b ht₀ hIlocal).2 v w' hv
  have hY : yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v w' ≤
      ENNReal.ofReal (2 * Cy * K) := by
    calc
      _ ≤ ENNReal.ofReal (Cy * K) + ENNReal.ofReal (Cy * K) := add_le_add hYu hYv
      _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
  have hsmallEnBase : ENNReal.ofReal Cd * ENNReal.ofReal Cn *
      ENNReal.ofReal ((b - a) ^ theta p) * ENNReal.ofReal (2 * Cy * K) ^ (p - 1) ≤
        1 / 2 := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by linarith : 0 ≤ p - 1)]
    rw [← ENNReal.ofReal_mul hCd.le, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact (ENNReal.ofReal_le_ofReal
      (hsmallReal K hK (b - a) (sub_nonneg.mpr hab) hlenSmall)).trans (by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]
        norm_num)
  have hsmallEn : ENNReal.ofReal Cd * ENNReal.ofReal Cn *
      ENNReal.ofReal ((b - a) ^ theta p) *
        (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v w') ^ (p - 1) ≤ 1 / 2 := by
    have hpow : (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v w') ^ (p - 1) ≤
        ENNReal.ofReal (2 * Cy * K) ^ (p - 1) :=
      ENNReal.rpow_le_rpow hY (by linarith : 0 ≤ p - 1)
    calc
      _ ≤ ENNReal.ofReal Cd * ENNReal.ofReal Cn *
          ENNReal.ofReal ((b - a) ^ theta p) * ENNReal.ofReal (2 * Cy * K) ^ (p - 1) :=
        mul_le_mul' le_rfl hpow
      _ ≤ _ := hsmallEnBase
  have hCbound : Cy ≤ C := by dsimp [C]; exact le_add_of_nonneg_right (by positivity)
  have hCdiff : 2 * max Cp Cd ≤ C := by dsimp [C]; exact le_add_of_nonneg_left (by positivity)
  have huBound : yNorm (Set.Icc a b) u w ≤ ENNReal.ofReal (C * K) := by
    apply le_trans hYu
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right hCbound hK0.le
  have hvBound : yNorm (Set.Icc a b) v w' ≤ ENNReal.ofReal (C * K) := by
    apply le_trans hYv
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right hCbound hK0.le
  have hlen2 : b - a ≤ 2 := by
    have hm := min_le_left (1 : ℝ) (c₀ * K ^ (-localExponent p))
    change b - a ≤ 2 * min 1 _ at hlen
    change min 1 _ ≤ 1 at hm
    linarith
  have hsub' := fun a b hab Λ u v w z hu hv ↦ hsub L hL a b hab Λ u v w z hu hv
  have hdiff := stability_interval_bound_aux hp3 hp5 hL hCp hCd hCn hCy
    hprop hduh hsub' hab hlen2 hK ht₀ hu hv hYu hYv hsmallEn
  have hdiffBound : yNorm (Set.Icc a b) (u - v) (w - w') ≤
      ENNReal.ofReal C * (‖u t₀ - v t₀‖ₑ +
        ∫⁻ s in Set.Icc a b,
          ‖nonlinH p L Set.univ (w s) -
            nonlinH p L ↑(modes L (2 ^ m)) (w s)‖ₑ) := by
    exact hdiff.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hCdiff) le_rfl)
  exact ⟨huBound, hvBound, hdiffBound⟩

end InfiniteVolume.Periodic

end
