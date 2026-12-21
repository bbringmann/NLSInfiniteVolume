module

public import InfiniteVolume.Gibbs.Basic
public import InfiniteVolume.Measure.Observables
import InfiniteVolume.Convex.BrascampLieb
import InfiniteVolume.GFF.Basic
import InfiniteVolume.Frozen.GFF.Characterization
import InfiniteVolume.Probability.GaussianMoments
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Field comparison

Brascamp–Lieb comparison along the frozen dyadic partial sums of the Gaussian free field.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace InfiniteVolume

private noncomputable def fieldBlockMap (L : ℝ) (M : ℕ) :
    (Finset.Icc (-(M : ℤ)) (M : ℤ) → ℂ) →ₗ[ℝ] C(ℝ, ℂ) where
  toFun z := ∑ k, z k • gffPartialSum L (Pi.single (k : ℤ) 1) M
  map_add' z w := by
    ext x
    simp [ContinuousMap.sum_apply, ContinuousMap.smul_apply, add_mul,
      Finset.sum_add_distrib, smul_eq_mul]
  map_smul' r z := by
    simp only [Pi.smul_apply, smul_assoc, Finset.smul_sum, RingHom.id_apply]

private theorem fieldBlockMap_apply (L : ℝ) (M : ℕ)
    (z : Finset.Icc (-(M : ℤ)) (M : ℤ) → ℂ) (x : ℝ) :
    fieldBlockMap L M z x = ∑ k : Finset.Icc (-(M : ℤ)) (M : ℤ), gffCoeff L x k * z k := by
  classical
  simp only [fieldBlockMap, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply, gffPartialSum_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single (k : ℤ)]
  · simp [smul_eq_mul, mul_comm]
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp only [k.property, not_true_eq_false, IsEmpty.forall_iff]

private theorem fieldBlockMap_restrict (L : ℝ) (M : ℕ) (g : ℤ → ℂ) :
    fieldBlockMap L M ((Finset.Icc (-(M : ℤ)) (M : ℤ)).restrict g) =
      gffPartialSum L g M := by
  ext x
  rw [fieldBlockMap_apply, gffPartialSum_apply_eq_sum]
  exact Finset.sum_coe_sort _ (fun k : ℤ ↦ gffCoeff L x k * g k)

private theorem continuous_fieldBlockMap (L : ℝ) (M : ℕ) :
    Continuous (fieldBlockMap L M) := by
  classical
  change Continuous (fun z : Finset.Icc (-(M : ℤ)) (M : ℤ) → ℂ ↦
    ∑ k, z k • gffPartialSum L (Pi.single (k : ℤ) 1) M)
  fun_prop

private theorem periodic_fieldBlockMap (L : ℝ) (hL : 0 < L) (M : ℕ)
    (z : Finset.Icc (-(M : ℤ)) (M : ℤ) → ℂ) :
    Function.Periodic (⇑(fieldBlockMap L M z)) (2 * Real.pi * L) := by
  intro x
  simp only [fieldBlockMap, LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousMap.sum_apply, ContinuousMap.smul_apply]
  congr 1
  funext k
  rw [periodic_gffPartialSum L hL]

private theorem fieldBlockMap_eq_partialSum (L : ℝ) (M : ℕ)
    (z : Finset.Icc (-(M : ℤ)) (M : ℤ) → ℂ) :
    ∃ g : ℤ → ℂ, fieldBlockMap L M z = gffPartialSum L g M ∧
      ∀ k : Finset.Icc (-(M : ℤ)) (M : ℤ), g k = z k := by
  classical
  let g : ℤ → ℂ := fun k ↦ if h : k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ) then z ⟨k, h⟩ else 0
  have hg (k : Finset.Icc (-(M : ℤ)) (M : ℤ)) : g k = z k := dite_eq_left k.property
  refine ⟨g, ?_, hg⟩
  rw [← fieldBlockMap_restrict]
  congr 1
  funext k
  exact (hg k).symm

private theorem continuous_gffPartialSum_coefficients (L : ℝ) (M : ℕ) :
    Continuous (fun g : ℤ → ℂ ↦ gffPartialSum L g M) := by
  have hr : Continuous ((Finset.Icc (-(M : ℤ)) (M : ℤ)).restrict (π := fun _ : ℤ ↦ ℂ)) :=
    continuous_pi fun k ↦ continuous_apply (k : ℤ)
  simpa only [Function.comp_def, fieldBlockMap_restrict] using
    (continuous_fieldBlockMap L M).comp hr

private theorem finite_field_comparison (L : ℝ) (hL : 0 < L)
    (W : C(ℝ, ℂ) → ℝ) (hWc : Continuous W)
    (hWconv : ConvexOn ℝ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)} W)
    (hWe : ∀ φ, W (-φ) = W φ) (ℓ : C(ℝ, ℂ) → ℂ)
    (c : ℤ → ℂ)
    (hℓ : ∀ (M : ℕ) (g : ℤ → ℂ),
      ℓ (gffPartialSum L g M) = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * g k)
    (v : ℝ) (hv : ∀ M : ℕ, ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖c k‖ ^ 2 ≤ v)
    (Ψ : ℝ → ℝ≥0∞) (hΨc : Continuous Ψ) (hΨ : MonotoneOn Ψ (Set.Ici 0)) (M : ℕ) :
    ∫⁻ g, Ψ ‖ℓ (gffPartialSum L g M)‖ *
        ENNReal.ofReal (Real.exp (-W (gffPartialSum L g M)))
        ∂(Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian) ≤
      2 * (∫⁻ g, ENNReal.ofReal (Real.exp (-W (gffPartialSum L g M)))
        ∂(Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian)) *
        ∫⁻ s, Ψ (Real.sqrt (2 * v) * |s|) ∂gaussianReal 0 1 := by
  classical
  let B := Finset.Icc (-(M : ℤ)) (M : ℤ)
  let S := fieldBlockMap L M
  have ho (z : B → ℂ) : ℓ (S z) = ∑ k : B, c k * z k := by
    obtain ⟨g, hg, hgz⟩ := fieldBlockMap_eq_partialSum L M z
    rw [hg, hℓ, ← Finset.sum_coe_sort]
    simp only [hgz]
    rfl
  have hconv : ConvexOn ℝ Set.univ (fun z ↦ W (S z)) := by
    refine ⟨convex_univ, ?_⟩
    intro z _ w _ a b ha hb hab
    dsimp only [S]
    rw [map_add, map_smul, map_smul]
    exact hWconv.2 (periodic_fieldBlockMap L hL M z)
      (periodic_fieldBlockMap L hL M w) ha hb hab
  have he (z) : W (S (-z)) = W (S z) := by rw [map_neg, hWe]
  have hvar : ∑ k : B, ‖c k‖ ^ 2 ≤ v := by
    rw [Finset.sum_coe_sort B (fun k : ℤ ↦ ‖c k‖ ^ 2)]
    exact hv M
  have hfin := lintegral_comparison_even_convex_complex (fun z ↦ W (S z))
    hconv he (fun k : B ↦ c k) v hvar Ψ hΨc.measurable hΨ
  have hw : Measurable (fun z ↦ ENNReal.ofReal (Real.exp (-W (S z)))) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (hWc.comp (continuous_fieldBlockMap L M)).neg)).measurable
  have hf : Measurable (fun z : B → ℂ ↦ Ψ ‖∑ k : B, c k * z k‖ *
      ENNReal.ofReal (Real.exp (-W (S z)))) := by fun_prop
  have hr : Measurable (B.restrict (π := fun _ : ℤ ↦ ℂ)) :=
    B.measurable_restrict
  rw [← Measure.infinitePi_map_restrict (μ := fun _ : ℤ ↦ stdComplexGaussian) (I := B),
    lintegral_map hf hr, lintegral_map hw hr] at hfin
  simpa only [← ho, S, B, fieldBlockMap_restrict] using hfin

private theorem measurableSet_field_periodic (T : ℝ) :
    MeasurableSet {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) T} := by
  have hc : IsClosed {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) T} := by
    simpa only [Function.Periodic, Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ ↦
        isClosed_eq (continuous_eval_const (x + T)) (continuous_eval_const x))
  exact hc.measurableSet

private theorem aemeasurable_field_observable (L : ℝ) (hL : 0 < L)
    (ℓ : C(ℝ, ℂ) → ℂ)
    (hc : ContinuousOn ℓ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)}) :
    AEMeasurable ℓ (gff L) := by
  have hm := hc.aemeasurable (μ := gff L) (measurableSet_field_periodic (2 * Real.pi * L))
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_periodic_gff L hL)] at hm

private theorem field_potential_lower_bound (L : ℝ) (W : C(ℝ, ℂ) → ℝ)
    (hc : ConvexOn ℝ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)} W)
    (he : ∀ φ, W (-φ) = W φ) (φ : C(ℝ, ℂ))
    (hφ : Function.Periodic (⇑φ) (2 * Real.pi * L)) : W 0 ≤ W φ := by
  have hn : Function.Periodic (⇑(-φ)) (2 * Real.pi * L) := by
    intro x
    simp only [ContinuousMap.neg_apply, hφ x]
  have h := hc.2 hφ hn (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  rw [smul_neg, add_neg_cancel, he, smul_eq_mul] at h
  linarith only [h]

/-- Field-level Brascamp–Lieb comparison along the frozen dyadic partial sums. -/
theorem lintegral_gff_comparison (L : ℝ) (hL : 0 < L) (W : C(ℝ, ℂ) → ℝ) (hWc : Continuous W)
    (hWconv : ConvexOn ℝ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)} W)
    (hWe : ∀ φ, W (-φ) = W φ) (ℓ : C(ℝ, ℂ) → ℂ)
    (hℓc : ContinuousOn ℓ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)})
    (c : ℤ → ℂ)
    (hℓ : ∀ (M : ℕ) (g : ℤ → ℂ),
      ℓ (gffPartialSum L g M) = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * g k)
    (v : ℝ) (hv : ∀ M : ℕ, ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖c k‖ ^ 2 ≤ v)
    (Ψ : ℝ → ℝ≥0∞) (hΨc : Continuous Ψ) (hΨ : MonotoneOn Ψ (Set.Ici 0)) :
    ∫⁻ φ, Ψ ‖ℓ φ‖ * ENNReal.ofReal (Real.exp (-W φ)) ∂gff L ≤
      2 * (∫⁻ φ, ENNReal.ofReal (Real.exp (-W φ)) ∂gff L) *
        ∫⁻ s, Ψ (Real.sqrt (2 * v) * |s|) ∂gaussianReal 0 1 := by
  classical
  let P := Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian
  let w : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦ ENNReal.ofReal (Real.exp (-W φ))
  have hwc : Continuous w := ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hWc.neg)
  have hw0 (φ) : w φ ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hwt (φ) : w φ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hobs : AEMeasurable (fun φ ↦ Ψ ‖ℓ φ‖) (gff L) :=
    hΨc.measurable.comp_aemeasurable (aemeasurable_field_observable L hL ℓ hℓc).norm
  let := isProbabilityMeasure_gff L hL
  have hZ0 : (∫⁻ φ, w φ ∂gff L) ≠ 0 := by
    intro hz
    obtain ⟨φ, hφ⟩ := ((lintegral_eq_zero_iff hwc.measurable).mp hz).exists
    exact hw0 φ hφ
  obtain ⟨F, hF, hlim, hmap⟩ := (gff_characterization.{0} L hL).1
  have hFper : ∀ᵐ g ∂P, Function.Periodic (⇑(F g)) (2 * Real.pi * L) := by
    apply ae_of_ae_map (p := fun φ : C(ℝ, ℂ) ↦ Function.Periodic (⇑φ) (2 * Real.pi * L)) hF
    rw [hmap]
    exact ae_periodic_gff L hL
  have hwmap : (∫⁻ g, w (F g) ∂P) = ∫⁻ φ, w φ ∂gff L := by
    rw [← hmap, lintegral_map' hwc.measurable.aemeasurable hF]
  have hfmap : (∫⁻ g, Ψ ‖ℓ (F g)‖ * w (F g) ∂P) =
      ∫⁻ φ, Ψ ‖ℓ φ‖ * w φ ∂gff L := by
    rw [← hmap] at hobs ⊢
    exact (lintegral_map' (hobs.mul hwc.measurable.aemeasurable) hF).symm
  have hsm (M : ℕ) : Continuous (fun g : ℤ → ℂ ↦ gffPartialSum L g M) :=
    continuous_gffPartialSum_coefficients L M
  have hom (M : ℕ) : Measurable (fun g : ℤ → ℂ ↦ Ψ ‖ℓ (gffPartialSum L g M)‖) := by
    simp_rw [hℓ]
    fun_prop
  have hwm (M : ℕ) : Measurable (fun g : ℤ → ℂ ↦ w (gffPartialSum L g M)) :=
    (hwc.comp (hsm M)).measurable
  have hbound (M : ℕ) : ∀ g : ℤ → ℂ, w (gffPartialSum L g M) ≤ w 0 := by
    intro g
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (field_potential_lower_bound L W hWconv hWe _
      (periodic_gffPartialSum L hL g M))
  have hwlim : ∀ᵐ g ∂P, Tendsto (fun m : ℕ ↦ w (gffPartialSum L g (2 ^ m)))
      atTop (𝓝 (w (F g))) := hlim.mono fun g hg ↦ hwc.continuousAt.tendsto.comp hg
  have hZlim : Tendsto (fun m : ℕ ↦ ∫⁻ g, w (gffPartialSum L g (2 ^ m)) ∂P)
      atTop (𝓝 (∫⁻ φ, w φ ∂gff L)) := by
    rw [← hwmap]
    apply tendsto_lintegral_of_dominated_convergence (fun _ ↦ w 0) (fun m ↦ hwm (2 ^ m))
    · intro m
      exact Eventually.of_forall (hbound (2 ^ m))
    · simpa only [lintegral_const, measure_univ, mul_one] using hwt (0 : C(ℝ, ℂ))
    · exact hwlim
  have hflim : ∀ᵐ g ∂P, Tendsto
      (fun m : ℕ ↦ Ψ ‖ℓ (gffPartialSum L g (2 ^ m))‖ * w (gffPartialSum L g (2 ^ m)))
      atTop (𝓝 (Ψ ‖ℓ (F g)‖ * w (F g))) := by
    filter_upwards [hlim, hFper, hwlim] with g hg hper hwg
    have holim : Tendsto (fun m : ℕ ↦ ℓ (gffPartialSum L g (2 ^ m))) atTop (𝓝 (ℓ (F g))) :=
      (hℓc (F g) hper).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨hg, Eventually.of_forall fun m ↦ periodic_gffPartialSum L hL g (2 ^ m)⟩)
    exact ENNReal.Tendsto.mul (hΨc.continuousAt.tendsto.comp holim.norm)
      (Or.inr (hwt _)) hwg (Or.inl (hw0 _))
  have hfatou : (∫⁻ φ, Ψ ‖ℓ φ‖ * w φ ∂gff L) ≤
      liminf (fun m : ℕ ↦ ∫⁻ g, Ψ ‖ℓ (gffPartialSum L g (2 ^ m))‖ *
        w (gffPartialSum L g (2 ^ m)) ∂P) atTop := by
    rw [← hfmap]
    calc
      _ = ∫⁻ g, liminf (fun m : ℕ ↦ Ψ ‖ℓ (gffPartialSum L g (2 ^ m))‖ *
          w (gffPartialSum L g (2 ^ m))) atTop ∂P :=
        lintegral_congr_ae (hflim.mono fun _ hg ↦ hg.liminf_eq.symm)
      _ ≤ _ := lintegral_liminf_le fun m ↦ (hom (2 ^ m)).mul (hwm (2 ^ m))
  have hr := ENNReal.Tendsto.mul_const
    (ENNReal.Tendsto.const_mul (a := 2) hZlim (Or.inr (by norm_num)))
    (b := ∫⁻ s, Ψ (Real.sqrt (2 * v) * |s|) ∂gaussianReal 0 1)
    (Or.inl (mul_ne_zero (by norm_num) hZ0))
  exact hfatou.trans ((liminf_le_liminf (Eventually.of_forall fun m ↦
    finite_field_comparison L hL W hWc hWconv hWe ℓ c hℓ v hv Ψ hΨc hΨ (2 ^ m))).trans_eq
      hr.liminf_eq)

/-- The normalized field comparison for the Gibbs potential. -/
theorem lintegral_gibbs_comparison (p L : ℝ) (hp : 1 < p) (hL : 0 < L) (ℓ : C(ℝ, ℂ) → ℂ)
    (hℓc : ContinuousOn ℓ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)})
    (c : ℤ → ℂ)
    (hℓ : ∀ (M : ℕ) (g : ℤ → ℂ),
      ℓ (gffPartialSum L g M) = ∑ k ∈ Finset.Icc (-(M : ℤ)) M, c k * g k)
    (v : ℝ) (hv : ∀ M : ℕ, ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖c k‖ ^ 2 ≤ v)
    (Ψ : ℝ → ℝ≥0∞) (hΨc : Continuous Ψ) (hΨ : MonotoneOn Ψ (Set.Ici 0)) :
    ∫⁻ φ, Ψ ‖ℓ φ‖ ∂gibbs p L ≤ 2 * ∫⁻ s, Ψ (Real.sqrt (2 * v) * |s|) ∂gaussianReal 0 1 := by
  have he (φ : C(ℝ, ℂ)) : gibbsPotential p L (-φ) = gibbsPotential p L φ := by
    simp only [gibbsPotential, ContinuousMap.neg_apply, norm_neg]
  have hcomp := lintegral_gff_comparison L hL (gibbsPotential p L)
    (continuous_gibbsPotential p L hp) (convexOn_gibbsPotential p L hp hL) he
    ℓ hℓc c hℓ v hv Ψ hΨc hΨ
  obtain ⟨hprob, Z, hZpos, _, _, hden⟩ := gibbs_characterization p L hp hL
  let := hprob
  let w : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦ ENNReal.ofReal (Real.exp (-gibbsPotential p L φ))
  let a : ℝ≥0∞ := ENNReal.ofReal Z⁻¹
  have hw : Measurable w :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_gibbsPotential p L hp).neg)).measurable
  have hd (φ : C(ℝ, ℂ)) : ENNReal.ofReal (Z⁻¹ * Real.exp (-gibbsPotential p L φ)) =
      a * w φ := ENNReal.ofReal_mul (inv_nonneg.mpr hZpos.le)
  have hnorm : a * (∫⁻ φ, w φ ∂gff L) = 1 := by
    calc
      _ = ∫⁻ φ, a * w φ ∂gff L := (lintegral_const_mul a hw).symm
      _ = gibbs p L Set.univ := by
        rw [hden, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        simp_rw [hd]
      _ = 1 := measure_univ
  have ho : AEMeasurable (fun φ ↦ Ψ ‖ℓ φ‖) (gff L) :=
    hΨc.measurable.comp_aemeasurable (aemeasurable_field_observable L hL ℓ hℓc).norm
  have hleft : (∫⁻ φ, Ψ ‖ℓ φ‖ ∂gibbs p L) =
      a * (∫⁻ φ, Ψ ‖ℓ φ‖ * w φ ∂gff L) := by
    rw [hden, lintegral_withDensity_eq_lintegral_mul₀]
    · calc
        _ = ∫⁻ φ, a * (Ψ ‖ℓ φ‖ * w φ) ∂gff L := by
          apply lintegral_congr
          intro φ
          dsimp only [Pi.mul_apply]
          rw [hd]
          ac_rfl
        _ = _ := lintegral_const_mul'' a (ho.mul hw.aemeasurable)
    · have hm : Measurable (fun φ ↦ a * w φ) := measurable_const.mul hw
      simpa only [hd] using hm.aemeasurable
    · exact ho
  rw [hleft]
  calc
    _ ≤ a * (2 * (∫⁻ φ, w φ ∂gff L) *
        ∫⁻ s, Ψ (Real.sqrt (2 * v) * |s|) ∂gaussianReal 0 1) :=
      mul_le_mul_of_nonneg_left hcomp (show 0 ≤ a from bot_le)
    _ = 2 * ∫⁻ s, Ψ (Real.sqrt (2 * v) * |s|) ∂gaussianReal 0 1 := by
      rw [← mul_assoc a, mul_left_comm a 2, hnorm, mul_one]

/-- The second moment of a Littlewood–Paley block under the Gaussian free field. -/
theorem lintegral_norm_sq_lpBlock_gff_le :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ j : ℕ, ∀ x : ℝ,
      ∫⁻ φ, ‖lpBlock j φ x‖ₑ ^ 2 ∂gff L ≤ ENNReal.ofReal (C * ((2 : ℝ) ^ j)⁻¹) := by
  obtain ⟨C, hC, hcoeff⟩ := sum_norm_lpBlockCoeff_sq_le
  let I : ℝ≥0∞ := ∫⁻ s : ℝ, ENNReal.ofReal (s ^ 2) ∂gaussianReal 0 1
  have hIfin : I ≠ ⊤ := by
    have h := lintegral_rpow_abs_gaussianReal_lt_top (q := 2) (by norm_num)
    simpa only [Real.rpow_two, sq_abs] using h.ne
  refine ⟨4 * C * (I.toReal + 1), by positivity, ?_⟩
  intro L hL j x
  have hLpos : 0 < L := lt_of_lt_of_le (by norm_num) hL
  let v : ℝ := C * ((2 : ℝ) ^ j)⁻¹
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hΨc : Continuous (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) :=
    ENNReal.continuous_ofReal.comp (continuous_id.pow 2)
  have hΨ : MonotoneOn (fun r : ℝ ↦ ENNReal.ofReal (r ^ 2)) (Set.Ici 0) := by
    intro a ha b hb hab
    exact ENNReal.ofReal_le_ofReal ((sq_le_sq₀ ha hb).mpr hab)
  have hcomp := lintegral_gff_comparison L hLpos (fun _ ↦ 0) continuous_const
    ⟨(convexOn_gibbsPotential 2 L (by norm_num) hLpos).1,
      by intro a ha b hb r s hr hs hrs; simp only [smul_zero, add_zero, le_refl]⟩
    (fun _ ↦ rfl) (fun φ ↦ lpBlock j φ x)
    (continuousOn_lpBlock_apply j x (2 * Real.pi * L) (by positivity))
    (fun k ↦ (lpBlockSymbol j ((k : ℝ) / L) : ℂ) * gffCoeff L x k)
    (fun M g ↦ lpBlock_gffPartialSum L hLpos j g M x) v (hcoeff L hL j x)
    (fun r ↦ ENNReal.ofReal (r ^ 2)) hΨc hΨ
  let := isProbabilityMeasure_gff L hLpos
  simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one, lintegral_const,
    measure_univ, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] at hcomp
  have hscale : (∫⁻ s : ℝ, ENNReal.ofReal ((Real.sqrt (2 * v) * |s|) ^ 2)
      ∂gaussianReal 0 1) = ENNReal.ofReal (2 * v) * I := by
    simp_rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 * v by positivity), sq_abs,
      ENNReal.ofReal_mul (show 0 ≤ 2 * v by positivity)]
    exact lintegral_const_mul _ hΨc.measurable
  rw [hscale, ← ENNReal.ofReal_toReal hIfin] at hcomp
  have halg : (2 : ℝ≥0∞) * (ENNReal.ofReal (2 * v) * ENNReal.ofReal I.toReal) =
      ENNReal.ofReal (4 * v * I.toReal) := by
    rw [← ENNReal.ofReal_mul (show 0 ≤ 2 * v by positivity)]
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal (2 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    ring
  rw [halg] at hcomp
  apply hcomp.trans (ENNReal.ofReal_le_ofReal ?_)
  dsimp only [v]
  have hI : I.toReal ≤ I.toReal + 1 := le_add_of_nonneg_right (by norm_num)
  calc
    4 * (C * ((2 : ℝ) ^ j)⁻¹) * I.toReal ≤
        4 * (C * ((2 : ℝ) ^ j)⁻¹) * (I.toReal + 1) :=
      mul_le_mul_of_nonneg_left hI (by positivity)
    _ = _ := by ring

end InfiniteVolume
