module

public import InfiniteVolume.Periodic.Fourier
public import InfiniteVolume.Periodic.Galerkin
public import InfiniteVolume.Frozen.Defs.Gff
public import InfiniteVolume.Frozen.Defs.GibbsPotential
import InfiniteVolume.ODE.FlowInvariance
import InfiniteVolume.Probability.ComplexGaussian
import InfiniteVolume.Periodic.FreeField
import InfiniteVolume.Gibbs.Basic
import InfiniteVolume.GFF.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Finite-dimensional periodic Gibbs measures

Gaussian coordinate densities and conservation laws give invariance under the Galerkin flow.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `𝒵_N = ∫ e^{-V(P_N φ)} dg_L` (Lemma 6.2). -/
noncomputable def galZ (p L N : ℝ) : ℝ :=
  ∫ φ, Real.exp (-gibbsPotential p L (proj L N φ)) ∂gff L

/-- `ν_N = 𝒵_N⁻¹ e^{-V} γ_N`, `γ_N = (P_N)_* g_L` (Lemma 6.2), on `E_N` in coordinates. -/
noncomputable def galGibbs (p L N : ℝ) : Measure (GalSpace L N) :=
  ((gff L).map fun φ ↦ toGal L N (coeffVec L φ)).withDensity fun a ↦
    ENNReal.ofReal ((galZ p L N)⁻¹ * Real.exp (-gibbsPotential p L (ofGalB L N a).toContinuousMap))

private theorem differentiable_galMass_aux (L N : ℝ) : Differentiable ℝ (galMass L N) := by
  unfold galMass
  exact Differentiable.fun_sum (u := Finset.univ) (A := fun k (a : GalSpace L N) ↦ ‖a k‖ ^ 2)
      (fun k _ ↦ Differentiable.norm_sq ℂ
        (show Differentiable ℝ (fun a : GalSpace L N ↦ a k) from differentiable_apply k))

private theorem compact_galMass_aux (L N R : ℝ) : IsCompact {a | galMass L N a ≤ R} := by
  apply Metric.isCompact_of_isClosed_isBounded
  · exact isClosed_le (differentiable_galMass_aux L N).continuous continuous_const
  · apply isBounded_iff_forall_norm_le.mpr
    refine ⟨Real.sqrt (max R 0), fun a ha ↦ ?_⟩
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro k
    apply (Real.le_sqrt (norm_nonneg _) (le_max_right R 0)).mpr
    have hs : ‖a k‖ ^ 2 ≤ galMass L N a :=
      Finset.single_le_sum (f := fun j ↦ ‖a j‖ ^ 2)
        (fun j _ ↦ sq_nonneg _) (Finset.mem_univ k)
    exact (hs.trans ha).trans (le_max_left R 0)

private theorem mass_directional_zero_aux (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L)
    (N : ℝ) (a : GalSpace L N) :
    fderiv ℝ (galMass L N) a (galField p L N a) = 0 := by
  have h := ((differentiable_galMass_aux L N) (galFlow p L N 0 a)).hasFDerivAt.comp_hasDerivAt 0
    ((galFlow_spec p hp L hL N a).2 0)
  rw [(galFlow_spec p hp L hL N a).1] at h
  have he : (fun s ↦ galMass L N (galFlow p L N s a)) = fun _ ↦ galMass L N a :=
    funext fun s ↦ (galHam_galFlow p hp L hL N s a).2
  change HasDerivAt (fun s ↦ galMass L N (galFlow p L N s a)) _ _ at h
  rw [he] at h
  exact h.unique (hasDerivAt_const _ _)

/-- Densities depending on the conserved Hamiltonian and mass are invariant. -/
theorem map_withDensity_galFlow (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N t : ℝ)
    (h : ℝ → ℝ → ℝ≥0∞) (hh : Measurable (Function.uncurry h)) :
    (volume.withDensity fun a ↦ h (galHam p L N a) (galMass L N a)).map (galFlow p L N t) =
      volume.withDensity fun a ↦ h (galHam p L N a) (galMass L N a) := by
  apply map_withDensity_odeFlow volume (galField p L N) (contDiff_galField p hp L hL N)
    (galMass L N) (differentiable_galMass_aux L N) (mass_directional_zero_aux p hp L hL N)
    (compact_galMass_aux L N) (trace_fderiv_galField p hp L hL N) t
  · exact hh.comp (((fderiv_galHam p hp L hL N).1.continuous).prodMk
      (differentiable_galMass_aux L N).continuous).measurable
  · intro a
    change h (galHam p L N (galFlow p L N t a)) (galMass L N (galFlow p L N t a)) = _
    rw [(galHam_galFlow p hp L hL N t a).1, (galHam_galFlow p hp L hL N t a).2]

private theorem map_density_equiv_aux {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (e : α ≃ᵐ β) (f : α → ℝ≥0∞) (hf : Measurable f) :
    (μ.withDensity f).map e = (μ.map e).withDensity (fun y ↦ f (e.symm y)) := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, setLIntegral_map (μ := μ) (f := fun y ↦ f (e.symm y)) hs
      (hf.comp e.symm.measurable) e.measurable]
  simp only [e.symm_apply_apply]

private theorem scaled_gaussian_density_aux (r : ℝ) (hr : 0 < r) :
    stdComplexGaussian.map (fun z : ℂ ↦ z / (r : ℂ)) =
      volume.withDensity (fun z : ℂ ↦ ENNReal.ofReal
        (r ^ 2 / (2 * Real.pi) * Real.exp (-(r ^ 2 * ‖z‖ ^ 2 / 2)))) := by
  let e : ℂ ≃ᵐ ℂ :=
    { toEquiv :=
        { toFun := fun z ↦ r⁻¹ • z
          invFun := fun z ↦ r • z
          left_inv := fun z ↦ by
            change r • (r⁻¹ • z) = z
            rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
          right_inv := fun z ↦ by
            change r⁻¹ • (r • z) = z
            rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] }
      measurable_toFun := (continuous_const.smul continuous_id).measurable
      measurable_invFun := (continuous_const.smul continuous_id).measurable }
  have he : (fun z : ℂ ↦ z / (r : ℂ)) = e := by
    funext z
    change z / (r : ℂ) = r⁻¹ • z
    rw [Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]
  have hv : (volume : Measure ℂ).map e = ENNReal.ofReal (r ^ 2) • volume := by
    have h := Measure.map_addHaar_smul (volume : Measure ℂ) (inv_ne_zero hr.ne')
    convert h using 1
    simp only [Complex.finrank_real_complex, inv_pow, inv_inv,
      abs_of_nonneg (sq_nonneg r)]
  rw [he, stdComplexGaussian_eq_withDensity, map_density_equiv_aux _ e _ (by fun_prop), hv,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  change ENNReal.ofReal (r ^ 2) * ENNReal.ofReal
    ((2 * Real.pi)⁻¹ * Real.exp (-(‖r • z‖ ^ 2 / 2))) = _
  rw [← ENNReal.ofReal_mul (sq_nonneg r), norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
  congr 1
  ring

private theorem pi_density_aux {ι : Type*} [Fintype ι] (ν : ι → Measure ℂ)
    [∀ i, IsProbabilityMeasure (ν i)] (f : ι → ℂ → ℝ) (hf : ∀ i, Measurable (f i))
    (hn : ∀ i z, 0 ≤ f i z)
    (hd : ∀ i, ν i = volume.withDensity (fun z ↦ ENNReal.ofReal (f i z))) :
    Measure.pi ν = (Measure.pi fun _ : ι ↦ (volume : Measure ℂ)).withDensity
      (fun a ↦ ENNReal.ofReal (∏ i, f i (a i))) := by
  classical
  have hi : ∀ i, Integrable (f i) volume := by
    intro i
    have hl : (∫⁻ z, ENNReal.ofReal (f i z) ∂volume) = 1 := by
      have h := congrArg (fun μ : Measure ℂ ↦ μ Set.univ) (hd i)
      simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ]
        using h.symm
    have h := integrable_toReal_of_lintegral_ne_top
      ((ENNReal.measurable_ofReal.comp (hf i)).aemeasurable) (hl ▸ ENNReal.one_ne_top)
    simpa only [Function.comp_apply, ENNReal.toReal_ofReal (hn i _)] using h
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod (fun i ↦ (hi i).restrict))
    (Filter.Eventually.of_forall fun a ↦ Finset.prod_nonneg fun i _ ↦ hn i (a i)),
    integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ integral_nonneg (hn i))]
  apply Finset.prod_congr rfl
  intro i _
  rw [hd i, withDensity_apply _ (hs i),
    ← ofReal_integral_eq_lintegral_ofReal (hi i).restrict
      (Filter.Eventually.of_forall (hn i))]

/-- The finite Fourier coordinates of the free field have the Gaussian Lebesgue density. -/
theorem map_toGal_gff (L : ℝ) (hL : 0 < L) (N : ℝ) :
    (gff L).map (fun φ ↦ toGal L N (coeffVec L φ)) = volume.withDensity fun a ↦
      ENNReal.ofReal ((∏ k : ↥(modes L N), jp ((k.1 : ℝ) / L) ^ 2 / (2 * Real.pi)) *
        Real.exp (-(1 / 2 * ∑ k, jp ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2))) := by
  classical
  let S := modes L N
  let r := fun k : S ↦ jp ((k.1 : ℝ) / L)
  have hr : ∀ k, 0 < r k := fun k ↦ Real.sqrt_pos.mpr (by positivity)
  let ν := fun k : S ↦ stdComplexGaussian.map (fun z : ℂ ↦ z / (r k : ℂ))
  have hprob (k : S) : IsProbabilityMeasure (ν k) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hscaled : Measurable (scaledCoeffVec L) := by
    apply Measurable.of_eval
    intro k
    exact measurable_const.mul (continuous_coeff L k).measurable
  have hmap : (gff L).map (fun φ ↦ toGal L N (coeffVec L φ)) = Measure.pi ν := by
    calc
      _ = ((gff L).map (scaledCoeffVec L)).map
          (fun g : ℤ → ℂ ↦ fun k : S ↦ g k.1 / (r k : ℂ)) := by
        rw [Measure.map_map (by fun_prop) hscaled]
        congr 1
        funext φ k
        change coeff L k.1 φ = ((r k : ℂ) * coeff L k.1 φ) / (r k : ℂ)
        field_simp [Complex.ofReal_ne_zero.mpr (hr k).ne']
      _ = ((Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian).map S.restrict).map
          (fun a : S → ℂ ↦ fun k ↦ a k / (r k : ℂ)) := by
        rw [map_scaledCoeffVec_gff L hL, Measure.map_map (by fun_prop) (by fun_prop)]
        rfl
      _ = _ := by
        rw [Measure.infinitePi_map_restrict]
        exact Measure.pi_map_pi (f := fun k (z : ℂ) ↦ z / (r k : ℂ)) (fun k ↦ by fun_prop)
  let f := fun k : S ↦ fun z : ℂ ↦
    r k ^ 2 / (2 * Real.pi) * Real.exp (-(r k ^ 2 * ‖z‖ ^ 2 / 2))
  have hf : ∀ k, Measurable (f k) := fun k ↦ by dsimp [f]; fun_prop
  have hfn : ∀ k z, 0 ≤ f k z := fun k z ↦ by dsimp [f]; positivity
  have hd : ∀ k, ν k = volume.withDensity (fun z ↦ ENNReal.ofReal (f k z)) :=
    fun k ↦ scaled_gaussian_density_aux (r k) (hr k)
  rw [hmap, pi_density_aux ν f hf hfn hd]
  change volume.withDensity (fun a : S → ℂ ↦ ENNReal.ofReal (∏ k, f k (a k))) = _
  congr 1
  funext a
  congr 1
  dsimp [f]
  rw [Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem continuous_ofGalB_aux (L N : ℝ) :
    Continuous (fun a : GalSpace L N ↦ (ofGalB L N a).toContinuousMap) := by
  classical
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun q : GalSpace L N × ℝ ↦ synthB L (modes L N) (galExt L N q.1) q.2)
  simp only [synthB, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    modeB, BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_eq_mul]
  apply continuous_finsetSum
  intro k hk
  have hc : Continuous (fun q : GalSpace L N × ℝ ↦ galExt L N q.1 k) := by
    simp only [galExt, dite_eq_left hk]
    exact (continuous_apply (⟨k, hk⟩ : ↥(modes L N))).comp continuous_fst
  exact hc.mul ((mode L k).continuous.comp continuous_snd)

private theorem potential_nonneg_aux (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) : 0 ≤ gibbsPotential p L φ := by
  apply mul_nonneg (by positivity)
  exact intervalIntegral.integral_nonneg (by positivity)
    (fun x _ ↦ Real.rpow_nonneg (norm_nonneg _) _)

/-- The truncated partition function lies in `(0, 1]`. -/
theorem galZ_pos (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L) (N : ℝ) :
    0 < galZ p L N ∧ galZ p L N ≤ 1 := by
  have := isProbabilityMeasure_gff L hL
  have hm : Measurable (fun φ ↦ Real.exp (-gibbsPotential p L (proj L N φ))) :=
    (Real.continuous_exp.comp ((continuous_gibbsPotential p L hp).comp
      (continuous_proj L N)).neg).measurable
  have hle : ∀ φ, Real.exp (-gibbsPotential p L (proj L N φ)) ≤ 1 := fun φ ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (potential_nonneg_aux p hp L hL _))
  have hi : Integrable (fun φ ↦ Real.exp (-gibbsPotential p L (proj L N φ))) (gff L) := by
    apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun φ ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _)] using hle φ
  refine ⟨integral_exp_pos hi, ?_⟩
  have hh := integral_mono hi (integrable_const (1 : ℝ)) hle
  simpa only [galZ, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    using hh

private theorem gaussian_energy_aux (L N : ℝ) (a : GalSpace L N) :
    (1 / 2 : ℝ) * ∑ k, jp ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 =
      (1 / 2 : ℝ) * ∑ k, ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2 + galMass L N a / 2 := by
  have hs : (∑ k, jp ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) =
      (∑ k, ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) + galMass L N a := by
    rw [galMass, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [jp, Real.sq_sqrt (by positivity)]
    ring
  rw [hs]
  ring

/-- The finite-dimensional Gibbs measure is invariant under the Galerkin flow. -/
theorem map_galGibbs_galFlow (p : ℝ) (hp : 3 ≤ p) (L : ℝ) (hL : 0 < L) (N t : ℝ) :
    (galGibbs p L N).map (galFlow p L N t) = galGibbs p L N := by
  let c := ∏ k : ↥(modes L N), jp ((k.1 : ℝ) / L) ^ 2 / (2 * Real.pi)
  have hc : 0 ≤ c := Finset.prod_nonneg fun k _ ↦ by positivity
  have hV : Continuous (fun a : GalSpace L N ↦ gibbsPotential p L (ofGalB L N a).toContinuousMap) :=
    (continuous_gibbsPotential p L (by linarith only [hp])).comp (continuous_ofGalB_aux L N)
  let h := fun H M : ℝ ↦ ENNReal.ofReal ((galZ p L N)⁻¹ * c * Real.exp (-H - M / 2))
  have hh : Measurable (Function.uncurry h) := by dsimp [h]; fun_prop
  have hd : galGibbs p L N = volume.withDensity
      (fun a ↦ h (galHam p L N a) (galMass L N a)) := by
    rw [galGibbs, map_toGal_gff L hL N]
    rw [← withDensity_mul volume
      (f := fun a : GalSpace L N ↦ ENNReal.ofReal (c * Real.exp
        (-((1 / 2 : ℝ) * ∑ k, jp ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2))))
      (g := fun a : GalSpace L N ↦ ENNReal.ofReal ((galZ p L N)⁻¹ *
        Real.exp (-gibbsPotential p L (ofGalB L N a).toContinuousMap)))
      (by fun_prop) (ENNReal.measurable_ofReal.comp
        ((continuous_const.mul (Real.continuous_exp.comp hV.neg)).measurable))]
    congr 1
    funext a
    change ENNReal.ofReal (c * Real.exp (-((1 / 2 : ℝ) *
        ∑ k, jp ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2))) *
      ENNReal.ofReal ((galZ p L N)⁻¹ *
        Real.exp (-gibbsPotential p L (ofGalB L N a).toContinuousMap)) = _
    rw [← ENNReal.ofReal_mul (mul_nonneg hc (Real.exp_nonneg _))]
    have he : -((1 / 2 : ℝ) * ∑ k, jp ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) +
        -gibbsPotential p L (ofGalB L N a).toContinuousMap =
        -galHam p L N a - galMass L N a / 2 := by
      rw [gaussian_energy_aux, galHam]
      ring
    dsimp [h]
    congr 1
    rw [mul_mul_mul_comm, ← Real.exp_add]
    change c * (galZ p L N)⁻¹ * Real.exp
      (-((1 / 2 : ℝ) * ∑ k : ↥(modes L N), jp ((k.1 : ℝ) / L) ^ 2 * ‖a k‖ ^ 2) +
        -gibbsPotential p L (ofGalB L N a).toContinuousMap) = _
    rw [he]
    ring
  rw [hd]
  exact map_withDensity_galFlow p hp L hL N t h hh

end InfiniteVolume.Periodic

end
