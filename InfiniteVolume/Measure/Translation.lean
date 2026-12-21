module

public import InfiniteVolume.GFF.Coefficients
public import InfiniteVolume.Gibbs.Basic

import InfiniteVolume.Frozen.GFF.Characterization
import InfiniteVolume.GFF.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.CompactOpen

/-!
# Spatial translation invariance of the finite-volume Gaussian and Gibbs measures

Translations act on each Fourier coefficient by a unit complex phase. The product Gaussian law is
invariant under these independent rotations, and the Gibbs density is invariant on periodic fields.
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

namespace InfiniteVolume

private noncomputable def translationPhase (L a : ℝ) (k : ℤ) : Circle :=
  Circle.exp (a * (k : ℝ) / L)

private lemma translationPhase_coe (L a : ℝ) (k : ℤ) :
    (translationPhase L a k : ℂ) =
      Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * a) := by
  simp only [translationPhase, Circle.coe_exp]
  congr 1
  push_cast
  ring

private theorem stdComplexGaussian_eq_stdGaussian :
    stdComplexGaussian = stdGaussian ℂ := by
  unfold stdComplexGaussian
  let μ : Measure ℝ := gaussianReal 0 1
  have hmp := measurePreserving_finTwoArrow μ
  rw [← hmp.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  have hfun :
      (Complex.measurableEquivRealProd.symm ∘ ⇑MeasurableEquiv.finTwoArrow) =
        (fun x => ∑ i : Fin 2, x i • Complex.orthonormalBasisOneI i) := by
    funext x
    apply Complex.ext
    · simp [Fin.sum_univ_two, Complex.orthonormalBasisOneI]
    · simp [Fin.sum_univ_two, Complex.orthonormalBasisOneI]
  rw [hfun]
  exact (stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI).symm

private theorem stdComplexGaussian_map_rotation (c : Circle) :
    stdComplexGaussian.map (rotation c) = stdComplexGaussian := by
  calc
    stdComplexGaussian.map (rotation c) =
        (stdGaussian ℂ).map (rotation c) := by rw [stdComplexGaussian_eq_stdGaussian]
    _ = stdGaussian ℂ := stdGaussian_map _
    _ = stdComplexGaussian := stdComplexGaussian_eq_stdGaussian.symm

private noncomputable def translateContinuousMap (a : ℝ) : C(ℝ, ℂ) → C(ℝ, ℂ) :=
  fun φ => φ.comp (ContinuousMap.addRight a)

private lemma continuous_translateContinuousMap (a : ℝ) :
    Continuous (translateContinuousMap a) :=
  ContinuousMap.continuous_precomp (ContinuousMap.addRight a)

private lemma measurable_translateContinuousMap (a : ℝ) :
    Measurable (translateContinuousMap a) :=
  (continuous_translateContinuousMap a).measurable

private lemma gffCoeff_translate (L a x : ℝ) (k : ℤ) :
    gffCoeff L (x + a) k = gffCoeff L x k * translationPhase L a k := by
  have hexp :
      Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * ((x + a : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * x) *
          (translationPhase L a k : ℂ) := by
    calc
      Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * ((x + a : ℝ) : ℂ)) =
          Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (x : ℂ) +
            Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (a : ℂ)) := by
              congr 1
              push_cast
              ring
      _ = Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (x : ℂ)) *
            Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (a : ℂ)) := by
              rw [← Complex.exp_add]
      _ = Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * x) *
            (translationPhase L a k : ℂ) := by rw [translationPhase_coe]
  simp only [gffCoeff]
  rw [hexp]
  ring

private lemma gffPartialSum_translate (L a : ℝ) (g : ℤ → ℂ) (M : ℕ) :
    (gffPartialSum L g M).comp (ContinuousMap.addRight a) =
      gffPartialSum L (fun k => translationPhase L a k * g k) M := by
  ext x
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
  rw [gffPartialSum_apply_eq_sum, gffPartialSum_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  rw [gffCoeff_translate]
  ring

private lemma gff_map_translate (L : ℝ) (hL : 0 < L) (a : ℝ) :
    (gff L).map (translateContinuousMap a) = gff L := by
  obtain ⟨F, hF, hlim, hmap⟩ := (gff_characterization.{0} L hL).1
  let P : Measure (ℤ → ℂ) := Measure.infinitePi fun _ : ℤ => stdComplexGaussian
  let c : ℤ → Circle := fun k => translationPhase L a k
  let g : ℤ → (ℤ → ℂ) → ℂ := fun k ω => (c k : ℂ) * ω k
  have hP : IsProbabilityMeasure P := by
    dsimp [P]
    infer_instance
  have hindep : iIndepFun (fun (k : ℤ) (ω : ℤ → ℂ) => ω k) P :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hindepRot : iIndepFun g P := by
    change iIndepFun (fun k => (fun z : ℂ => (c k : ℂ) * z) ∘ fun ω : ℤ → ℂ => ω k) P
    exact hindep.comp (fun k z => (c k : ℂ) * z) (fun _ => by fun_prop)
  have hlaw (k : ℤ) : P.map (g k) = stdComplexGaussian := by
    change P.map ((fun z : ℂ => (c k : ℂ) * z) ∘ fun ω : ℤ → ℂ => ω k) =
      stdComplexGaussian
    rw [← Measure.map_map (by fun_prop) (by fun_prop), Measure.infinitePi_map_eval]
    calc
      stdComplexGaussian.map
          (fun z : ℂ => (c k : ℂ) * z) =
        stdComplexGaussian.map (rotation (c k)) := by
          congr 1
      _ = stdComplexGaussian := stdComplexGaussian_map_rotation (c k)
  have hconv : ∀ᵐ ω ∂P, Tendsto
      (fun m : ℕ => gffPartialSum L (fun k => g k ω) (2 ^ m)) atTop
      (𝓝 (translateContinuousMap a (F ω))) := by
    filter_upwards [hlim] with ω hω
    have htranslated := (continuous_translateContinuousMap a).tendsto (F ω) |>.comp hω
    apply htranslated.congr'
    filter_upwards [] with m
    change translateContinuousMap a (gffPartialSum L (fun k => ω k) (2 ^ m)) =
      gffPartialSum L (fun k => (c k : ℂ) * ω k) (2 ^ m)
    exact gffPartialSum_translate L a (fun k => ω k) (2 ^ m)
  have hchar := (gff_characterization L hL).2
  have hresult := @hchar (ℤ → ℂ) inferInstance P hP g (by fun_prop) hlaw hindepRot
    (fun ω => translateContinuousMap a (F ω)) hconv
  calc
    (gff L).map (translateContinuousMap a) = (P.map F).map (translateContinuousMap a) := by
      rw [hmap]
    _ = P.map (translateContinuousMap a ∘ F) :=
      AEMeasurable.map_map_of_aemeasurable
        (measurable_translateContinuousMap a).aemeasurable hF
    _ = P.map (fun ω => translateContinuousMap a (F ω)) := rfl
    _ = gff L := hresult

theorem map_translate_gff (L : ℝ) (hL : 0 < L) (a : ℝ) :
    (gff L).map (fun φ : C(ℝ, ℂ) ↦ φ.comp (ContinuousMap.addRight a)) = gff L := by
  change (gff L).map (translateContinuousMap a) = gff L
  exact gff_map_translate L hL a

private lemma gibbsPotential_translate_of_periodic (p L a : ℝ) (φ : C(ℝ, ℂ))
    (hφ : Function.Periodic (⇑φ) (2 * Real.pi * L)) :
    gibbsPotential p L (translateContinuousMap a φ) = gibbsPotential p L φ := by
  let T : ℝ := 2 * Real.pi * L
  have hper : Function.Periodic (fun x : ℝ => ‖φ x‖ ^ (p + 1)) T := by
    intro x
    simp only [hφ x, T]
  unfold gibbsPotential
  congr 1
  calc
    (∫ x in (0 : ℝ)..2 * Real.pi * L, ‖(translateContinuousMap a φ) x‖ ^ (p + 1)) =
        ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖φ (x + a)‖ ^ (p + 1) := by
          simp [translateContinuousMap, ContinuousMap.comp_apply, ContinuousMap.coe_addRight]
    _ = ∫ x in a..a + 2 * Real.pi * L, ‖φ x‖ ^ (p + 1) := by
          rw [intervalIntegral.integral_comp_add_right (f := fun x : ℝ => ‖φ x‖ ^ (p + 1)) a]
          simp only [add_zero, add_comm]
    _ = ∫ x in (0 : ℝ)..0 + 2 * Real.pi * L, ‖φ x‖ ^ (p + 1) :=
          hper.intervalIntegral_add_eq a 0
    _ = ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖φ x‖ ^ (p + 1) := by simp

private lemma map_withDensity_of_invariant {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (τ : α → α) (hτ : Measurable τ) (hmap : μ.map τ = μ)
    (f : α → ℝ≥0∞) (hf : Measurable f)
    (hfinv : (fun x => f (τ x)) =ᵐ[μ] f) :
    (μ.withDensity f).map τ = μ.withDensity f := by
  let hMP : MeasurePreserving τ μ μ := ⟨hτ, hmap⟩
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hτ hs, withDensity_apply f (hs.preimage hτ),
    withDensity_apply f hs]
  calc
    ∫⁻ x in τ ⁻¹' s, f x ∂μ = ∫⁻ x in τ ⁻¹' s, f (τ x) ∂μ := by
      apply setLIntegral_congr_fun_ae (hs.preimage hτ)
      filter_upwards [hfinv] with x hx _
      exact hx.symm
    _ = ∫⁻ x in s, f x ∂μ := hMP.setLIntegral_comp_preimage hs hf

theorem map_translate_gibbs (p L : ℝ) (hp : 1 < p) (hL : 0 < L) (a : ℝ) :
    (gibbs p L).map (fun φ : C(ℝ, ℂ) ↦ φ.comp (ContinuousMap.addRight a)) = gibbs p L := by
  obtain ⟨_, Z, _, _, _, hmap⟩ := gibbs_characterization p L hp hL
  let ρ : C(ℝ, ℂ) → ℝ≥0∞ := fun φ =>
    ENNReal.ofReal (Z⁻¹ * Real.exp (-gibbsPotential p L φ))
  have hρ : Measurable ρ := by
    apply ENNReal.measurable_ofReal.comp
    exact (measurable_const.mul
      ((Real.continuous_exp.comp (continuous_gibbsPotential p L hp).neg).measurable))
  have hρinv : (fun φ => ρ (translateContinuousMap a φ)) =ᵐ[gff L] ρ := by
    filter_upwards [ae_periodic_gff L hL] with φ hφ
    simp only [ρ]
    rw [gibbsPotential_translate_of_periodic p L a φ hφ]
  rw [hmap]
  have hresult := map_withDensity_of_invariant (gff L) (translateContinuousMap a)
    (measurable_translateContinuousMap a) (map_translate_gff L hL a) ρ hρ hρinv
  change ((gff L).withDensity ρ).map (translateContinuousMap a) =
    (gff L).withDensity ρ at hresult ⊢
  exact hresult

end InfiniteVolume

end
