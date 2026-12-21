/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong

Modified for the NLSInfiniteVolume project (2026): adapted from RegularityStructures
(commit 280380b), files RegularityStructures/Probability/GaussianSequence.lean,
RegularityStructures/Probability/Isonormal.lean,
RegularityStructures/Probability/WhiteNoiseExists.lean; see
THIRD_PARTY/RegularityStructures/RECORD.md.
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Probability.IdentDistrib
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance

/-!
# The isonormal process (SF3 of `docs/notes/stochastic-heat-langevin.md`)

The product of standard Gaussian coordinates carries an isonormal process on every separable real
Hilbert space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal InnerProductSpace NNReal ProbabilityTheory lp
open scoped Topology
open Filter

namespace InfiniteVolume

private noncomputable abbrev gaussianSequenceMeasure (ι : Type*) : Measure (ι → ℝ) :=
  Measure.infinitePi fun _ : ι => gaussianReal 0 (1 : ℝ≥0)

private noncomputable def gaussianCoordinate {ι : Type*} (i : ι) :
    (ι → ℝ) → ℝ := fun ω => ω i

private theorem measurable_gaussianCoordinate {ι : Type*} (i : ι) :
    Measurable (gaussianCoordinate i) := by
  change Measurable (fun ω : ι → ℝ => ω i)
  exact measurable_pi_apply i

private theorem hasLaw_gaussianCoordinate {ι : Type*} [Countable ι] (i : ι) :
    HasLaw (gaussianCoordinate i) (gaussianReal 0 (1 : ℝ≥0)) (gaussianSequenceMeasure ι) := by
  exact MeasurePreserving.hasLaw (measurePreserving_eval_infinitePi
    (fun _ : ι => gaussianReal 0 (1 : ℝ≥0)) i)

private theorem hasGaussianLaw_gaussianCoordinate {ι : Type*} [Countable ι] (i : ι) :
    HasGaussianLaw (gaussianCoordinate i) (gaussianSequenceMeasure ι) := by
  exact (hasLaw_gaussianCoordinate i).hasGaussianLaw

private theorem memLp_gaussianCoordinate {ι : Type*} [Countable ι] (i : ι) :
    MemLp (gaussianCoordinate i) 2 (gaussianSequenceMeasure ι) :=
  (hasGaussianLaw_gaussianCoordinate i).memLp_two

private theorem integral_gaussianCoordinate {ι : Type*} [Countable ι] (i : ι) :
    ∫ ω, gaussianCoordinate i ω ∂gaussianSequenceMeasure ι = 0 := by
  calc
    ∫ ω, gaussianCoordinate i ω ∂gaussianSequenceMeasure ι =
        ∫ x, x ∂gaussianReal 0 (1 : ℝ≥0) := (hasLaw_gaussianCoordinate i).integral_eq
    _ = 0 := by simp

private theorem variance_gaussianCoordinate {ι : Type*} [Countable ι] (i : ι) :
    Var[gaussianCoordinate i; gaussianSequenceMeasure ι] = 1 := by
  calc
    Var[gaussianCoordinate i; gaussianSequenceMeasure ι] =
        Var[id; gaussianReal 0 (1 : ℝ≥0)] := (hasLaw_gaussianCoordinate i).variance_eq
    _ = 1 := by simp

private theorem iIndepFun_gaussianCoordinate {ι : Type*} [Countable ι] :
    iIndepFun (fun i : ι => gaussianCoordinate i) (gaussianSequenceMeasure ι) := by
  change iIndepFun (fun i ω => ω i) (Measure.infinitePi fun _ : ι => gaussianReal 0 1)
  exact iIndepFun_infinitePi (Ω := fun _ : ι => ℝ)
    (P := fun _ : ι => gaussianReal 0 (1 : ℝ≥0)) (X := fun _ ω => ω) (by
      intro i
      fun_prop)

private theorem covariance_gaussianCoordinate {ι : Type*} [Countable ι] [DecidableEq ι]
    (i j : ι) :
    cov[gaussianCoordinate i, gaussianCoordinate j; gaussianSequenceMeasure ι] =
      if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [covariance_self (measurable_gaussianCoordinate i).aemeasurable, variance_gaussianCoordinate]
    simp
  · have hind := (iIndepFun_gaussianCoordinate (ι := ι)).indepFun hij
    rw [hind.covariance_eq_zero (memLp_gaussianCoordinate i) (memLp_gaussianCoordinate j)]
    simp [hij]

private noncomputable def gaussianLinearCombination {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) : (ι → ℝ) → ℝ := fun ω => ∑ i ∈ s, a i * gaussianCoordinate i ω

private theorem measurable_gaussianLinearCombination {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    Measurable (gaussianLinearCombination s a) := by
  classical
  change Measurable (fun ω : ι → ℝ => ∑ i ∈ s, a i * ω i)
  exact Finset.measurable_sum s fun i hi => (measurable_pi_apply i).const_mul _

private theorem indepFun_gaussianCoordinate_gaussianLinearCombination {ι : Type*}
    [Countable ι] {i : ι} {s : Finset ι} (his : i ∉ s) (a : ι → ℝ) :
    gaussianCoordinate i ⟂ᵢ[gaussianSequenceMeasure ι] gaussianLinearCombination s a := by
  classical
  let S : Finset ι := {i}
  have hdisjoint : Disjoint S s := by
    rw [Finset.disjoint_left]
    intro j hj hjs
    have hji : j = i := by simpa [S] using hj
    exact his (hji ▸ hjs)
  have htuple :
      (fun ω (j : S) => gaussianCoordinate (j : ι) ω)
        ⟂ᵢ[gaussianSequenceMeasure ι]
      (fun ω (j : s) => gaussianCoordinate (j : ι) ω) :=
    (iIndepFun_gaussianCoordinate (ι := ι)).indepFun_finset S s hdisjoint
      (fun j => measurable_gaussianCoordinate j)
  let φ : ((j : S) → ℝ) → ℝ := fun x => x ⟨i, by simp [S]⟩
  let ψ : ((j : s) → ℝ) → ℝ := fun x => ∑ j : s, a j * x j
  have hφ : Measurable φ := by
    change Measurable (fun x : (j : S) → ℝ => x ⟨i, by simp [S]⟩)
    exact measurable_pi_apply _
  have hψ : Measurable ψ := by
    change Measurable (fun x : (j : s) → ℝ => ∑ j : s, a j * x j)
    fun_prop
  have hcomp := htuple.comp hφ hψ
  convert hcomp using 1 <;> ext ω
  · rfl
  · change (∑ x ∈ s, a x * ω x) = ∑ j : s, a (j : ι) * ω (j : ι)
    rw [← Finset.sum_attach s (fun x => a x * ω x)]
    simp

private noncomputable def gaussianLinearCombinationVariance {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) : ℝ≥0 := ∑ i ∈ s, Real.toNNReal (a i ^ (2 : ℕ))

private theorem gaussianLinearCombinationVariance_insert {ι : Type*} [DecidableEq ι]
    {i : ι} {s : Finset ι} (his : i ∉ s) (a : ι → ℝ) :
    gaussianLinearCombinationVariance (insert i s) a =
      Real.toNNReal (a i ^ (2 : ℕ)) + gaussianLinearCombinationVariance s a := by
  simp [gaussianLinearCombinationVariance, Finset.sum_insert, his]

private theorem map_gaussianLinearCombination {ι : Type*} [Countable ι]
    (s : Finset ι) (a : ι → ℝ) :
    Measure.map (gaussianLinearCombination s a) (gaussianSequenceMeasure ι) =
      gaussianReal 0 (gaussianLinearCombinationVariance s a) := by
  classical
  induction s using Finset.induction with
  | empty =>
      change Measure.map (fun _ : ι → ℝ => 0) (gaussianSequenceMeasure ι) = gaussianReal 0 0
      rw [gaussianReal_zero_var, Measure.map_const]
      rw [measure_univ, one_smul]
  | insert i s his ih =>
      have hsum : gaussianLinearCombination (insert i s) a =
          fun ω => a i * gaussianCoordinate i ω + gaussianLinearCombination s a ω := by
        funext ω
        simp [gaussianLinearCombination, Finset.sum_insert, his]
      have hindep :
          (fun ω => a i * gaussianCoordinate i ω) ⟂ᵢ[gaussianSequenceMeasure ι]
            gaussianLinearCombination s a := by
        have h := (indepFun_gaussianCoordinate_gaussianLinearCombination his a).comp
          (by fun_prop : Measurable (fun x : ℝ => a i * x)) measurable_id
        simpa [Function.comp_def] using h
      have hscaled :
          Measure.map (fun ω => a i * gaussianCoordinate i ω) (gaussianSequenceMeasure ι) =
            gaussianReal 0 (Real.toNNReal (a i ^ (2 : ℕ))) := by
        change Measure.map ((fun x : ℝ => a i * x) ∘ gaussianCoordinate i)
          (gaussianSequenceMeasure ι) = _
        have hmul : AEMeasurable (fun x : ℝ => a i * x)
            (Measure.map (gaussianCoordinate i) (gaussianSequenceMeasure ι)) := by
          rw [(hasLaw_gaussianCoordinate i).map_eq]
          fun_prop
        rw [← AEMeasurable.map_map_of_aemeasurable hmul
          ((measurable_gaussianCoordinate i).aemeasurable)]
        rw [(hasLaw_gaussianCoordinate i).map_eq, gaussianReal_map_const_mul]
        congr 1
        · ring
        · ext
          simp [Real.toNNReal_of_nonneg (sq_nonneg (a i))]
      have hscaledLaw : HasLaw (fun ω => a i * gaussianCoordinate i ω)
          (gaussianReal 0 (Real.toNNReal (a i ^ (2 : ℕ)))) (gaussianSequenceMeasure ι) :=
        ⟨((measurable_gaussianCoordinate i).const_mul _).aemeasurable, hscaled⟩
      have hsumLaw : HasLaw (gaussianLinearCombination s a)
          (gaussianReal 0 (gaussianLinearCombinationVariance s a)) (gaussianSequenceMeasure ι) :=
        ⟨(measurable_gaussianLinearCombination s a).aemeasurable, ih⟩
      rw [hsum]
      have hfunction :
          (fun ω => a i * gaussianCoordinate i ω + gaussianLinearCombination s a ω) =
            (fun ω => a i * gaussianCoordinate i ω) + gaussianLinearCombination s a := by
        rfl
      rw [hfunction]
      simpa [gaussianLinearCombinationVariance_insert his a] using
        gaussianReal_add_gaussianReal_of_indepFun hindep hscaledLaw hsumLaw

private theorem inner_toLp_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ ω, f ω * g ω ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω hfω hgω
  simp [hfω, hgω, mul_comm]

private noncomputable def gaussianCoordinateLp {ι : Type*} [Countable ι] (i : ι) :
    Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  (memLp_gaussianCoordinate i).toLp (gaussianCoordinate i)

private theorem inner_gaussianCoordinateLp {ι : Type*} [Countable ι] [DecidableEq ι]
    (i j : ι) :
    ⟪gaussianCoordinateLp i, gaussianCoordinateLp j⟫_ℝ = if i = j then 1 else 0 := by
  rw [gaussianCoordinateLp, gaussianCoordinateLp, inner_toLp_real]
  have hcov := covariance_gaussianCoordinate (ι := ι) i j
  rw [covariance_eq_sub (memLp_gaussianCoordinate i) (memLp_gaussianCoordinate j)] at hcov
  simpa [integral_gaussianCoordinate] using hcov

private theorem orthonormal_gaussianCoordinateLp {ι : Type*} [Countable ι]
    : Orthonormal ℝ (fun i : ι => gaussianCoordinateLp i) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  exact inner_gaussianCoordinateLp i j

private noncomputable def gaussianL2Isometry {ι : Type*} [Countable ι] [DecidableEq ι] :
    ℓ²(ι, ℝ) →ₗᵢ[ℝ] Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  (orthonormal_gaussianCoordinateLp (ι := ι)).orthogonalFamily.linearIsometry

private noncomputable def gaussianIndexTruncation {ι : Type*} [Encodable ι]
    [DecidableEq ι] (n : ℕ) : Finset ι :=
  (Finset.range n).preimage (Encodable.encode : ι → ℕ) (by
    intro i _ j _ hij
    exact Encodable.encode_injective hij)

private theorem tendsto_gaussianIndexTruncation {ι : Type*} [Encodable ι]
    [DecidableEq ι] :
    Tendsto (gaussianIndexTruncation (ι := ι)) atTop (atTop : Filter (Finset ι)) := by
  exact (Filter.tendsto_finset_preimage_atTop_atTop
    (f := (Encodable.encode : ι → ℕ)) Encodable.encode_injective).comp
      Filter.tendsto_finset_range

private noncomputable def gaussianPartialSumLp {ι : Type*} [Countable ι]
    [DecidableEq ι] (s : Finset ι) (c : ℓ²(ι, ℝ)) : Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  ∑ i ∈ s, c i • gaussianCoordinateLp i

private theorem gaussianPartialSumLp_coeFn {ι : Type*} [Countable ι] [DecidableEq ι]
    (s : Finset ι) (c : ℓ²(ι, ℝ)) :
    ⇑(gaussianPartialSumLp s c) =ᵐ[gaussianSequenceMeasure ι]
      gaussianLinearCombination s (fun i => c i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      change (fun ω => (0 : Lp ℝ 2 (gaussianSequenceMeasure ι)) ω) =ᵐ[
        gaussianSequenceMeasure ι] gaussianLinearCombination ∅ (fun i => c i)
      filter_upwards with ω
      simp [gaussianLinearCombination]
  | insert i s hi ih =>
      have hsum : gaussianPartialSumLp (insert i s) c =
          c i • gaussianCoordinateLp i + gaussianPartialSumLp s c := by
        simp [gaussianPartialSumLp, Finset.sum_insert, hi]
      rw [hsum]
      filter_upwards [Lp.coeFn_add (c i • gaussianCoordinateLp i)
          (gaussianPartialSumLp s c), Lp.coeFn_smul (c i) (gaussianCoordinateLp i),
        (memLp_gaussianCoordinate i).coeFn_toLp, ih] with ω hadd hsmul hcoord hih
      rw [hadd]
      change ((c i • gaussianCoordinateLp i : Lp ℝ 2 (gaussianSequenceMeasure ι)) ω +
          (gaussianPartialSumLp s c) ω) =
        gaussianLinearCombination (insert i s) (fun i => c i) ω
      rw [hsmul, hih]
      simp only [Pi.smul_apply, smul_eq_mul]
      unfold gaussianCoordinateLp
      rw [hcoord]
      simp [gaussianLinearCombination, Finset.sum_insert, hi]

private theorem hasSum_gaussianPartialSumLp {ι : Type*} [Countable ι]
    [DecidableEq ι] (c : ℓ²(ι, ℝ)) :
    HasSum (fun i : ι => c i • gaussianCoordinateLp i) (gaussianL2Isometry (ι := ι) c) := by
  rw [gaussianL2Isometry]
  simpa using (orthonormal_gaussianCoordinateLp (ι := ι)).orthogonalFamily.hasSum_linearIsometry c

private theorem tendsto_gaussianPartialSumLp {ι : Type*} [Countable ι]
    [DecidableEq ι] (c : ℓ²(ι, ℝ)) :
    Tendsto (fun s : Finset ι => gaussianPartialSumLp s c) atTop
      (𝓝 (gaussianL2Isometry (ι := ι) c)) := by
  simpa [HasSum, gaussianPartialSumLp] using hasSum_gaussianPartialSumLp c

private theorem map_gaussianPartialSumLp_eq_gaussianReal {ι : Type*} [Countable ι]
    [DecidableEq ι] (s : Finset ι) (c : ℓ²(ι, ℝ)) :
    Measure.map (gaussianPartialSumLp s c) (gaussianSequenceMeasure ι) =
      gaussianReal 0 (gaussianLinearCombinationVariance s fun i => c i) := by
  calc
    Measure.map (gaussianPartialSumLp s c) (gaussianSequenceMeasure ι) =
        Measure.map (gaussianLinearCombination s fun i => c i)
          (gaussianSequenceMeasure ι) :=
            Measure.map_congr (gaussianPartialSumLp_coeFn s c)
    _ = gaussianReal 0 (gaussianLinearCombinationVariance s fun i => c i) :=
      map_gaussianLinearCombination s fun i => c i

private theorem coe_gaussianLinearCombinationVariance {ι : Type*} (s : Finset ι)
    (a : ι → ℝ) :
    (gaussianLinearCombinationVariance s a : ℝ) = ∑ i ∈ s, a i ^ (2 : ℕ) := by
  simp [gaussianLinearCombinationVariance, Real.toNNReal_of_nonneg, sq_nonneg]

private theorem norm_gaussianCoefficientPartialSum_sq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ℓ²(ι, ℝ)) :
    ‖(∑ i ∈ s, lp.single (E := fun _ : ι => ℝ) 2 i (c i) : ℓ²(ι, ℝ))‖ ^ (2 : Nat) =
      ∑ i ∈ s, c i ^ (2 : Nat) := by
  have h := lp.norm_sum_single (E := fun _ : ι => ℝ) (p := (2 : ℝ≥0∞))
    (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (fun i => c i) s
  norm_num at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private noncomputable def gaussianCoefficientPartialSum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (c : ℓ²(ι, ℝ)) : ℓ²(ι, ℝ) :=
  ∑ i ∈ s, lp.single (E := fun _ : ι => ℝ) 2 i (c i)

private theorem hasSum_gaussianCoefficientPartialSum {ι : Type*} [DecidableEq ι]
    (c : ℓ²(ι, ℝ)) :
    HasSum (fun i : ι => lp.single (E := fun _ : ι => ℝ) 2 i (c i)) c := by
  simpa using lp.hasSum_single (E := fun _ : ι => ℝ) (p := (2 : ℝ≥0∞))
    ENNReal.ofNat_ne_top c

private theorem tendsto_gaussianCoefficientPartialSum {ι : Type*} [DecidableEq ι]
    (c : ℓ²(ι, ℝ)) :
    Tendsto (fun s : Finset ι => gaussianCoefficientPartialSum s c) atTop (𝓝 c) := by
  simpa [HasSum, gaussianCoefficientPartialSum] using hasSum_gaussianCoefficientPartialSum c

private theorem tendsto_gaussianCoefficientPartialSum_truncation {ι : Type*}
    [Encodable ι] [DecidableEq ι] (c : ℓ²(ι, ℝ)) :
    Tendsto (fun n : ℕ => gaussianCoefficientPartialSum (gaussianIndexTruncation n) c)
      atTop (𝓝 c) :=
  (tendsto_gaussianCoefficientPartialSum c).comp tendsto_gaussianIndexTruncation

private theorem tendsto_gaussianVarianceTruncation {ι : Type*} [Encodable ι]
    [DecidableEq ι] (c : ℓ²(ι, ℝ)) :
    Tendsto (fun n : ℕ =>
      (gaussianLinearCombinationVariance (gaussianIndexTruncation n) fun i => c i : ℝ))
      atTop (𝓝 (‖c‖ ^ (2 : Nat))) := by
  have hnorm := ((continuous_norm.tendsto _).comp
    (tendsto_gaussianCoefficientPartialSum_truncation c))
  have hnormSq := hnorm.pow 2
  convert hnormSq using 1
  ext n
  simp only [Function.comp_apply]
  rw [coe_gaussianLinearCombinationVariance]
  change (∑ i ∈ gaussianIndexTruncation n, c i ^ (2 : Nat)) =
    ‖∑ i ∈ gaussianIndexTruncation n,
      lp.single (E := fun _ : ι => ℝ) 2 i (c i)‖ ^ (2 : Nat)
  exact (norm_gaussianCoefficientPartialSum_sq (gaussianIndexTruncation n) c).symm

private theorem charFun_map_gaussianL2Isometry {ι : Type*} [Encodable ι]
    [DecidableEq ι] (c : ℓ²(ι, ℝ)) (t : ℝ) :
    charFun (Measure.map (gaussianL2Isometry (ι := ι) c) (gaussianSequenceMeasure ι)) t =
      charFun (gaussianReal 0 (Real.toNNReal (‖c‖ ^ (2 : Nat)))) t := by
  let μ : Measure (ι → ℝ) := gaussianSequenceMeasure ι
  let X : Lp ℝ 2 μ := gaussianL2Isometry (ι := ι) c
  let Xn : ℕ → Lp ℝ 2 μ := fun n =>
    gaussianPartialSumLp (gaussianIndexTruncation n) c
  have hLp : Tendsto Xn atTop (𝓝 X) := by
    exact (tendsto_gaussianPartialSumLp c).comp tendsto_gaussianIndexTruncation
  have hInMeasure : TendstoInMeasure μ (fun n => ⇑(Xn n)) atTop X :=
    tendstoInMeasure_of_tendsto_Lp (p := (2 : ℝ≥0∞)) hLp
  have hDist : TendstoInDistribution (fun n => ⇑(Xn n)) atTop (⇑X) (fun _ : ℕ => μ) μ :=
    TendstoInMeasure.tendstoInDistribution hInMeasure fun n =>
      (Lp.aestronglyMeasurable (Xn n)).aemeasurable
  have hWeak :=
    (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := ℝ) ℂ).mp hDist.tendsto
  have hCharLimit : Tendsto (fun n : ℕ => charFun (Measure.map (Xn n) μ) t) atTop
      (𝓝 (charFun (Measure.map X μ) t)) := by
    simpa [charFun_eq_integral_innerProbChar] using
      hWeak (BoundedContinuousFunction.innerProbChar (t : ℝ))
  have hVarianceLimit := tendsto_gaussianVarianceTruncation c
  have hGaussianLimit : Tendsto
      (fun n : ℕ => charFun (gaussianReal 0
        (gaussianLinearCombinationVariance (gaussianIndexTruncation n) fun i => c i)) t)
      atTop (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (‖c‖ ^ (2 : Nat)))) t)) := by
    have hVarianceLimitComplex := (Complex.continuous_ofReal.tendsto _).comp hVarianceLimit
    have hArgumentLimit : Tendsto
        (fun n : ℕ => (t : ℂ) * (0 : ℂ) * Complex.I -
          (((gaussianLinearCombinationVariance (gaussianIndexTruncation n)
            fun i => c i : ℝ)) : ℂ) * (t : ℂ) ^ (2 : Nat) / 2)
        atTop (𝓝 ((t : ℂ) * (0 : ℂ) * Complex.I -
          (((‖c‖ ^ (2 : Nat) : ℝ)) : ℂ) * (t : ℂ) ^ (2 : Nat) / 2)) := by
      exact (tendsto_const_nhds.sub
        ((hVarianceLimitComplex.mul tendsto_const_nhds).div tendsto_const_nhds
          (by norm_num : (2 : ℂ) ≠ 0)))
    have hExp := (Complex.continuous_exp.tendsto _).comp hArgumentLimit
    simpa [Function.comp_def, charFun_gaussianReal,
      Real.coe_toNNReal _ (sq_nonneg ‖c‖)] using hExp
  have hFiniteChar : Tendsto (fun n : ℕ => charFun (Measure.map (Xn n) μ) t) atTop
      (𝓝 (charFun (gaussianReal 0 (Real.toNNReal (‖c‖ ^ (2 : Nat)))) t)) := by
    simpa [Xn, μ, map_gaussianPartialSumLp_eq_gaussianReal] using hGaussianLimit
  exact tendsto_nhds_unique hCharLimit hFiniteChar

private theorem map_gaussianL2Isometry_eq_gaussianReal {ι : Type*} [Encodable ι]
    [DecidableEq ι] (c : ℓ²(ι, ℝ)) :
    Measure.map (gaussianL2Isometry (ι := ι) c) (gaussianSequenceMeasure ι) =
      gaussianReal 0 (Real.toNNReal (‖c‖ ^ (2 : Nat))) := by
  refine Measure.ext_of_charFun ?_
  ext t
  exact charFun_map_gaussianL2Isometry c t

private theorem countable_of_orthonormal_of_separable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [TopologicalSpace.SeparableSpace H] {κ : Type*} {v : κ → H}
    (hv : Orthonormal ℝ v) : Countable κ := by
  classical
  let r : ℝ := 1 / 3
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i : κ => Metric.ball (v i) r) ?hd ?ho ?hne
  · intro i j hij
    rw [Function.onFun]
    refine Set.disjoint_left.2 ?_
    intro x hxi hxj
    have hxi' : dist (v i) x < r := by
      simpa [Metric.mem_ball, dist_comm] using hxi
    have hxj' : dist x (v j) < r := by
      simpa [Metric.mem_ball] using hxj
    have hdist_lt : dist (v i) (v j) < 1 := by
      calc
        dist (v i) (v j) ≤ dist (v i) x + dist x (v j) := dist_triangle _ _ _
        _ < r + r := add_lt_add hxi' hxj'
        _ < 1 := by norm_num [r]
    have hinner := orthonormal_iff_ite.mp hv
    have hii : ⟪v i, v i⟫_ℝ = 1 := by simpa using hinner i i
    have hjj : ⟪v j, v j⟫_ℝ = 1 := by simpa using hinner j j
    have hij0 : ⟪v i, v j⟫_ℝ = 0 := by simpa [hij] using hinner i j
    have hnorm_sq : ‖v i - v j‖ ^ (2 : Nat) = 2 := by
      rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, hii, hjj, hij0]
      norm_num
    have hdist_gt : 1 < dist (v i) (v j) := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (v i - v j), hnorm_sq]
    linarith
  · intro i
    exact Metric.isOpen_ball
  · intro i
    exact ⟨v i, by simp [r]⟩

private noncomputable def gaussianCoeffEmbedding {κ ι : Type*} [DecidableEq κ]
    [DecidableEq ι] (e : κ ↪ ι) : ℓ²(κ, ℝ) →ₗᵢ[ℝ] ℓ²(ι, ℝ) := by
  let v : κ → ℓ²(ι, ℝ) := fun k => lp.single (E := fun _ : ι => ℝ) 2 (e k) (1 : ℝ)
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪lp.single (E := fun _ : ι => ℝ) 2 (e i) (1 : ℝ),
      lp.single (E := fun _ : ι => ℝ) 2 (e j) (1 : ℝ)⟫_ℝ = _
    rw [lp.inner_single_left]
    simp [lp.single_apply, Pi.single_apply]
  exact hv.orthogonalFamily.linearIsometry

private noncomputable def isonormalL2 {H κ ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι] [DecidableEq ι]
    [DecidableEq κ] (b : HilbertBasis κ ℝ H) (e : κ ↪ ι) :
    H →ₗᵢ[ℝ] Lp ℝ 2 (gaussianSequenceMeasure ι) :=
  (gaussianL2Isometry (ι := ι)).comp
    ((gaussianCoeffEmbedding e).comp b.repr.toLinearIsometry)

private noncomputable def isonormalValue {H κ ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι] [DecidableEq ι]
    [DecidableEq κ] (b : HilbertBasis κ ℝ H) (e : κ ↪ ι) (h : H) : (ι → ℝ) → ℝ :=
  isonormalL2 b e h

private theorem measurable_isonormalValue {H κ ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι] [DecidableEq ι]
    [DecidableEq κ] (b : HilbertBasis κ ℝ H) (e : κ ↪ ι) (h : H) :
    Measurable (isonormalValue b e h) := by
  change Measurable (isonormalL2 b e h).1
  exact AEEqFun.measurable (isonormalL2 b e h).1

private theorem map_isonormalValue_eq_gaussianReal {H κ ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι] [DecidableEq ι]
    [Encodable ι] [DecidableEq κ] (b : HilbertBasis κ ℝ H) (e : κ ↪ ι) (h : H) :
    Measure.map (isonormalValue b e h) (gaussianSequenceMeasure ι) =
      gaussianReal 0 (Real.toNNReal (‖h‖ ^ (2 : Nat))) := by
  change Measure.map (gaussianL2Isometry (ι := ι)
      ((gaussianCoeffEmbedding e) (b.repr h))) (gaussianSequenceMeasure ι) = _
  rw [map_gaussianL2Isometry_eq_gaussianReal (ι := ι)]
  congr 1
  rw [LinearIsometry.norm_map]
  have hnorm : ‖b.repr h‖ = ‖h‖ := b.repr.norm_map h
  rw [hnorm]

private theorem integral_isonormalValue {H κ ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι] [DecidableEq ι]
    [Encodable ι] [DecidableEq κ] (b : HilbertBasis κ ℝ H) (e : κ ↪ ι) (h : H) :
    ∫ ω, isonormalValue b e h ω ∂gaussianSequenceMeasure ι = 0 := by
  calc
    ∫ ω, isonormalValue b e h ω ∂gaussianSequenceMeasure ι =
        ∫ x, x ∂gaussianReal 0 (Real.toNNReal (‖h‖ ^ (2 : Nat))) := by
          have hlaw : HasLaw (isonormalValue b e h)
              (gaussianReal 0 (Real.toNNReal (‖h‖ ^ (2 : Nat))))
              (gaussianSequenceMeasure ι) :=
            ⟨(measurable_isonormalValue b e h).aemeasurable,
              map_isonormalValue_eq_gaussianReal b e h⟩
          exact hlaw.integral_eq
    _ = 0 := by simp

private theorem integral_mul_isonormalValue {H κ ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι] [DecidableEq ι]
    [DecidableEq κ] (b : HilbertBasis κ ℝ H) (e : κ ↪ ι) (f g : H) :
    ∫ ω, isonormalValue b e f ω * isonormalValue b e g ω
      ∂gaussianSequenceMeasure ι = ⟪f, g⟫_ℝ := by
  have hf : MemLp (isonormalValue b e f) 2 (gaussianSequenceMeasure ι) := by
    change MemLp (isonormalL2 b e f).1 2 _
    exact Lp.memLp (isonormalL2 b e f)
  have hg : MemLp (isonormalValue b e g) 2 (gaussianSequenceMeasure ι) := by
    change MemLp (isonormalL2 b e g).1 2 _
    exact Lp.memLp (isonormalL2 b e g)
  calc
    ∫ ω, isonormalValue b e f ω * isonormalValue b e g ω
        ∂gaussianSequenceMeasure ι = ⟪isonormalL2 b e f, isonormalL2 b e g⟫_ℝ := by
          rw [MeasureTheory.L2.inner_def]
          apply integral_congr_ae
          filter_upwards with ω
          simp [isonormalValue, mul_comm]
    _ = ⟪f, g⟫_ℝ := (isonormalL2 b e).inner_map_map f g

private theorem isonormalValue_finset_linearCombination_ae {H κ ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι] [DecidableEq ι]
    [DecidableEq κ] (b : HilbertBasis κ ℝ H) (e : κ ↪ ι) {J : Type*}
    (s : Finset J) (a : J → ℝ) (f : J → H) :
    (fun ω => ∑ i ∈ s, a i * isonormalValue b e (f i) ω) =ᵐ[
      gaussianSequenceMeasure ι]
      fun ω => isonormalValue b e (∑ i ∈ s, a i • f i) ω := by
  have hLp : (∑ i ∈ s, a i • isonormalL2 b e (f i)) =
      isonormalL2 b e (∑ i ∈ s, a i • f i) := by
    simp [isonormalL2, map_sum]
  change (fun ω => ∑ i ∈ s, a i * isonormalValue b e (f i) ω) =ᵐ[
      gaussianSequenceMeasure ι] fun ω => isonormalL2 b e (∑ i ∈ s, a i • f i) ω
  rw [← hLp]
  have hcoe :
      (fun ω => (∑ i ∈ s, a i • isonormalL2 b e (f i)) ω) =ᵐ[
        gaussianSequenceMeasure ι] fun ω => ∑ i ∈ s, a i * isonormalValue b e (f i) ω := by
    refine (Lp.coeFn_fun_finsetSum s (fun i => a i • isonormalL2 b e (f i))).trans ?_
    filter_upwards [eventuallyEq_sum fun i _ => Lp.coeFn_smul (a i) (isonormalL2 b e (f i))]
      with ω hω
    simpa [isonormalValue] using hω
  exact hcoe.symm

private theorem isGaussian_isonormalVector {H κ ι J : Type*} [Fintype J] [DecidableEq J]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Countable ι] [DecidableEq ι]
    [Encodable ι] [DecidableEq κ] (b : HilbertBasis κ ℝ H) (e : κ ↪ ι)
    (f : J → H) (_fintype : Fintype J := inferInstance)
    (_decidableEq : DecidableEq J := inferInstance) :
    ProbabilityTheory.IsGaussian
      ((gaussianSequenceMeasure ι).map (fun ω i => isonormalValue b e (f i) ω)) := by
  classical
  apply ProbabilityTheory.isGaussian_of_map_eq_gaussianReal
  intro L
  let a : J → ℝ := fun i => (L.comp (.single ℝ (fun _ : J => ℝ) i)) 1
  have hL : L ∘ (fun ω i => isonormalValue b e (f i) ω) =
      fun ω => ∑ i, a i * isonormalValue b e (f i) ω := by
    ext ω
    change L (fun i => isonormalValue b e (f i) ω) = _
    calc
      L (fun i => isonormalValue b e (f i) ω) =
          ∑ i, (L.comp (.single ℝ (fun _ : J => ℝ) i))
            (isonormalValue b e (f i) ω) := by rw [← L.sum_comp_single]
      _ = ∑ i, a i * isonormalValue b e (f i) ω := by
        apply Finset.sum_congr rfl
        intro i hi
        change (L.comp (.single ℝ (fun _ : J => ℝ) i))
            (isonormalValue b e (f i) ω) =
          (L.comp (.single ℝ (fun _ : J => ℝ) i)) 1 * isonormalValue b e (f i) ω
        conv_lhs => rw [show isonormalValue b e (f i) ω =
          isonormalValue b e (f i) ω • (1 : ℝ) by simp]
        rw [(L.comp (.single ℝ (fun _ : J => ℝ) i)).map_smul]
        simp [smul_eq_mul, mul_comm]
  have hX : AEMeasurable (fun ω i => isonormalValue b e (f i) ω)
      (gaussianSequenceMeasure ι) :=
    aemeasurable_pi_iff.2 fun i =>
      (Lp.aestronglyMeasurable (isonormalL2 b e (f i))).aemeasurable
  have hae := isonormalValue_finset_linearCombination_ae b e
    (Finset.univ : Finset J) a f
  have hmap :
      Measure.map L ((gaussianSequenceMeasure ι).map
          (fun ω i => isonormalValue b e (f i) ω)) =
        gaussianReal 0 (Real.toNNReal (‖∑ i, a i • f i‖ ^ (2 : Nat))) := by
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable hX, hL]
    calc
      Measure.map (fun ω => ∑ i, a i * isonormalValue b e (f i) ω)
          (gaussianSequenceMeasure ι) =
          Measure.map (isonormalValue b e (∑ i, a i • f i))
            (gaussianSequenceMeasure ι) := by
              apply Measure.map_congr
              simpa using hae
      _ = _ := map_isonormalValue_eq_gaussianReal b e _
  exact ⟨0, Real.toNNReal (‖∑ i, a i • f i‖ ^ (2 : Nat)), hmap⟩

private noncomputable def chooseHilbertBasis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] :
    Σ κ : Set H, HilbertBasis κ ℝ H := by
  classical
  let h : ∃ (κ : Set H) (b : HilbertBasis κ ℝ H), ⇑b = ((↑) : κ → H) :=
    exists_hilbertBasis ℝ H
  let κ : Set H := Classical.choose h
  let b : HilbertBasis κ ℝ H := Classical.choose (Classical.choose_spec h)
  exact ⟨κ, b⟩

private noncomputable def isonormalPackage {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [Countable ι] [Infinite ι] :
    {X : H → (ι → ℝ) → ℝ //
      (∀ h, Measurable (X h)) ∧
      IsGaussianProcess X (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) ∧
      (∀ h, ∫ ω, X h ω ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) = 0) ∧
      ∀ h g,
        ∫ ω, X h ω * X g ω ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) =
          ⟪h, g⟫_ℝ} := by
  classical
  let d := chooseHilbertBasis (H := H)
  let κ := d.1
  let b : HilbertBasis κ ℝ H := d.2
  letI : Countable κ := countable_of_orthonormal_of_separable b.orthonormal
  letI : Encodable κ := Encodable.ofCountable κ
  letI : DecidableEq κ := Classical.decEq κ
  letI : Encodable ι := Encodable.ofCountable ι
  letI : DecidableEq ι := Classical.decEq ι
  let e : κ ↪ ι := ⟨fun k => Infinite.natEmbedding ι (Encodable.encode k), by
    intro k l h
    apply Encodable.encode_injective
    exact (Infinite.natEmbedding ι).injective h⟩
  refine ⟨isonormalValue b e, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact measurable_isonormalValue b e h
  · refine ⟨fun I => ?_⟩
    have hmeas : AEMeasurable (fun ω (i : I) => isonormalValue b e (i : H) ω)
        (gaussianSequenceMeasure ι) := by
      apply aemeasurable_pi_iff.2
      intro i
      exact (measurable_isonormalValue b e (i : H)).aemeasurable
    exact ⟨hmeas, isGaussian_isonormalVector b e (fun i : I => (i : H))⟩
  · intro h
    simpa [gaussianSequenceMeasure] using integral_isonormalValue b e h
  · intro h g
    simpa [gaussianSequenceMeasure] using integral_mul_isonormalValue b e h g

/-- SF3 (RS `isonormalL2`, `isCentredGaussianVector_isonormal`): on the product of i.i.d. standard
Gaussians over a countably infinite index type, every separable real Hilbert space carries an
isonormal process. -/
theorem exists_isonormal_infinitePi {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [Countable ι] [Infinite ι] :
    ∃ X : H → (ι → ℝ) → ℝ, (∀ h, Measurable (X h)) ∧
      IsGaussianProcess X (Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) ∧
      (∀ h, ∫ ω, X h ω ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) = 0) ∧
      ∀ h g,
        ∫ ω, X h ω * X g ω ∂(Measure.infinitePi fun _ : ι ↦ gaussianReal 0 1) =
          ⟪h, g⟫_ℝ := by
  exact ⟨(isonormalPackage (H := H) (ι := ι)).val,
    (isonormalPackage (H := H) (ι := ι)).property⟩

end InfiniteVolume
