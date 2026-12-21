module

public import InfiniteVolume.Frozen.Defs.GffPartialSum
public import InfiniteVolume.Frozen.Defs.StdComplexGaussian
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Topology.CompactOpen
import InfiniteVolume.GFF.Basic
import InfiniteVolume.Prelim.Kolmogorov
import InfiniteVolume.GFF.SeriesConverges.Supremum
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Proof of the frozen statement `InfiniteVolume.gff_series_converges_ae`

Implementation module for `InfiniteVolume/Frozen/GFF/SeriesConverges.lean`. It exports
`InfiniteVolume.GFF.gff_series_converges_ae` with exactly the type of the frozen statement.

Only the frozen file imports this module, and the module never imports the frozen file.
-/

public section

noncomputable section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped Topology

namespace InfiniteVolume.GFF

private lemma stdComplexGaussian_eq_linearMap :
    InfiniteVolume.stdComplexGaussian =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map Complex.equivRealProdCLM.symm := by
  rw [InfiniteVolume.stdComplexGaussian]
  congr 1

private lemma isGaussian_stdComplexGaussian : IsGaussian InfiniteVolume.stdComplexGaussian := by
  rw [stdComplexGaussian_eq_linearMap]
  infer_instance

private def realProjection (c : ℂ) : ℂ →L[ℝ] ℝ :=
  c.re • Complex.reCLM - c.im • Complex.imCLM

private lemma realProjection_apply (c z : ℂ) :
    realProjection c z = (c * z).re := by
  simp [realProjection, Complex.mul_re]

private lemma realProjection_mean (c : ℂ) :
    ∫ z, realProjection c z ∂InfiniteVolume.stdComplexGaussian = 0 := by
  rw [stdComplexGaussian_eq_linearMap, integral_map (by fun_prop) (by fun_prop)]
  have hcomp : realProjection c ∘ Complex.equivRealProdCLM.symm =
      fun p : ℝ × ℝ ↦ c.re * p.1 + (-c.im) * p.2 := by
    funext p
    simp [realProjection, Complex.equivRealProdCLM_symm_apply, Complex.mul_re]
    ring
  change ∫ p, (realProjection c ∘ Complex.equivRealProdCLM.symm) p
      ∂(gaussianReal 0 1).prod (gaussianReal 0 1) = 0
  rw [hcomp]
  have hid : Integrable id (gaussianReal 0 1) := IsGaussian.integrable_id
  have hfirst : Integrable (fun x : ℝ ↦ c.re * x) (gaussianReal 0 1) := by
    simpa [mul_comm] using hid.const_mul c.re
  have hsecond : Integrable (fun x : ℝ ↦ (-c.im) * x) (gaussianReal 0 1) := by
    simpa [mul_comm] using hid.const_mul (-c.im)
  rw [integral_add (hfirst.comp_fst _) (hsecond.comp_snd _), integral_fun_fst, integral_fun_snd]
  rw [integral_const_mul, integral_const_mul]
  simp

private lemma realProjection_variance (c : ℂ) :
    Var[realProjection c; InfiniteVolume.stdComplexGaussian] = c.re ^ 2 + c.im ^ 2 := by
  rw [stdComplexGaussian_eq_linearMap]
  rw [variance_map (by fun_prop) (by fun_prop)]
  have hcomp : realProjection c ∘ Complex.equivRealProdCLM.symm =
      fun p : ℝ × ℝ ↦ c.re * p.1 + (-c.im) * p.2 := by
    funext p
    simp [realProjection, Complex.equivRealProdCLM_symm_apply, Complex.mul_re]
    ring
  have hbase : MemLp id 2 (gaussianReal 0 1) := IsGaussian.memLp_two_id
  have hfirst : MemLp (fun x : ℝ ↦ c.re * x) 2 (gaussianReal 0 1) := by
    simpa [mul_comm] using hbase.const_mul c.re
  have hsecond : MemLp (fun x : ℝ ↦ (-c.im) * x) 2 (gaussianReal 0 1) := by
    simpa [mul_comm] using hbase.const_mul (-c.im)
  change variance (realProjection c ∘ Complex.equivRealProdCLM.symm)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) = _
  rw [hcomp, variance_add_prod hfirst hsecond]
  rw [variance_const_mul, variance_const_mul]
  simp only [variance_fun_id_gaussianReal]
  norm_num

private lemma hasLaw_realProjection (c : ℂ) :
    HasLaw (realProjection c)
      (gaussianReal 0 ((c.re ^ 2 + c.im ^ 2).toNNReal)) InfiniteVolume.stdComplexGaussian := by
  have hL : HasGaussianLaw (realProjection c) InfiniteVolume.stdComplexGaussian :=
    (isGaussian_stdComplexGaussian.hasGaussianLaw_id).map_of_measurable _ (by fun_prop)
  have hmap := hL.map_eq_gaussianReal
  rw [realProjection_mean, realProjection_variance] at hmap
  exact ⟨hL.aemeasurable, hmap⟩

private abbrev coefficientMeasure : Measure (ℤ → ℂ) :=
  Measure.infinitePi fun _ : ℤ ↦ InfiniteVolume.stdComplexGaussian

private lemma coefficient_hasLaw (k : ℤ) :
    HasLaw (fun g : ℤ → ℂ ↦ g k) InfiniteVolume.stdComplexGaussian coefficientMeasure := by
  exact (measurePreserving_eval_infinitePi
    (fun _ : ℤ ↦ InfiniteVolume.stdComplexGaussian) k).hasLaw

private lemma coefficient_iIndep :
    iIndepFun (fun k (g : ℤ → ℂ) ↦ g k) coefficientMeasure := by
  exact iIndepFun_infinitePi (P := fun _ : ℤ ↦ InfiniteVolume.stdComplexGaussian)
    (X := fun _ z ↦ z) (by fun_prop)

private lemma coefficientProjection_hasLaw (c : ℤ → ℂ) (k : ℤ) :
    HasLaw (fun g : ℤ → ℂ ↦ realProjection (c k) (g k))
      (gaussianReal 0 ((c k).re ^ 2 + (c k).im ^ 2).toNNReal) coefficientMeasure := by
  exact (hasLaw_realProjection (c k)).fun_comp (coefficient_hasLaw k)

private lemma coefficientProjection_iIndep (c : ℤ → ℂ) :
    iIndepFun (fun k (g : ℤ → ℂ) ↦ realProjection (c k) (g k)) coefficientMeasure := by
  exact coefficient_iIndep.comp (fun k z ↦ realProjection (c k) z) (by fun_prop)

private lemma coefficientProjection_variance (c : ℤ → ℂ) (k : ℤ) :
    Var[fun g : ℤ → ℂ ↦ realProjection (c k) (g k); coefficientMeasure] =
      (c k).re ^ 2 + (c k).im ^ 2 := by
  let h := coefficientProjection_hasLaw c k
  rw [← variance_id_map h.aemeasurable, h.map_eq]
  have hv : 0 ≤ (c k).re ^ 2 + (c k).im ^ 2 := by positivity
  simp [variance_id_gaussianReal, hv]

private lemma coefficientProjection_sum_hasLaw (c : ℤ → ℂ) (s : Finset ℤ) :
    HasLaw (fun g : ℤ → ℂ ↦ ∑ k ∈ s, realProjection (c k) (g k))
      (gaussianReal 0 (∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2)).toNNReal)
      coefficientMeasure := by
  classical
  let X : ℤ → (ℤ → ℂ) → ℝ := fun k g ↦ realProjection (c k) (g k)
  have hIndep : iIndepFun X coefficientMeasure := by
    simpa [X] using coefficientProjection_iIndep c
  have hsum_gauss : HasGaussianLaw (fun g ↦ ∑ k ∈ s, X k g) coefficientMeasure := by
    let I := {k // k ∈ s}
    have hI : iIndepFun (fun i : I ↦ X i.1) coefficientMeasure :=
      hIndep.precomp Subtype.val_injective
    have hX : ∀ i : I, HasGaussianLaw (X i.1) coefficientMeasure := by
      intro i
      exact (coefficientProjection_hasLaw c i.1).hasGaussianLaw
    have hsum := hI.hasGaussianLaw_fun_sum hX
    apply hsum.congr
    filter_upwards [] with g
    simpa [X, I] using (Finset.sum_attach s (fun k ↦ X k g))
  have hvar : Var[fun g ↦ ∑ k ∈ s, X k g; coefficientMeasure] =
      ∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2) := by
    have hmem : ∀ k ∈ s, MemLp (X k) 2 coefficientMeasure := by
      intro k hk
      exact (coefficientProjection_hasLaw c k).memLp
        (memLp_id_gaussianReal' 2 (by norm_num))
    have hpair : Set.Pairwise (↑s) fun k l ↦ X k ⟂ᵢ[coefficientMeasure] X l := by
      intro k hk l hl hkl
      exact hIndep.indepFun hkl
    have hsumFun : (fun g ↦ ∑ k ∈ s, X k g) = ∑ k ∈ s, X k := by
      funext g
      simp only [Finset.sum_apply]
    rw [hsumFun]
    rw [IndepFun.variance_sum hmem hpair]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simpa [X] using coefficientProjection_variance c k
  have hmeanK (k : ℤ) : ∫ g, X k g ∂coefficientMeasure = 0 := by
    have h := (coefficientProjection_hasLaw c k).integral_comp
      (f := id) (by fun_prop)
    simpa [X, integral_id_gaussianReal] using h
  have hmean : ∫ g, (∑ k ∈ s, X k g) ∂coefficientMeasure = 0 := by
    rw [integral_finsetSum s (fun k hk ↦
      (coefficientProjection_hasLaw c k).integrable (IsGaussian.integrable_id))]
    exact Finset.sum_eq_zero fun k hk ↦ hmeanK k
  have hmap := hsum_gauss.map_eq_gaussianReal
  rw [hmean, hvar] at hmap
  exact ⟨hsum_gauss.aemeasurable, hmap⟩

private lemma eLpNorm_id_gaussianReal_scale (v : NNReal) :
    eLpNorm id (8 : ENNReal) (gaussianReal 0 v) =
      ENNReal.ofReal (Real.sqrt (v : ℝ)) *
        eLpNorm id (8 : ENNReal) (gaussianReal 0 1) := by
  let c : ℝ := Real.sqrt (v : ℝ)
  have hc : c ^ 2 = (v : ℝ) := by
    dsimp [c]
    rw [Real.sq_sqrt (show 0 ≤ (v : ℝ) by positivity)]
  have hpar : (⟨c ^ 2, sq_nonneg c⟩ : NNReal) * 1 = v := by
    apply Subtype.ext
    simp [hc]
  have hmap : (gaussianReal 0 1).map (fun x ↦ c * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul (μ := 0) (v := (1 : NNReal)) c]
    simp only [mul_zero]
    congr 1
  rw [← hmap, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, id_eq]
  change eLpNorm (c • id) (8 : ENNReal) (gaussianReal 0 1) = _
  rw [eLpNorm_const_smul]
  rw [Real.enorm_eq_ofReal_abs]
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]

private noncomputable abbrev gaussianEightMoment : ENNReal :=
  eLpNorm id (8 : ENNReal) (gaussianReal 0 1)

private lemma eLpNorm_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → ℝ) (v : NNReal)
    (hX : HasLaw X (gaussianReal 0 v) P) :
    eLpNorm X (8 : ENNReal) P = ENNReal.ofReal (Real.sqrt (v : ℝ)) * gaussianEightMoment := by
  calc
    eLpNorm X (8 : ENNReal) P =
        eLpNorm id (8 : ENNReal) (Measure.map X P) := by
      simpa using (eLpNorm_map_measure (g := id) (f := X) (μ := P)
        (p := (8 : ENNReal)) (by fun_prop) hX.aemeasurable).symm
    _ = eLpNorm id (8 : ENNReal) (gaussianReal 0 v) := by rw [hX.map_eq]
    _ = _ := eLpNorm_id_gaussianReal_scale v

private lemma eLpNorm_coefficientProjection_sum (c : ℤ → ℂ) (s : Finset ℤ) :
    eLpNorm (fun g : ℤ → ℂ ↦ ∑ k ∈ s, realProjection (c k) (g k))
      (8 : ENNReal) coefficientMeasure =
    ENNReal.ofReal (Real.sqrt
      ((∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2)).toNNReal : ℝ)) * gaussianEightMoment := by
  exact eLpNorm_hasLaw_gaussianReal coefficientMeasure _ _
    (coefficientProjection_sum_hasLaw c s)

private lemma gaussianEightMoment_ne_top : gaussianEightMoment < ⊤ := by
  exact (memLp_id_gaussianReal' (8 : ENNReal) (by norm_num)).eLpNorm_lt_top

theorem eLpNorm_complex_le_re_im {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (Z : Ω → ℂ) (hZ : AEStronglyMeasurable Z P)
    (p : ENNReal) (hp : 1 ≤ p) :
    eLpNorm Z p P ≤ eLpNorm (fun ω ↦ (Z ω).re) p P +
      eLpNorm (fun ω ↦ (Z ω).im) p P := by
  calc
    eLpNorm Z p P ≤ eLpNorm (fun ω ↦ |(Z ω).re| + |(Z ω).im|) p P :=
      eLpNorm_mono_real hZ fun ω ↦ Complex.norm_le_abs_re_add_abs_im (Z ω)
    _ ≤ eLpNorm (fun ω ↦ |(Z ω).re|) p P +
        eLpNorm (fun ω ↦ |(Z ω).im|) p P :=
      eLpNorm_add_le hp
    _ = _ := by
      rw [← eLpNorm_norm (fun ω ↦ (Z ω).re) (by fun_prop)]
      rw [← eLpNorm_norm (fun ω ↦ (Z ω).im) (by fun_prop)]
      simp [Real.norm_eq_abs]

private def finiteComplexGaussianSum (c : ℤ → ℂ) (s : Finset ℤ) :
    (ℤ → ℂ) → ℂ := fun g ↦ ∑ k ∈ s, c k * g k

private lemma finiteComplexGaussianSum_re (c : ℤ → ℂ) (s : Finset ℤ)
    (g : ℤ → ℂ) :
    (finiteComplexGaussianSum c s g).re =
      ∑ k ∈ s, realProjection (c k) (g k) := by
  simp [finiteComplexGaussianSum, realProjection_apply]

private lemma finiteComplexGaussianSum_im (c : ℤ → ℂ) (s : Finset ℤ)
    (g : ℤ → ℂ) :
    (finiteComplexGaussianSum c s g).im =
      ∑ k ∈ s, realProjection (-Complex.I * c k) (g k) := by
  simp [finiteComplexGaussianSum, realProjection_apply, Complex.mul_re,
    Complex.mul_im]

private lemma eLpNorm_finiteComplexGaussianSum_le (c : ℤ → ℂ) (s : Finset ℤ) :
    eLpNorm (finiteComplexGaussianSum c s) (8 : ENNReal) coefficientMeasure ≤
      2 * ENNReal.ofReal (Real.sqrt
        ((∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2)).toNNReal : ℝ)) * gaussianEightMoment := by
  let d : ℤ → ℂ := fun k ↦ -Complex.I * c k
  have hre : eLpNorm (fun g : ℤ → ℂ ↦ (finiteComplexGaussianSum c s g).re)
      (8 : ENNReal) coefficientMeasure =
      ENNReal.ofReal (Real.sqrt
        ((∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2)).toNNReal : ℝ)) * gaussianEightMoment := by
    rw [eLpNorm_congr_ae (Eventually.of_forall (finiteComplexGaussianSum_re c s))]
    exact eLpNorm_coefficientProjection_sum c s
  have him : eLpNorm (fun g : ℤ → ℂ ↦ (finiteComplexGaussianSum c s g).im)
      (8 : ENNReal) coefficientMeasure =
      ENNReal.ofReal (Real.sqrt
        ((∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2)).toNNReal : ℝ)) * gaussianEightMoment := by
    rw [eLpNorm_congr_ae (Eventually.of_forall (finiteComplexGaussianSum_im c s))]
    have h := eLpNorm_coefficientProjection_sum d s
    have hv : (∑ k ∈ s, ((d k).re ^ 2 + (d k).im ^ 2)) =
        ∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2) := by
      dsimp [d]
      apply Finset.sum_congr rfl
      intro k hk
      simp [Complex.mul_re, Complex.mul_im]
      ring
    rw [hv] at h
    exact h
  calc
    eLpNorm (finiteComplexGaussianSum c s) (8 : ENNReal) coefficientMeasure ≤
        eLpNorm (fun g ↦ (finiteComplexGaussianSum c s g).re) (8 : ENNReal) coefficientMeasure +
          eLpNorm (fun g ↦ (finiteComplexGaussianSum c s g).im) (8 : ENNReal) coefficientMeasure :=
      eLpNorm_complex_le_re_im coefficientMeasure _ (by
        unfold finiteComplexGaussianSum
        exact (Finset.stronglyMeasurable_fun_sum s (fun k hk ↦
          (measurable_const.mul (measurable_pi_apply k)).stronglyMeasurable)).aestronglyMeasurable)
        8 (by norm_num)
    _ = _ := by rw [hre, him]; ring

private lemma eLpNorm_finiteComplexGaussianSum_le_of_sq (c : ℤ → ℂ) (s : Finset ℤ)
    (B : ℝ) (hB : 0 ≤ B) (hs : ∑ k ∈ s, ‖c k‖ ^ 2 ≤ B ^ 2) :
    eLpNorm (finiteComplexGaussianSum c s) (8 : ENNReal) coefficientMeasure ≤
      2 * ENNReal.ofReal B * gaussianEightMoment := by
  have hsum : ∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2) =
      ∑ k ∈ s, ‖c k‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _hk
    simpa only [Complex.normSq_apply, sq] using (Complex.sq_norm (c k)).symm
  have hnonneg : 0 ≤ ∑ k ∈ s, ‖c k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hroot : Real.sqrt
      ((∑ k ∈ s, ((c k).re ^ 2 + (c k).im ^ 2)).toNNReal : ℝ) ≤ B := by
    rw [hsum, Real.coe_toNNReal _ hnonneg]
    exact (Real.sqrt_le_iff).2 ⟨hB, hs⟩
  refine (eLpNorm_finiteComplexGaussianSum_le c s).trans ?_
  gcongr

private def fourierPhase (u : ℝ) : ℂ := Complex.exp (Complex.I * (u : ℂ))

private lemma norm_fourierPhase (u : ℝ) : ‖fourierPhase u‖ = 1 := by
  simp [fourierPhase, Complex.norm_exp]

private lemma norm_fourierPhase_sub_le_two (u v : ℝ) :
    ‖fourierPhase u - fourierPhase v‖ ≤ 2 := by
  calc
    ‖fourierPhase u - fourierPhase v‖ ≤ ‖fourierPhase u‖ + ‖fourierPhase v‖ :=
      norm_sub_le _ _
    _ = 2 := by rw [norm_fourierPhase, norm_fourierPhase]; norm_num

private lemma norm_fourierPhase_sub_le (u v : ℝ) :
    ‖fourierPhase u - fourierPhase v‖ ≤ |u - v| := by
  have heq : fourierPhase u - fourierPhase v =
      (fourierPhase (u - v) - 1) * fourierPhase v := by
    unfold fourierPhase
    rw [sub_mul, one_mul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [heq, norm_mul, norm_fourierPhase, mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma norm_fourierPhase_sub_le_rpow (u v : ℝ) :
    ‖fourierPhase u - fourierPhase v‖ ≤ 2 * |u - v| ^ (1 / 4 : ℝ) := by
  have hd : 0 ≤ |u - v| := abs_nonneg _
  by_cases hsmall : |u - v| ≤ 1
  · have hpow : |u - v| ≤ |u - v| ^ (1 / 4 : ℝ) := by
      calc
        |u - v| = |u - v| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge' hd hsmall (by norm_num) (by norm_num)
    exact (norm_fourierPhase_sub_le u v).trans
      (hpow.trans (by nlinarith [Real.rpow_nonneg hd (1 / 4 : ℝ)]))
  · have hpow : 1 ≤ |u - v| ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (le_of_not_ge hsmall) (by norm_num)
    exact (norm_fourierPhase_sub_le_two u v).trans (by linarith)

private def frequencyBand (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(2 * n : ℤ)) (2 * n) \ Finset.Icc (-(n : ℤ)) n

private lemma frequencyBand_bounds {n : ℕ} {k : ℤ} (hk : k ∈ frequencyBand n) :
    (n : ℝ) ≤ |(k : ℝ)| ∧ |(k : ℝ)| ≤ 2 * n := by
  have hk' : -(2 * n : ℤ) ≤ k ∧ k ≤ 2 * n ∧ ¬ (-(n : ℤ) ≤ k ∧ k ≤ n) := by
    simpa only [frequencyBand, Finset.mem_sdiff, Finset.mem_Icc, and_assoc] using hk
  have hlower : (n : ℤ) ≤ |k| := by
    rcases le_total 0 k with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_nonpos h]; omega
  have hupper : |k| ≤ (2 * n : ℤ) := by
    exact abs_le.mpr ⟨hk'.1, hk'.2.1⟩
  constructor
  · exact_mod_cast hlower
  · exact_mod_cast hupper

private lemma frequencyBand_card_le {n : ℕ} (hn : 0 < n) :
    (frequencyBand n).card ≤ 5 * n := by
  have h := Finset.card_le_card
    (Finset.sdiff_subset : frequencyBand n ⊆ Finset.Icc (-(2 * n : ℤ)) (2 * n))
  change (frequencyBand n).card ≤ _ at h
  rw [Int.card_Icc] at h
  omega

private def fourierAmplitude (L : ℝ) (k : ℤ) : ℝ :=
  (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) / Real.sqrt (1 + ((k : ℝ) / L) ^ 2)

private def fourierCoefficient (L x : ℝ) (k : ℤ) : ℂ :=
  (fourierAmplitude L k : ℂ) * fourierPhase ((k : ℝ) / L * x)

private lemma fourierAmplitude_nonneg (L : ℝ) (hL : 0 < L) (k : ℤ) :
    0 ≤ fourierAmplitude L k := by
  unfold fourierAmplitude
  positivity

private lemma fourierAmplitude_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    {k : ℤ} (hk : k ∈ frequencyBand n) :
    fourierAmplitude L k ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hden : 0 < Real.sqrt (1 + ((k : ℝ) / L) ^ 2) := by positivity
  have hroot : |(k : ℝ)| / L ≤ Real.sqrt (1 + ((k : ℝ) / L) ^ 2) := by
    have habs : |(k : ℝ)| / L = |(k : ℝ) / L| := by
      rw [abs_div, abs_of_pos hL]
    rw [habs]
    exact (Real.le_sqrt (abs_nonneg _) (by positivity)).2 (by
      rw [sq_abs]
      linarith)
  have hlow : (n : ℝ) / L ≤ Real.sqrt (1 + ((k : ℝ) / L) ^ 2) :=
    (div_le_div_of_nonneg_right (frequencyBand_bounds hk).1 hL.le).trans hroot
  unfold fourierAmplitude
  apply (div_le_iff₀ hden).2
  have hmul : (n : ℝ) ≤ L * Real.sqrt (1 + ((k : ℝ) / L) ^ 2) :=
    (div_le_iff₀ hL).1 hlow |>.trans_eq (mul_comm _ _)
  have ha : 0 ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) := by positivity
  calc
    (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) =
        (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * n / n := by field_simp
    _ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
        (L * Real.sqrt (1 + ((k : ℝ) / L) ^ 2)) / n := by gcongr
    _ = _ := by ring

private lemma fourierCoefficient_sub (L x y : ℝ) (k : ℤ) :
    fourierCoefficient L x k - fourierCoefficient L y k =
      (fourierAmplitude L k : ℂ) *
        (fourierPhase ((k : ℝ) / L * x) - fourierPhase ((k : ℝ) / L * y)) := by
  unfold fourierCoefficient
  rw [mul_sub]

private lemma norm_fourierCoefficient (L x : ℝ) (hL : 0 < L) (k : ℤ) :
    ‖fourierCoefficient L x k‖ = fourierAmplitude L k := by
  rw [fourierCoefficient, norm_mul, norm_fourierPhase, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fourierAmplitude_nonneg L hL k)]

private lemma norm_fourierCoefficient_sub_le {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : k ∈ frequencyBand n) (x y : ℝ) :
    ‖fourierCoefficient L x k - fourierCoefficient L y k‖ ≤
      (2 * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L * (2 / L) ^ (1 / 4 : ℝ)) *
        (n : ℝ) ^ (-(3 / 4 : ℝ)) * |x - y| ^ (1 / 4 : ℝ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ha := fourierAmplitude_nonneg L hL k
  have hphase :
      ‖fourierPhase ((k : ℝ) / L * x) - fourierPhase ((k : ℝ) / L * y)‖ ≤
        2 * ((2 / L) * n) ^ (1 / 4 : ℝ) * |x - y| ^ (1 / 4 : ℝ) := by
    have habs : |(k : ℝ) / L * x - (k : ℝ) / L * y| =
        (|(k : ℝ)| / L) * |x - y| := by
      rw [← mul_sub, abs_mul, abs_div, abs_of_pos hL]
    calc
      _ ≤ 2 * |(k : ℝ) / L * x - (k : ℝ) / L * y| ^ (1 / 4 : ℝ) :=
        norm_fourierPhase_sub_le_rpow _ _
      _ = 2 * (|(k : ℝ)| / L) ^ (1 / 4 : ℝ) * |x - y| ^ (1 / 4 : ℝ) := by
        rw [habs, Real.mul_rpow (by positivity) (abs_nonneg _)]; ring
      _ ≤ _ := by
        gcongr
        calc
          |(k : ℝ)| / L ≤ (2 * n) / L :=
            div_le_div_of_nonneg_right (frequencyBand_bounds hk).2 hL.le
          _ = _ := by ring
  have hpow : (n : ℝ) ^ (1 / 4 : ℝ) / n = (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
    calc
      _ = (n : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 / 4 : ℝ) - 1) := (Real.rpow_sub hn' _ _).symm
      _ = _ := by norm_num
  calc
    _ = fourierAmplitude L k *
        ‖fourierPhase ((k : ℝ) / L * x) - fourierPhase ((k : ℝ) / L * y)‖ := by
      rw [fourierCoefficient_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ha]
    _ ≤ ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L / n) *
        (2 * ((2 / L) * n) ^ (1 / 4 : ℝ) * |x - y| ^ (1 / 4 : ℝ)) :=
      mul_le_mul (fourierAmplitude_le hL hn hk) hphase (norm_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by positivity : 0 ≤ 2 / L) hn'.le]
      calc
        _ = (2 * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L * (2 / L) ^ (1 / 4 : ℝ)) *
            ((n : ℝ) ^ (1 / 4 : ℝ) / n) * |x - y| ^ (1 / 4 : ℝ) := by ring
        _ = _ := by rw [hpow]

private lemma sum_sq_le_of_frequencyBand_bound {n : ℕ} (hn : 0 < n)
    (c : ℤ → ℂ) (A : ℝ) (_hA : 0 ≤ A)
    (hc : ∀ k ∈ frequencyBand n, ‖c k‖ ≤ A * (n : ℝ) ^ (-(3 / 4 : ℝ))) :
    ∑ k ∈ frequencyBand n, ‖c k‖ ^ 2 ≤
      (3 * A * (n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcard : ((frequencyBand n).card : ℝ) ≤ 5 * n := by
    exact_mod_cast frequencyBand_card_le hn
  have hpow : (n : ℝ) * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 =
      ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
    calc
      _ = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ ((-(3 / 4 : ℝ)) * 2) := by
        rw [Real.rpow_one, Real.rpow_mul hn'.le, Real.rpow_two]
      _ = (n : ℝ) ^ ((1 : ℝ) + (-(3 / 4 : ℝ)) * 2) :=
        (Real.rpow_add hn' _ _).symm
      _ = (n : ℝ) ^ ((-(1 / 4 : ℝ)) * 2) := by norm_num
      _ = _ := by rw [Real.rpow_mul hn'.le, Real.rpow_two]
  calc
    _ ≤ ∑ _k ∈ frequencyBand n, (A * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (norm_nonneg _) (hc k hk) 2
    _ = (frequencyBand n).card * (A * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (5 * n) * (A * (n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    _ = 5 * A ^ 2 * ((n : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
      calc
        _ = 5 * A ^ 2 * ((n : ℝ) * ((n : ℝ) ^ (-(3 / 4 : ℝ))) ^ 2) := by ring
        _ = _ := by rw [hpow]
    _ ≤ _ := by nlinarith [sq_nonneg (A * (n : ℝ) ^ (-(1 / 4 : ℝ)))]

private lemma gffPartialSum_apply_eq (L : ℝ) (g : ℤ → ℂ) (M : ℕ) (x : ℝ) :
    InfiniteVolume.gffPartialSum L g M x =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, fourierCoefficient L x k * g k := by
  unfold InfiniteVolume.gffPartialSum
  simp only [ContinuousMap.coe_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _hk
  unfold fourierCoefficient fourierAmplitude fourierPhase
  push_cast
  simp only [mul_assoc]
  ring

private lemma gffPartialSum_sub_eq (L : ℝ) (g : ℤ → ℂ) (n : ℕ) (x : ℝ) :
    InfiniteVolume.gffPartialSum L g (2 * n) x - InfiniteVolume.gffPartialSum L g n x =
      finiteComplexGaussianSum (fourierCoefficient L x) (frequencyBand n) g := by
  have hsub : Finset.Icc (-(n : ℤ)) n ⊆ Finset.Icc (-(2 * n : ℤ)) (2 * n) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  rw [gffPartialSum_apply_eq, gffPartialSum_apply_eq]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  exact (Finset.sum_sdiff_eq_sub hsub).symm

private lemma gffPartialSum_increment_eq (L : ℝ) (g : ℤ → ℂ) (n : ℕ) (x y : ℝ) :
    (InfiniteVolume.gffPartialSum L g (2 * n) x - InfiniteVolume.gffPartialSum L g n x) -
      (InfiniteVolume.gffPartialSum L g (2 * n) y - InfiniteVolume.gffPartialSum L g n y) =
      finiteComplexGaussianSum
        (fun k ↦ fourierCoefficient L x k - fourierCoefficient L y k) (frequencyBand n) g := by
  rw [gffPartialSum_sub_eq, gffPartialSum_sub_eq]
  simp only [finiteComplexGaussianSum, sub_mul, Finset.sum_sub_distrib]

private def bandCoefficientConstant (L : ℝ) : ℝ :=
  2 * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L * ((2 / L) ^ (1 / 4 : ℝ) + 1)

private lemma bandCoefficientConstant_pos {L : ℝ} (hL : 0 < L) :
    0 < bandCoefficientConstant L := by
  unfold bandCoefficientConstant
  positivity

private lemma bandCoefficientConstant_ge {L : ℝ} (hL : 0 < L) :
    (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L ≤ bandCoefficientConstant L := by
  unfold bandCoefficientConstant
  have ha : 0 ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L := by positivity
  have hp : 0 ≤ (2 / L) ^ (1 / 4 : ℝ) := by positivity
  nlinarith

private lemma norm_fourierCoefficient_le_band {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : k ∈ frequencyBand n) (x : ℝ) :
    ‖fourierCoefficient L x k‖ ≤
      bandCoefficientConstant L * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc
    _ = fourierAmplitude L k := norm_fourierCoefficient L x hL k
    _ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L / n := fourierAmplitude_le hL hn hk
    _ = ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L) * (n : ℝ) ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]; ring
    _ ≤ bandCoefficientConstant L * (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
      apply mul_le_mul (bandCoefficientConstant_ge hL)
        (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)) (by positivity)
        (bandCoefficientConstant_pos hL).le

private lemma norm_fourierCoefficient_sub_le_band {L : ℝ} (hL : 0 < L)
    {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : k ∈ frequencyBand n) (x y : ℝ) :
    ‖fourierCoefficient L x k - fourierCoefficient L y k‖ ≤
      (bandCoefficientConstant L * |x - y| ^ (1 / 4 : ℝ)) *
        (n : ℝ) ^ (-(3 / 4 : ℝ)) := by
  apply (norm_fourierCoefficient_sub_le hL hn hk x y).trans
  have hconst : 2 * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * L * (2 / L) ^ (1 / 4 : ℝ) ≤
      bandCoefficientConstant L := by
    unfold bandCoefficientConstant
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  calc
    _ ≤ bandCoefficientConstant L * (n : ℝ) ^ (-(3 / 4 : ℝ)) * |x - y| ^ (1 / 4 : ℝ) := by
      gcongr
    _ = _ := by ring

private def bandMomentConstant (L : ℝ) : ℝ :=
  6 * bandCoefficientConstant L * (gaussianEightMoment.toReal + 1)

private lemma bandMomentConstant_pos {L : ℝ} (hL : 0 < L) :
    0 < bandMomentConstant L := by
  unfold bandMomentConstant
  have h := bandCoefficientConstant_pos hL
  positivity

private lemma eLpNorm_band_sum_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (c : ℤ → ℂ) (d : ℝ) (hd : 0 ≤ d)
    (hc : ∀ k ∈ frequencyBand n,
      ‖c k‖ ≤ (bandCoefficientConstant L * d) * (n : ℝ) ^ (-(3 / 4 : ℝ))) :
    eLpNorm (finiteComplexGaussianSum c (frequencyBand n)) (8 : ENNReal) coefficientMeasure ≤
      ENNReal.ofReal (bandMomentConstant L * (n : ℝ) ^ (-(1 / 4 : ℝ)) * d) := by
  have hC := (bandCoefficientConstant_pos hL).le
  have hsq := sum_sq_le_of_frequencyBand_bound hn c (bandCoefficientConstant L * d)
    (mul_nonneg hC hd) hc
  calc
    _ ≤ 2 * ENNReal.ofReal (3 * (bandCoefficientConstant L * d) *
        (n : ℝ) ^ (-(1 / 4 : ℝ))) * gaussianEightMoment :=
      eLpNorm_finiteComplexGaussianSum_le_of_sq _ _ _ (by positivity) hsq
    _ ≤ 2 * ENNReal.ofReal (3 * (bandCoefficientConstant L * d) *
        (n : ℝ) ^ (-(1 / 4 : ℝ))) * ENNReal.ofReal (gaussianEightMoment.toReal + 1) := by
      have hG : gaussianEightMoment ≤ ENNReal.ofReal (gaussianEightMoment.toReal + 1) := by
        calc
          _ = ENNReal.ofReal gaussianEightMoment.toReal :=
            (ENNReal.ofReal_toReal gaussianEightMoment_ne_top.ne).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)
      exact mul_le_mul_right hG _
    _ = _ := by
      rw [show (2 : ENNReal) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold bandMomentConstant
      ring

private lemma eLpNorm_gff_block_le {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    eLpNorm (fun g ↦ InfiniteVolume.gffPartialSum L g (2 * n) x -
      InfiniteVolume.gffPartialSum L g n x) (8 : ENNReal) coefficientMeasure ≤
      ENNReal.ofReal (bandMomentConstant L * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  simp_rw [gffPartialSum_sub_eq]
  simpa only [mul_one] using eLpNorm_band_sum_le hL hn (fourierCoefficient L x) 1
    zero_le_one (by
      simpa only [mul_one] using fun k hk ↦ norm_fourierCoefficient_le_band hL hn hk x)

private lemma eLpNorm_gff_block_increment_le {L : ℝ} (hL : 0 < L) {n : ℕ}
    (hn : 0 < n) (x y : ℝ) :
    eLpNorm (fun g ↦
      (InfiniteVolume.gffPartialSum L g (2 * n) x - InfiniteVolume.gffPartialSum L g n x) -
        (InfiniteVolume.gffPartialSum L g (2 * n) y - InfiniteVolume.gffPartialSum L g n y))
      (8 : ENNReal) coefficientMeasure ≤
      ENNReal.ofReal (bandMomentConstant L * (n : ℝ) ^ (-(1 / 4 : ℝ)) *
        |x - y| ^ (1 / 4 : ℝ)) := by
  simp_rw [gffPartialSum_increment_eq]
  exact eLpNorm_band_sum_le hL hn _ _ (by positivity)
    (fun k hk ↦ norm_fourierCoefficient_sub_le_band hL hn hk x y)

private def intervalBlock (L : ℝ) (n : ℕ) (R : ℝ) (g : ℤ → ℂ) : C(unitInterval, ℂ) :=
  ∑ k ∈ frequencyBand n, g k •
    (⟨fun t ↦ fourierCoefficient L (2 * R * (t : ℝ) - R) k, by
      unfold fourierCoefficient fourierPhase
      fun_prop⟩ : C(unitInterval, ℂ))

private lemma intervalBlock_apply (L : ℝ) (n : ℕ) (R : ℝ) (g : ℤ → ℂ)
    (t : unitInterval) :
    intervalBlock L n R g t =
      InfiniteVolume.gffPartialSum L g (2 * n) (2 * R * (t : ℝ) - R) -
        InfiniteVolume.gffPartialSum L g n (2 * R * (t : ℝ) - R) := by
  rw [gffPartialSum_sub_eq]
  simp only [intervalBlock, ContinuousMap.sum_apply, ContinuousMap.smul_apply,
    ContinuousMap.coe_mk, smul_eq_mul, finiteComplexGaussianSum]
  apply Finset.sum_congr rfl
  intro k _hk
  exact mul_comm _ _

private lemma continuous_intervalBlock (L : ℝ) (n : ℕ) (R : ℝ) :
    Continuous (intervalBlock L n R) := by
  unfold intervalBlock
  fun_prop

private lemma aestronglyMeasurable_intervalBlock (L : ℝ) (n : ℕ) (R : ℝ) :
    AEStronglyMeasurable (intervalBlock L n R) coefficientMeasure :=
  (continuous_intervalBlock L n R).stronglyMeasurable.aestronglyMeasurable

private lemma eLpNorm_intervalBlock_le {L : ℝ} (hL : 0 < L) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ), 0 < n → ∀ R : ℝ, 1 ≤ R →
      eLpNorm (intervalBlock L n R) 8 coefficientMeasure ≤
        ENNReal.ofReal (K * (2 * R) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 4 : ℝ))) := by
  obtain ⟨K, hK, hsup⟩ := unitInterval_supremum_moment_constant
  refine ⟨K * bandMomentConstant L, mul_pos hK (bandMomentConstant_pos hL), ?_⟩
  intro n hn R hR
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  let A : ℝ := bandMomentConstant L * (2 * R) ^ (1 / 4 : ℝ) *
    (n : ℝ) ^ (-(1 / 4 : ℝ))
  have hA : 0 < A := by
    dsimp [A]
    exact mul_pos (mul_pos (bandMomentConstant_pos hL) (by positivity)) (by positivity)
  have hbase : bandMomentConstant L * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ A := by
    have hpow : 1 ≤ (2 * R) ^ (1 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    dsimp [A]
    calc
      _ = bandMomentConstant L * 1 * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by ring
      _ ≤ _ := by gcongr; exact (bandMomentConstant_pos hL).le
  have hzero : eLpNorm (fun g ↦ intervalBlock L n R g 0) 8 coefficientMeasure ≤
      ENNReal.ofReal A := by
    simp_rw [intervalBlock_apply]
    exact (eLpNorm_gff_block_le hL hn _).trans (ENNReal.ofReal_le_ofReal hbase)
  have hinc (s t : unitInterval) (hst : s < t) :
      eLpNorm (fun g ↦ intervalBlock L n R g t - intervalBlock L n R g s)
        8 coefficientMeasure ≤ ENNReal.ofReal (A * ((t : ℝ) - s) ^ (1 / 4 : ℝ)) := by
    have hδ : 0 < (t : ℝ) - s := sub_pos.mpr hst
    have habs : |(2 * R * (t : ℝ) - R) - (2 * R * (s : ℝ) - R)| =
        (2 * R) * ((t : ℝ) - s) := by
      rw [show (2 * R * (t : ℝ) - R) - (2 * R * (s : ℝ) - R) =
        (2 * R) * ((t : ℝ) - s) by ring, abs_of_pos (by positivity)]
    simp_rw [intervalBlock_apply]
    apply (eLpNorm_gff_block_increment_le hL hn _ _).trans
    apply ENNReal.ofReal_le_ofReal
    rw [habs, Real.mul_rpow (by positivity) hδ.le]
    dsimp [A]
    exact le_of_eq (by ring)
  have h := hsup coefficientMeasure (intervalBlock L n R) A hA
    (aestronglyMeasurable_intervalBlock L n R) hzero hinc
  convert h using 1
  dsimp [A]
  congr 1
  ring

private lemma summable_dyadic_quarter_decay :
    Summable (fun j : ℕ ↦ ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hpos : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have hlt : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have h := summable_geometric_of_lt_one hpos hlt
  convert h using 1
  funext j
  rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),
    mul_comm (j : ℝ), Real.rpow_mul_natCast (by norm_num)]

private lemma ae_summable_intervalBlock {L : ℝ} (hL : 0 < L) :
    ∀ᵐ g ∂coefficientMeasure, ∀ r : ℕ,
      Summable (fun j : ℕ ↦ ‖intervalBlock L (2 ^ j) (r + 1) g‖) := by
  obtain ⟨K, _hK, hbound⟩ := eLpNorm_intervalBlock_le hL
  apply ae_all_iff.2
  intro r
  have hs : Summable (fun j : ℕ ↦
      K * (2 * ((r : ℝ) + 1)) ^ (1 / 4 : ℝ) *
        ((2 ^ j : ℕ) : ℝ) ^ (-(1 / 4 : ℝ))) :=
    summable_dyadic_quarter_decay.mul_left _
  apply summable_norm_of_tsum_eLpNorm_ne_top (by norm_num : (1 : ENNReal) ≤ 8)
  apply ne_of_lt
  apply lt_of_le_of_lt (tsum_le_tsum ?_) hs.tsum_ofReal_lt_top
  intro j
  exact hbound (2 ^ j) (by positivity) (r + 1) (by
    have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    linarith)

private def dyadicBlock (L : ℝ) (g : ℤ → ℂ) (j : ℕ) : C(ℝ, ℂ) :=
  InfiniteVolume.gffPartialSum L g (2 ^ (j + 1)) -
    InfiniteVolume.gffPartialSum L g (2 ^ j)

private lemma dyadicBlock_interval_bound (L : ℝ) (g : ℤ → ℂ) (j : ℕ) (R : ℝ)
    (hR : 0 < R) (x : ℝ) (hx : x ∈ Set.Icc (-R) R) :
    ‖dyadicBlock L g j x‖ ≤ ‖intervalBlock L (2 ^ j) R g‖ := by
  let t : unitInterval := ⟨(x + R) / (2 * R), by
    constructor
    · exact div_nonneg (by linarith [hx.1]) (by positivity)
    · exact (div_le_one (by positivity)).2 (by linarith [hx.2])⟩
  have heq : 2 * R * (t : ℝ) - R = x := by
    dsimp [t]
    field_simp
    ring
  have h := (intervalBlock L (2 ^ j) R g).norm_coe_le_norm t
  rw [intervalBlock_apply, heq] at h
  simpa only [dyadicBlock, ContinuousMap.sub_apply, pow_succ, mul_comm 2] using h

private lemma dyadicBlock_sum (L : ℝ) (g : ℤ → ℂ) (m : ℕ) (x : ℝ) :
    ∑ j ∈ Finset.range m, dyadicBlock L g j x =
      InfiniteVolume.gffPartialSum L g (2 ^ m) x - InfiniteVolume.gffPartialSum L g 1 x := by
  simp only [dyadicBlock, ContinuousMap.sub_apply]
  simpa only [pow_zero] using
    Finset.sum_range_sub (fun j : ℕ ↦ InfiniteVolume.gffPartialSum L g (2 ^ j) x) m

private lemma convergence_of_summable_intervalBlocks (L : ℝ) (g : ℤ → ℂ)
    (hg : ∀ r : ℕ, Summable (fun j : ℕ ↦ ‖intervalBlock L (2 ^ j) (r + 1) g‖)) :
    ∃ f : C(ℝ, ℂ), Tendsto (fun m : ℕ ↦ InfiniteVolume.gffPartialSum L g (2 ^ m))
      atTop (𝓝 f) := by
  let F : ℝ → ℂ := fun x ↦ ∑' j, dyadicBlock L g j x
  have huni (r : ℕ) :
      TendstoUniformlyOn (fun m x ↦ ∑ j ∈ Finset.range m, dyadicBlock L g j x) F atTop
        (Set.Icc (-((r : ℝ) + 1)) (r + 1)) :=
    tendstoUniformlyOn_tsum_nat (hg r) (fun j x hx ↦
      dyadicBlock_interval_bound L g j (r + 1) (by positivity) x hx)
  have hcont : Continuous F := by
    apply continuous_iff_continuousAt.2
    intro x
    obtain ⟨r, hr⟩ := exists_nat_gt |x|
    have hleft : -((r : ℝ) + 1) < x := by
      have := neg_abs_le x
      linarith
    have hright : x < (r : ℝ) + 1 := by
      have := le_abs_self x
      linarith
    apply ((huni r).continuousOn ?_).continuousAt (Icc_mem_nhds hleft hright)
    exact Filter.Frequently.of_forall fun m ↦
      (continuous_finsetSum _ (fun j _hj ↦ (dyadicBlock L g j).continuous)).continuousOn
  let f : C(ℝ, ℂ) := ⟨F, hcont⟩
  have hconv : Tendsto (fun m : ℕ ↦
      InfiniteVolume.gffPartialSum L g (2 ^ m) - InfiniteVolume.gffPartialSum L g 1)
      atTop (𝓝 f) := by
    apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro S hS
    obtain ⟨a, ha⟩ := hS.bddBelow
    obtain ⟨b, hb⟩ := hS.bddAbove
    obtain ⟨r, hr⟩ := exists_nat_gt (max (-a) b)
    have hsub : S ⊆ Set.Icc (-((r : ℝ) + 1)) (r + 1) := by
      intro x hx
      have hax := ha hx
      have hxb := hb hx
      have hma := le_max_left (-a) b
      have hmb := le_max_right (-a) b
      constructor <;> linarith
    have h := (huni r).mono hsub
    simpa only [dyadicBlock_sum, ContinuousMap.sub_apply, f, ContinuousMap.coe_mk] using h
  refine ⟨f + InfiniteVolume.gffPartialSum L g 1, ?_⟩
  simpa only [sub_add_cancel] using hconv.add
    (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ InfiniteVolume.gffPartialSum L g 1)
      atTop (𝓝 (InfiniteVolume.gffPartialSum L g 1)))

/-- The dyadic symmetric partial sums of the Gaussian free field converge almost surely
in the compact-open topology. -/
theorem gff_series_converges_ae (L : ℝ) (hL : 0 < L) :
    ∀ᵐ g ∂(Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian),
      ∃ f : C(ℝ, ℂ), Tendsto (fun m : ℕ ↦ gffPartialSum L g (2 ^ m)) atTop (𝓝 f) := by
  filter_upwards [ae_summable_intervalBlock hL] with g hg
  exact convergence_of_summable_intervalBlocks L g hg

end InfiniteVolume.GFF

end
