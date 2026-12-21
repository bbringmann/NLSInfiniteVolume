module

public import InfiniteVolume.Frozen.Defs.Gff
public import InfiniteVolume.Frozen.Defs.GibbsPotential
public import InfiniteVolume.Periodic.Sobolev
public import InfiniteVolume.Frozen.Defs.Gibbs
import InfiniteVolume.Probability.RandomBlocks
import InfiniteVolume.Probability.ComplexGaussian
import InfiniteVolume.Periodic.FreeField
import InfiniteVolume.Periodic.Bernstein
import InfiniteVolume.Gibbs.Basic
import InfiniteVolume.GFF.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.PSeries
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Periodic Gaussian and Gibbs measure estimates

Gaussian Sobolev and block bounds, Gibbs domination, and uniform Fourier convergence (Section 7
of `docs/notes/periodic-flow-strichartz.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `𝒵_L = ∫ e^{-V} dg_L` (§1.2). -/
noncomputable def gibbsZ (p L : ℝ) : ℝ := ∫ φ, Real.exp (-gibbsPotential p L φ) ∂gff L

private theorem gibbsPotential_nonneg_aux (p L : ℝ) (hp : 1 < p) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) : 0 ≤ gibbsPotential p L φ := by
  apply mul_nonneg (by positivity)
  apply intervalIntegral.integral_nonneg (by positivity : 0 ≤ 2 * Real.pi * L)
  intro x _
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- `μ_L ≤ 𝒵_L⁻¹ g_L` and `𝒵_L ∈ (0, 1]` (§1.2, via the frozen `gibbs_characterization`). -/
theorem gibbs_le_gff (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L) :
    0 < gibbsZ p L ∧ gibbsZ p L ≤ 1 ∧
      ∀ s : Set C(ℝ, ℂ), gibbs p L s ≤ ENNReal.ofReal (gibbsZ p L)⁻¹ * gff L s := by
  obtain ⟨_, Z, hZ, hZ1, hZe, hμ⟩ := gibbs_characterization p L hp hL
  have hZZ : Z = gibbsZ p L := hZe
  rw [hZZ] at hZ hZ1 hμ
  have := isProbabilityMeasure_gff L hL
  refine ⟨hZ, hZ1, fun s ↦ ?_⟩
  rw [hμ, withDensity_apply']
  calc
    _ ≤ ∫⁻ _ in s, ENNReal.ofReal (gibbsZ p L)⁻¹ ∂gff L := by
      apply lintegral_mono
      intro φ
      change ENNReal.ofReal ((gibbsZ p L)⁻¹ * Real.exp (-gibbsPotential p L φ)) ≤ _
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le), ENNReal.ofReal_inv_of_pos hZ]
      apply mul_le_of_le_one_right (by positivity)
      exact ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (gibbsPotential_nonneg_aux p L hp hL φ)))
    _ = _ := by rw [setLIntegral_const]

private theorem inv_one_sub_half_le_exp_aux (w : ℝ) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    (1 - w / 2)⁻¹ ≤ Real.exp w := by
  have hd : 0 < 1 - w / 2 := by linarith only [hw1]
  calc
    _ ≤ 1 + w := by
      apply (mul_le_mul_iff_left₀ hd).mp
      rw [inv_mul_cancel₀ hd.ne']
      nlinarith only [mul_nonneg hw (sub_nonneg.mpr hw1)]
    _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp w

private theorem finite_gaussian_exp_aux (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∀ k, w k ≤ 1) (S : Finset ℤ) :
    (∫⁻ g : ℤ → ℂ, ENNReal.ofReal (Real.exp (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2))
      ∂Measure.infinitePi (fun _ : ℤ ↦ stdComplexGaussian)) ≤
        ENNReal.ofReal (Real.exp (∑ k ∈ S, w k)) := by
  let X := fun k (z : ℂ) ↦ ENNReal.ofReal (Real.exp (w k / 4 * ‖z‖ ^ 2))
  have hm : ∀ k, Measurable (X k) := fun k ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (continuous_norm.measurable.pow_const 2)))
  have he : ∀ g : ℤ → ℂ,
      ENNReal.ofReal (Real.exp (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2)) = ∏ k ∈ S, X k (g k) := by
    intro g
    rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
    intro k _
    exact Real.exp_nonneg _
  simp_rw [he]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun S _
    (iIndepFun_infinitePi hm) (fun k ↦ (hm k).comp (measurable_pi_apply k))]
  have hi : ∀ k, (∫⁻ g : ℤ → ℂ, X k (g k)
      ∂Measure.infinitePi (fun _ : ℤ ↦ stdComplexGaussian)) =
      ENNReal.ofReal (1 - w k / 2)⁻¹ := by
    intro k
    have hmap := Measure.infinitePi_map_eval (fun _ : ℤ ↦ stdComplexGaussian) k
    rw [← lintegral_map (hm k) (measurable_pi_apply k), hmap]
    have h := lintegral_exp_mul_norm_sq_stdComplexGaussian (w k / 4)
      (by linarith only [hw1 k])
    convert h using 1
    congr 2
    ring
  simp_rw [hi]
  calc
    _ ≤ ∏ k ∈ S, ENNReal.ofReal (Real.exp (w k)) :=
      Finset.prod_le_prod fun k _ ↦ ENNReal.ofReal_le_ofReal
        (inv_one_sub_half_le_exp_aux (w k) (hw k) (hw1 k))
    _ = _ := by rw [← ENNReal.ofReal_prod_of_nonneg (fun k _ ↦ Real.exp_nonneg _),
      ← Real.exp_sum]

private noncomputable def gaussianExpSup_aux (w : ℤ → ℝ) (g : ℤ → ℂ) : ℝ≥0∞ :=
  ⨆ S : Finset ℤ, ENNReal.ofReal (Real.exp (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2))

private theorem lintegral_gaussianExpSup_aux (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (hw1 : ∀ k, w k ≤ 1) (hws : Summable w) :
    (∫⁻ g, gaussianExpSup_aux w g ∂Measure.infinitePi (fun _ : ℤ ↦ stdComplexGaussian)) ≤
      ENNReal.ofReal (Real.exp (∑' k, w k)) := by
  have hm : ∀ S : Finset ℤ, Measurable (fun g : ℤ → ℂ ↦
      ENNReal.ofReal (Real.exp (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2))) := by
    intro S
    fun_prop
  have hmono : Monotone (fun S : Finset ℤ ↦ fun g : ℤ → ℂ ↦
      ENNReal.ofReal (Real.exp (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2))) := by
    intro S T hST g
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    apply Finset.sum_le_sum_of_subset_of_nonneg hST
    intro k _ _
    exact mul_nonneg (div_nonneg (hw k) (by norm_num)) (sq_nonneg _)
  dsimp [gaussianExpSup_aux]
  rw [lintegral_iSup_directed_of_measurable hm hmono.directed_le]
  apply iSup_le
  intro S
  exact (finite_gaussian_exp_aux w hw hw1 S).trans
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (hws.sum_le_tsum S (fun k _ ↦ hw k))))

private theorem energy_le_gaussianExpSup_aux (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (g : ℤ → ℂ) :
    (∑' k, ENNReal.ofReal (w k * ‖g k‖ ^ 2)) ≤ 4 * gaussianExpSup_aux w g := by
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  have hsn : ∀ k ∈ S, 0 ≤ w k * ‖g k‖ ^ 2 := fun k _ ↦ mul_nonneg (hw k) (sq_nonneg _)
  rw [← ENNReal.ofReal_sum_of_nonneg hsn]
  calc
    _ ≤ ENNReal.ofReal (4 * Real.exp (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2)) := by
      apply ENNReal.ofReal_le_ofReal
      have he := Real.add_one_le_exp (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2)
      have hs : (∑ k ∈ S, w k * ‖g k‖ ^ 2) =
          4 * (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      linarith only [he, hs]
    _ = 4 * ENNReal.ofReal (Real.exp (∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2)) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      norm_num
    _ ≤ _ := mul_le_mul_right (le_iSup (fun T : Finset ℤ ↦
      ENNReal.ofReal (Real.exp (∑ k ∈ T, w k / 4 * ‖g k‖ ^ 2))) S) 4

private theorem exp_energy_le_gaussianExpSup_aux (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (g : ℤ → ℂ) (hE : (∑' k, ENNReal.ofReal (w k * ‖g k‖ ^ 2)) ≠ ⊤) :
    ENNReal.ofReal (Real.exp ((∑' k, ENNReal.ofReal (w k * ‖g k‖ ^ 2)).toReal / 4)) ≤
      gaussianExpSup_aux w g := by
  have hs := ENNReal.hasSum_toReal hE
  have hnn : ∀ k, 0 ≤ w k * ‖g k‖ ^ 2 := fun k ↦ mul_nonneg (hw k) (sq_nonneg _)
  simp only [ENNReal.toReal_ofReal (hnn _)] at hs
  have hts : (∑' k, ENNReal.ofReal (w k * ‖g k‖ ^ 2)).toReal = ∑' k, w k * ‖g k‖ ^ 2 := by
    rw [ENNReal.tsum_toReal_eq (fun _ ↦ ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (hnn _)]
  rw [hts]
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp (hs.div_const 4))
  apply le_of_tendsto ht
  apply Filter.Eventually.of_forall
  intro S
  have he : (∑ k ∈ S, w k * ‖g k‖ ^ 2 / 4) = ∑ k ∈ S, w k / 4 * ‖g k‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro k _
    ring
  change ENNReal.ofReal (Real.exp (∑ k ∈ S, w k * ‖g k‖ ^ 2 / 4)) ≤ _
  rw [he]
  exact le_iSup (fun T : Finset ℤ ↦
    ENNReal.ofReal (Real.exp (∑ k ∈ T, w k / 4 * ‖g k‖ ^ 2))) S

private theorem one_le_jp_aux (x : ℝ) : 1 ≤ jp x := by
  rw [jp, Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith only [sq_nonneg x]

private theorem summable_jp_aux (L : ℝ) (hL : 0 < L) (b : ℝ) (hb : 1 < b) :
    Summable (fun k : ℤ ↦ jp ((k : ℝ) / L) ^ (-b)) := by
  apply ((Real.summable_abs_int_rpow hb).div_const (L ^ (-b))).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg
    (show 0 ≤ jp ((k : ℝ) / L) ^ (-b) from Real.rpow_nonneg (Real.sqrt_nonneg _) _)]
  have hkn : (k : ℝ) / L ≠ 0 := div_ne_zero (Int.cast_ne_zero.mpr hk) hL.ne'
  have hbase : |(k : ℝ) / L| ≤ jp ((k : ℝ) / L) := by
    rw [jp, ← Real.sqrt_sq_eq_abs ((k : ℝ) / L)]
    apply Real.sqrt_le_sqrt
    linarith only [sq_nonneg ((k : ℝ) / L)]
  have h := Real.rpow_le_rpow_of_nonpos (z := -b) (abs_pos.mpr hkn) hbase (by linarith only [hb])
  rw [abs_div, abs_of_pos hL, Real.div_rpow (abs_nonneg _) hL.le] at h
  exact h

private theorem measurable_gaussianExpSup_aux (w : ℤ → ℝ) : Measurable (gaussianExpSup_aux w) := by
  apply Measurable.iSup
  intro S
  fun_prop

private theorem continuous_scaledCoeffVec_aux (L : ℝ) : Continuous (scaledCoeffVec L) :=
  continuous_pi fun k ↦ continuous_const.mul (continuous_coeff L k)

private theorem scaled_energy_aux (L : ℝ) (φ : C(ℝ, ℂ)) :
    (∑' (k : ℤ), ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma - 2) *
      ‖scaledCoeffVec L φ k‖ ^ 2)) = sobolevNorm L sigma φ ^ 2 := by
  have hp (k : ℤ) : 0 < jp ((k : ℝ) / L) := lt_of_lt_of_le zero_lt_one (one_le_jp_aux _)
  have he (k : ℤ) : jp ((k : ℝ) / L) ^ (2 * sigma - 2) * jp ((k : ℝ) / L) ^ 2 =
      jp ((k : ℝ) / L) ^ (2 * sigma) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (hp k)]
    congr 1
    norm_num
  have hterm (k : ℤ) : ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma - 2) *
      ‖scaledCoeffVec L φ k‖ ^ 2) =
      ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖coeff L k φ‖ₑ ^ 2 := by
    rw [scaledCoeffVec, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp k),
      mul_pow, ← mul_assoc, he]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hp k).le _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [hterm]
  rw [sobolevNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private theorem gff_sobolev_moment_aux (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ (∀ᵐ φ : C(ℝ, ℂ) ∂gff L, sobolevNorm L sigma φ < ⊤) ∧
      ∫⁻ φ, ENNReal.ofReal (Real.exp ((sobolevNorm L sigma φ).toReal ^ 2 / 4)) ∂gff L ≤
        ENNReal.ofReal C := by
  let w := fun k : ℤ ↦ jp ((k : ℝ) / L) ^ (2 * sigma - 2)
  have hw : ∀ k, 0 ≤ w k := fun k ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hw1 : ∀ k, w k ≤ 1 := by
    intro k
    exact Real.rpow_le_one_of_one_le_of_nonpos (one_le_jp_aux _)
      (by norm_num [sigma])
  have hws : Summable w := by
    convert summable_jp_aux L hL (9 / 8) (by norm_num) using 1
    norm_num [w, sigma]
  let U := fun φ : C(ℝ, ℂ) ↦ gaussianExpSup_aux w (scaledCoeffVec L φ)
  have hUm : Measurable U := (measurable_gaussianExpSup_aux w).comp
    (continuous_scaledCoeffVec_aux L).measurable
  have hi : (∫⁻ φ, U φ ∂gff L) ≤ ENNReal.ofReal (Real.exp (∑' k, w k)) := by
    rw [← lintegral_map (measurable_gaussianExpSup_aux w)
      (continuous_scaledCoeffVec_aux L).measurable, map_scaledCoeffVec_gff L hL]
    exact lintegral_gaussianExpSup_aux w hw hw1 hws
  have hUf : ∀ᵐ φ ∂gff L, U φ < ⊤ := ae_lt_top hUm (lt_of_le_of_lt hi ENNReal.ofReal_lt_top).ne
  have hfinite : ∀ᵐ φ : C(ℝ, ℂ) ∂gff L, sobolevNorm L sigma φ < ⊤ := by
    filter_upwards [hUf] with φ hφ
    have hE := energy_le_gaussianExpSup_aux w hw (scaledCoeffVec L φ)
    rw [scaled_energy_aux] at hE
    have hpow : sobolevNorm L sigma φ ^ 2 < ⊤ := lt_of_le_of_lt hE
      (ENNReal.mul_lt_top (by norm_num) hφ)
    by_contra h
    have he : sobolevNorm L sigma φ = ⊤ := top_unique (not_lt.mp h)
    norm_num [he] at hpow
  refine ⟨Real.exp (∑' k, w k), Real.exp_pos _, hfinite, ?_⟩
  apply le_trans (lintegral_mono_ae ?_) hi
  filter_upwards [hfinite] with φ hφ
  have hE : (∑' k, ENNReal.ofReal (w k * ‖scaledCoeffVec L φ k‖ ^ 2)) ≠ ⊤ := by
    rw [scaled_energy_aux]
    finiteness
  have h := exp_energy_le_gaussianExpSup_aux w hw (scaledCoeffVec L φ) hE
  rw [scaled_energy_aux, ENNReal.toReal_pow] at h
  exact h

private theorem sobolevNorm_proj_le_aux (L : ℝ) (hL : 0 < L) (N : ℝ) (φ : C(ℝ, ℂ)) :
    sobolevNorm L sigma (proj L N φ) ≤ sobolevNorm L sigma φ := by
  classical
  apply ENNReal.rpow_le_rpow _ (by norm_num)
  apply tsum_le_tsum
  intro k
  change ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) *
    ‖coeff L k (synthB L (modes L N) (fun j ↦ coeff L j φ))‖ₑ ^ 2 ≤ _
  rw [coeff_synthB L hL]
  split_ifs
  · exact le_rfl
  · simp only [enorm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, zero_le]

private theorem exp_square_tail_aux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : Ω → ℝ≥0∞) (hf : Measurable f) (hfin : ∀ᵐ x ∂μ, f x < ⊤)
    (C : ℝ) (hC : 0 ≤ C)
    (hi : (∫⁻ x, ENNReal.ofReal (Real.exp ((f x).toReal ^ 2 / 4)) ∂μ) ≤ ENNReal.ofReal C)
    (K : ℝ) (hK : 0 ≤ K) :
    μ {x | ENNReal.ofReal K < f x} ≤ ENNReal.ofReal (C * Real.exp (-(K ^ 2 / 4))) := by
  have hm : Measurable (fun x ↦ ENNReal.ofReal (Real.exp ((f x).toReal ^ 2 / 4))) := by
    fun_prop
  have hsub : {x | ENNReal.ofReal K < f x} ≤ᵐ[μ]
      {x | ENNReal.ofReal (Real.exp (K ^ 2 / 4)) ≤
        ENNReal.ofReal (Real.exp ((f x).toReal ^ 2 / 4))} := by
    filter_upwards [hfin] with x hx
    intro h
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have hlt := (ENNReal.ofReal_lt_iff_lt_toReal hK hx.ne).mp h
    nlinarith only [hlt, hK, ENNReal.toReal_nonneg (a := f x)]
  calc
    _ ≤ _ := measure_mono_ae hsub
    _ ≤ _ := meas_ge_le_lintegral_div hm.aemeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal C / ENNReal.ofReal (Real.exp (K ^ 2 / 4)) :=
      ENNReal.div_le_div_right hi _
    _ = _ := by
      rw [Real.exp_neg, ENNReal.ofReal_mul hC, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]
      rfl

/-- Lemma 7.1 for `g_L` (the exponential moment); `C_G` depends only on `L`. -/
theorem gff_tail_sobolevNorm (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ (∀ᵐ φ : C(ℝ, ℂ) ∂gff L, sobolevNorm L sigma φ < ⊤) ∧
      ∫⁻ φ, ENNReal.ofReal (Real.exp ((sobolevNorm L sigma φ).toReal ^ 2 / 4)) ∂gff L ≤
        ENNReal.ofReal C ∧
      ∀ K : ℝ, 0 ≤ K →
        gff L {φ : C(ℝ, ℂ) | ENNReal.ofReal K < sobolevNorm L sigma φ} ≤
            ENNReal.ofReal (C * Real.exp (-(K ^ 2 / 4))) ∧
        ∀ N : ℝ, gff L {φ | ENNReal.ofReal K < sobolevNorm L sigma (proj L N φ)} ≤
            ENNReal.ofReal (C * Real.exp (-(K ^ 2 / 4))) := by
  obtain ⟨C, hC, hf, hi⟩ := gff_sobolev_moment_aux L hL
  refine ⟨C, hC, hf, hi, fun K hK ↦ ?_⟩
  have ht := exp_square_tail_aux (gff L) (fun φ : C(ℝ, ℂ) ↦ sobolevNorm L sigma φ)
    (measurable_sobolevNorm L sigma) hf C hC.le hi K hK
  refine ⟨ht, fun N ↦ ?_⟩
  apply le_trans (measure_mono ?_) ht
  intro φ hφ
  exact hφ.trans_le (sobolevNorm_proj_le_aux L hL N φ)

/-- Lemma 7.1 for `μ_L` (transfer of the tail); `C` depends on `p, L`. -/
theorem gibbs_tail_sobolevNorm (p : ℝ) (hp : 1 < p) (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧
      (∀ᵐ φ : C(ℝ, ℂ) ∂gibbs p L,
        Function.Periodic φ (2 * Real.pi * L) ∧ sobolevNorm L sigma φ < ⊤) ∧
      ∀ K : ℝ, 0 ≤ K → gibbs p L {φ : C(ℝ, ℂ) | ENNReal.ofReal K < sobolevNorm L sigma φ} ≤
        ENNReal.ofReal (C * Real.exp (-(K ^ 2 / 4))) := by
  obtain ⟨C, hC, hf, _, ht⟩ := gff_tail_sobolevNorm L hL
  obtain ⟨hZ, _, hdom⟩ := gibbs_le_gff p hp L hL
  have hAC : gibbs p L ≪ gff L := by
    obtain ⟨_, Z, _, _, _, hμ⟩ := gibbs_characterization p L hp hL
    rw [hμ]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨(gibbsZ p L)⁻¹ * C, mul_pos (inv_pos.mpr hZ) hC,
    (ae_periodic_gibbs p L hp hL).and (hAC.ae_le hf), fun K hK ↦ ?_⟩
  calc
    _ ≤ _ := hdom _
    _ ≤ ENNReal.ofReal (gibbsZ p L)⁻¹ *
        ENNReal.ofReal (C * Real.exp (-(K ^ 2 / 4))) :=
      mul_le_mul_right (ht K hK).1 _
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ.le)]
      congr 1
      ring

private theorem complex_sum_tail_aux (S : Finset ℤ) (c : ℤ → ℂ) (B : ℝ) (_hB : 0 < B)
    (hvB : (∑ k ∈ S, ‖c k‖ ^ 2) ≤ B) (lam : ℝ) (hlam : 0 < lam) :
    (Measure.infinitePi (fun _ : ℤ ↦ stdComplexGaussian))
      {g | lam < ‖∑ k ∈ S, c k * g k‖} ≤
      ENNReal.ofReal (4 * Real.exp (-(lam ^ 2 / (8 * B)))) := by
  classical
  let P : Measure (ℤ → ℂ) := Measure.infinitePi fun _ : ℤ ↦ stdComplexGaussian
  let Z := fun g : ℤ → ℂ ↦ ∑ k ∈ S, c k * g k
  let v : NNReal := ∑ k ∈ S, ‖c k‖₊ ^ 2
  have hvc : (v : ℝ) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    simp only [v, NNReal.coe_sum, NNReal.coe_pow, coe_nnnorm]
  by_cases hv : v = 0
  · have hzero : ∀ g, Z g = 0 := by
      intro g
      apply Finset.sum_eq_zero
      intro k hk
      have hk0 : ‖c k‖₊ ^ 2 = 0 := by
        apply le_antisymm _ (by positivity)
        exact (Finset.single_le_sum (fun j _ ↦ by positivity) hk).trans_eq hv
      have hc0 : c k = 0 := nnnorm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
      rw [hc0, zero_mul]
    change P {g | lam < ‖Z g‖} ≤ _
    simp only [hzero, norm_zero, not_lt.mpr hlam.le, Set.ofPred_false, measure_empty, zero_le]
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hset : MeasurableSet {y : ℝ | lam / 2 < |y|} :=
    isOpen_lt continuous_const continuous_abs |>.measurableSet
  have hmre : Measurable (fun g ↦ (Z g).re) := by fun_prop
  have hmim : Measurable (fun g ↦ (Z g).im) := by fun_prop
  have hmaps := map_re_sum_infinitePi S c
  have hre : P {g | lam / 2 < |(Z g).re|} ≤
      ENNReal.ofReal (2 * Real.exp (-((lam / 2) ^ 2 / (2 * v)))) := by
    change P ((fun g ↦ (Z g).re) ⁻¹' {y : ℝ | lam / 2 < |y|}) ≤ _
    rw [← Measure.map_apply (μ := P) hmre hset, hmaps.1]
    exact gaussianReal_abs_gt_le v hv (lam / 2) (by positivity)
  have him : P {g | lam / 2 < |(Z g).im|} ≤
      ENNReal.ofReal (2 * Real.exp (-((lam / 2) ^ 2 / (2 * v)))) := by
    change P ((fun g ↦ (Z g).im) ⁻¹' {y : ℝ | lam / 2 < |y|}) ≤ _
    rw [← Measure.map_apply (μ := P) hmim hset, hmaps.2]
    exact gaussianReal_abs_gt_le v hv (lam / 2) (by positivity)
  have hexp : Real.exp (-((lam / 2) ^ 2 / (2 * v))) ≤
      Real.exp (-(lam ^ 2 / (8 * B))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    calc
      _ = (lam / 2) ^ 2 / (2 * B) := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (by rw [hvc]; linarith only [hvB])
  calc
    _ ≤ P ({g | lam / 2 < |(Z g).re|} ∪ {g | lam / 2 < |(Z g).im|}) := by
      apply measure_mono
      intro g hg
      change lam < ‖Z g‖ at hg
      by_contra h
      have hh := not_or.mp h
      have hr : |(Z g).re| ≤ lam / 2 := not_lt.mp hh.1
      have hi : |(Z g).im| ≤ lam / 2 := not_lt.mp hh.2
      have hn := Complex.norm_le_abs_re_add_abs_im (Z g)
      linarith only [hg, hr, hi, hn]
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hre him
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (8 * B)))) +
        ENNReal.ofReal (2 * Real.exp (-(lam ^ 2 / (8 * B)))) := by
      exact add_le_add (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (by norm_num)))
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp (by norm_num)))
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

private theorem norm_mode_sq_aux (L : ℝ) (hL : 0 < L) (k : ℤ) (x : ℝ) :
    ‖mode L k x‖ ^ 2 = (2 * Real.pi * L)⁻¹ := by
  simp only [mode, ContinuousMap.coe_mk, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_exp_ofReal_mul_I, mul_one, sq_abs]
  rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ 2 * Real.pi * L)]
  norm_num
  rw [Real.rpow_neg_one]
  ring

private theorem block_jp_lower_aux (L : ℝ) (hL : 0 < L) (j : ℕ) (k : ℤ)
    (hk : k ∈ blockModes L j) : (2 : ℝ) ^ j / 2 ≤ jp ((k : ℝ) / L) := by
  cases j with
  | zero => exact (by norm_num : (2 : ℝ) ^ 0 / 2 ≤ 1).trans (one_le_jp_aux _)
  | succ n =>
      have h := ((mem_blockModes L hL (n + 1) k (by omega)).mp hk).1
      have hbase : |(k : ℝ) / L| ≤ jp ((k : ℝ) / L) := by
        rw [jp, ← Real.sqrt_sq_eq_abs ((k : ℝ) / L)]
        exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg ((k : ℝ) / L)])
      calc
        (2 : ℝ) ^ (n + 1) / 2 = 2 ^ n := by rw [pow_succ]; ring
        _ ≤ |(k : ℝ) / L| := by simpa only [Nat.add_sub_cancel] using h
        _ ≤ _ := hbase

private theorem block_variance_aux (L : ℝ) (hL : 0 < L) (j : ℕ) (x : ℝ) :
    (∑ k ∈ blockModes L j, ‖mode L k x / (jp ((k : ℝ) / L) : ℂ)‖ ^ 2) ≤
      (4 * (L + 1) / (Real.pi * L)) / (2 : ℝ) ^ j := by
  have hP : 0 < 2 * Real.pi * L := by positivity
  have hM : 0 < (2 : ℝ) ^ j := by positivity
  have hA : 0 ≤ (2 * Real.pi * L)⁻¹ := inv_nonneg.mpr hP.le
  have hpoint : ∀ k ∈ blockModes L j,
      ‖mode L k x / (jp ((k : ℝ) / L) : ℂ)‖ ^ 2 ≤
        (2 * Real.pi * L)⁻¹ * (4 / ((2 : ℝ) ^ j) ^ 2) := by
    intro k hk
    have hp : 0 < jp ((k : ℝ) / L) := lt_of_lt_of_le zero_lt_one (one_le_jp_aux _)
    have hlo := block_jp_lower_aux L hL j k hk
    have hrec : 1 / jp ((k : ℝ) / L) ^ 2 ≤ 4 / ((2 : ℝ) ^ j) ^ 2 := by
      apply (div_le_div_iff₀ (sq_pos_of_pos hp) (sq_pos_of_pos hM)).mpr
      have hprod := mul_nonneg (sub_nonneg.mpr hlo)
        (show 0 ≤ jp ((k : ℝ) / L) + (2 : ℝ) ^ j / 2 by positivity)
      nlinarith only [hprod]
    rw [norm_div, div_pow, norm_mode_sq_aux L hL, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simpa only [one_div, div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hrec hA
  calc
    _ ≤ ∑ _k ∈ blockModes L j, (2 * Real.pi * L)⁻¹ * (4 / ((2 : ℝ) ^ j) ^ 2) :=
      Finset.sum_le_sum hpoint
    _ = ((blockModes L j).card : ℝ) *
        ((2 * Real.pi * L)⁻¹ * (4 / ((2 : ℝ) ^ j) ^ 2)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ (j + 1) * (L + 1) *
        ((2 * Real.pi * L)⁻¹ * (4 / ((2 : ℝ) ^ j) ^ 2)) :=
      mul_le_mul_of_nonneg_right (card_blockModes_le L hL j) (by positivity)
    _ = _ := by
      rw [pow_succ]
      field_simp

private theorem block_scaled_sum_aux (L : ℝ) (k : ℕ) (x : ℝ) (φ : C(ℝ, ℂ)) :
    blockProj L k φ x = ∑ n ∈ blockModes L k,
      (mode L n x / (jp ((n : ℝ) / L) : ℂ)) * scaledCoeffVec L φ n := by
  change synthB L (blockModes L k) (fun n ↦ coeff L n φ) x = _
  simp only [synthB, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    modeB, BoundedContinuousFunction.coe_ofNormedAddCommGroup, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro n _
  have hp : (jp ((n : ℝ) / L) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_jp_aux _)))
  dsimp [scaledCoeffVec]
  field_simp

/-- Lemma 7.2 (pointwise Gaussian tail); `C_*` depends only on `L`. -/
theorem gff_tail_blockProj (L : ℝ) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (j : ℕ) (x lam : ℝ), 0 < lam →
      gff L {φ | lam < ‖blockProj L j φ x‖} ≤
        ENNReal.ofReal (4 * Real.exp (-(lam ^ 2 * 2 ^ j / C))) := by
  let D := 4 * (L + 1) / (Real.pi * L)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨8 * D, by positivity, fun j x lam hlam ↦ ?_⟩
  let c := fun k : ℤ ↦ mode L k x / (jp ((k : ℝ) / L) : ℂ)
  have hm : MeasurableSet {g : ℤ → ℂ | lam < ‖∑ k ∈ blockModes L j, c k * g k‖} := by
    apply measurableSet_lt measurable_const
    fun_prop
  have he : {φ : C(ℝ, ℂ) | lam < ‖blockProj L j φ x‖} =
      (scaledCoeffVec L) ⁻¹' {g : ℤ → ℂ | lam < ‖∑ k ∈ blockModes L j, c k * g k‖} := by
    ext φ
    change (lam < ‖blockProj L j φ x‖) ↔ _
    rw [block_scaled_sum_aux]
    rfl
  rw [he, ← Measure.map_apply (μ := gff L) (continuous_scaledCoeffVec_aux L).measurable hm,
    map_scaledCoeffVec_gff L hL]
  have ht := complex_sum_tail_aux (blockModes L j) c (D / (2 : ℝ) ^ j)
    (by positivity) (block_variance_aux L hL j x) lam hlam
  convert ht using 1
  congr 3
  field_simp

private theorem proj_eq_sum_blocks_aux (L : ℝ) (hL : 0 < L) (m : ℕ) (φ : C(ℝ, ℂ)) :
    synthB L (modes L (2 ^ m)) (fun k ↦ coeff L k φ) =
      ∑ j ∈ Finset.range (m + 1), synthB L (blockModes L j) (fun k ↦ coeff L k φ) := by
  classical
  obtain ⟨he, hd⟩ := modes_pow_eq_biUnion L hL m
  unfold synthB
  conv_lhs => rw [he, Finset.sum_biUnion hd]

private theorem tendstoUniformly_proj_of_summable_aux (L : ℝ) (hL : 0 < L)
    (φ : C(ℝ, ℂ)) (hφp : Function.Periodic φ (2 * Real.pi * L))
    (hs : (∑' j, ⨆ x, ‖blockProj L j φ x‖ₑ) < ⊤) :
    TendstoUniformly (fun m : ℕ ↦ ⇑(proj L (2 ^ m) φ)) ⇑φ atTop := by
  let F := fun j ↦ synthB L (blockModes L j) (fun k ↦ coeff L k φ)
  have hsn : Summable (fun j ↦ ‖F j‖) := by
    have hsn' : (∑' j, ‖F j‖ₑ) ≠ ⊤ := by
      simp only [BoundedContinuousFunction.enorm_eq_iSup_enorm]
      exact hs.ne
    have h := ENNReal.summable_toReal hsn'
    simpa only [toReal_enorm] using h
  have hsum : Summable F := hsn.of_norm
  let f := ∑' j, F j
  have ht : Tendsto (fun m ↦ ∑ j ∈ Finset.range (m + 1), F j) atTop (𝓝 f) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hU : TendstoUniformly (fun m ↦ ⇑(proj L (2 ^ m) φ)) f atTop := by
    have hU := BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp ht
    dsimp [F] at hU
    simp_rw [← proj_eq_sum_blocks_aux L hL] at hU
    exact hU
  have hfp : Function.Periodic (f : ℝ → ℂ) (2 * Real.pi * L) := by
    intro x
    have hp : ∀ m : ℕ, proj L (2 ^ m) φ (x + 2 * Real.pi * L) = proj L (2 ^ m) φ x :=
      fun m ↦ periodic_synthB L hL _ _ x
    exact tendsto_nhds_unique (hU.tendsto_at (x + 2 * Real.pi * L))
      ((hU.tendsto_at x).congr (fun m ↦ (hp m).symm))
  have hC : Tendsto (fun m ↦ proj L (2 ^ m) φ) atTop (𝓝 f.toContinuousMap) :=
    ContinuousMap.tendsto_of_tendstoLocallyUniformly hU.tendstoLocallyUniformly
  have hcoeff : ∀ k : ℤ, coeff L k f = coeff L k φ := by
    intro k
    have he : ∀ᶠ m : ℕ in atTop, coeff L k (proj L (2 ^ m) φ) = coeff L k φ := by
      have hp := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
      filter_upwards [hp.eventually (eventually_gt_atTop |(k : ℝ) / L|)] with m hm
      change coeff L k (synthB L (modes L (2 ^ m)) (fun n ↦ coeff L n φ)) = _
      rw [coeff_synthB L hL, ite_eq_left ((mem_modes L _ hL k).mpr hm)]
    exact tendsto_nhds_unique ((continuous_coeff L k).tendsto f.toContinuousMap |>.comp hC)
      (tendsto_const_nhds.congr' (he.mono fun m hm ↦ hm.symm))
  have he := eq_of_coeff_eq L hL f φ f.continuous φ.continuous hfp hφp hcoeff
  rw [he] at hU
  exact hU

private theorem block_frequency_upper_aux (L : ℝ) (hL : 0 < L) (j : ℕ) :
    ∀ k ∈ blockModes L j, |(k : ℝ) / L| < (2 : ℝ) ^ j := by
  intro k hk
  cases j with
  | zero => exact (mem_modes L 1 hL k).mp hk
  | succ n => exact ((mem_blockModes L hL (n + 1) k (by omega)).mp hk).2

private theorem dyadic_sqrt_aux (j : ℕ) :
    (2 : ℝ) ^ j * Real.sqrt ((2 : ℝ) ^ j) = (2 : ℝ) ^ ((3 / 2 : ℝ) * j) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  ring

private theorem block_deriv_bound_aux (L : ℝ) (hL : 0 < L) (φ : C(ℝ, ℂ))
    (hp : Function.Periodic φ (2 * Real.pi * L)) (j : ℕ) (x : ℝ) :
    ‖deriv (blockProj L j φ) x‖ ≤
      ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * (L + 1)) *
        Real.sqrt (∫ y in (0 : ℝ)..2 * Real.pi * L, ‖φ y‖ ^ 2)) *
          (2 : ℝ) ^ ((3 / 2 : ℝ) * j) := by
  have hs := hasSum_norm_coeff_sq L hL φ φ.continuous hp
  have hsum : (∑ k ∈ blockModes L j, ‖coeff L k φ‖ ^ 2) ≤
      ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖φ y‖ ^ 2 := by
    exact (hs.summable.sum_le_tsum _ (fun k _ ↦ sq_nonneg _)).trans_eq hs.tsum_eq
  have hcard : ((blockModes L j).card : ℝ) ≤ 2 * (L + 1) * (2 : ℝ) ^ j := by
    convert card_blockModes_le L hL j using 1
    rw [pow_succ]
    ring
  have hd := norm_deriv_synthB_le L hL ((2 : ℝ) ^ j) (one_le_pow₀ (by norm_num))
    (blockModes L j) (block_frequency_upper_aux L hL j) (fun k ↦ coeff L k φ) x
  change ‖deriv (synthB L (blockModes L j) (fun k ↦ coeff L k φ)) x‖ ≤ _
  calc
    _ ≤ _ := hd
    _ ≤ (2 : ℝ) ^ j * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
        Real.sqrt (2 * (L + 1) * (2 : ℝ) ^ j) *
          Real.sqrt (∫ y in (0 : ℝ)..2 * Real.pi * L, ‖φ y‖ ^ 2) := by
      gcongr
    _ = _ := by
      rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * (L + 1))]
      rw [← dyadic_sqrt_aux j]
      ring

/-- Lemma 7.2, summability and uniform convergence (an instance of I7). -/
theorem ae_tendstoUniformly_proj (L : ℝ) (hL : 0 < L) :
    ∀ᵐ φ : C(ℝ, ℂ) ∂gff L, (∑' j, ⨆ x, ‖blockProj L j φ x‖ₑ) < ⊤ ∧
      TendstoUniformly (fun m : ℕ ↦ ⇑(proj L (2 ^ m) φ)) ⇑φ atTop := by
  have := isProbabilityMeasure_gff L hL
  have hP : 0 < 2 * Real.pi * L := by positivity
  obtain ⟨C, hC, htail⟩ := gff_tail_blockProj L hL
  let R := fun φ : C(ℝ, ℂ) ↦
    (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt (2 * (L + 1)) *
      Real.sqrt (∫ y in (0 : ℝ)..2 * Real.pi * L, ‖φ y‖ ^ 2)
  have hR : ∀ φ, 0 ≤ R φ := fun φ ↦ by dsimp [R]; positivity
  let X := fun j (φ : C(ℝ, ℂ)) (z : ℝ × ℝ) ↦ blockProj L j φ z.2
  have hmod : ∀ᵐ φ : C(ℝ, ℂ) ∂gff L, ∀ k : ℕ, ∀ t ∈ Set.Icc (-(0 : ℝ)) 0,
      ∀ s ∈ Set.Icc (-(0 : ℝ)) 0, ∀ x ∈ Set.Icc 0 (2 * Real.pi * L),
      ∀ y ∈ Set.Icc 0 (2 * Real.pi * L), |t - s| ≤ 1 →
        ‖X k φ (t, x) - X k φ (s, y)‖ ≤
          R φ * (2 : ℝ) ^ ((3 / 2 : ℝ) * k) * (|t - s| ^ (1 : ℝ) + |x - y|) := by
    filter_upwards [ae_periodic_gff L hL] with φ hp
    intro k t _ s _ x _ y _ _
    have hd := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ (hasDerivAt_synthB L (blockModes L k)
        (fun n ↦ coeff L n φ) z).differentiableAt)
      (fun z _ ↦ block_deriv_bound_aux L hL φ hp k z) (Set.mem_univ y) (Set.mem_univ x)
    change ‖blockProj L k φ x - blockProj L k φ y‖ ≤ _
    apply le_trans hd
    rw [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  have ht : ∀ k : ℕ, ∀ t ∈ Set.Icc (-(0 : ℝ)) 0,
      ∀ x ∈ Set.Icc 0 (2 * Real.pi * L), ∀ lam : ℝ, 0 < lam →
        gff L {φ | lam < ‖X k φ (t, x)‖} ≤
          ENNReal.ofReal ((C + 4) * Real.exp (-(lam ^ 2 * (2 : ℝ) ^ k / (C + 4)))) := by
    intro k t _ x _ lam hlam
    apply (htail k x lam hlam).trans
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul (by linarith only [hC]) _ (by positivity) (by positivity)
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact div_le_div_of_nonneg_left (by positivity) hC (by linarith)
  have hsum := ae_tsum_iSup_blocks_lt_top (gff L) 0 (2 * Real.pi * L) (3 / 2) 1 (C + 4)
    (by norm_num) hP (by norm_num) (by norm_num) (by norm_num) (by positivity) X R hmod ht
  filter_upwards [hsum, ae_periodic_gff L hL] with φ hφ hp
  have hfin : (∑' j, ⨆ x, ‖blockProj L j φ x‖ₑ) < ⊤ := by
    apply lt_of_le_of_lt (tsum_le_tsum (fun j ↦ ?_)) hφ
    apply iSup_le
    intro x
    have hper : Function.Periodic (fun y ↦ blockProj L j φ y) (2 * Real.pi * L) :=
      periodic_synthB L hL _ _
    obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ hP x
    rw [he]
    exact le_iSup_of_le (0 : ℝ) (le_iSup_of_le (by simp only [neg_zero, Set.mem_Icc,
      le_refl, and_self] : (0 : ℝ) ∈ Set.Icc (-(0 : ℝ)) 0)
      (le_iSup_of_le y (le_iSup_of_le ⟨hy.1, hy.2.le⟩ le_rfl)))
  exact ⟨hfin, tendstoUniformly_proj_of_summable_aux L hL φ hp hfin⟩

end InfiniteVolume.Periodic

end
