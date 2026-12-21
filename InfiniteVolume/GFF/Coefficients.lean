module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import InfiniteVolume.Frozen.Defs.GffPartialSum
public import InfiniteVolume.Frozen.Defs.Gff

import InfiniteVolume.Frozen.GFF.Characterization
import InfiniteVolume.GFF.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Topology.ContinuousMap.Periodic

/-!
# Coefficients of the Gaussian free field

The coefficient `(2πL)^{-1/2} ⟨k/L⟩⁻¹ e^{i(k/L)x}` of `g k` in the series (1.3).
-/

@[expose] public section


namespace InfiniteVolume

open Filter MeasureTheory ProbabilityTheory Topology

/-- The coefficient `(2πL)^{-1/2} ⟨k/L⟩⁻¹ e^{i(k/L)x}` of `g k` in the series (1.3). -/
noncomputable def gffCoeff (L x : ℝ) (k : ℤ) : ℂ :=
  (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (Real.sqrt (1 + ((k : ℝ) / L) ^ 2) : ℂ) *
    Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * x)

private lemma exp_gffMode_periodic (L : ℝ) (hL : 0 < L) (k : ℤ) (x : ℝ) :
    Complex.exp (Complex.I * ((k : ℂ) / (L : ℂ)) *
      ((x : ℂ) + 2 * (Real.pi : ℂ) * (L : ℂ))) =
      Complex.exp (Complex.I * ((k : ℂ) / (L : ℂ)) * x) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k, ?_⟩
  field_simp [ne_of_gt hL]

/-- Evaluation of the partial sum as a sum of its Fourier coefficients. -/
theorem gffPartialSum_apply_eq_sum (L : ℝ) (g : ℤ → ℂ) (M : ℕ) (x : ℝ) :
    gffPartialSum L g M x =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, gffCoeff L x k * g k := by
  simp only [gffPartialSum, ContinuousMap.coe_mk]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [gffCoeff]
  ring

/-- Every partial sum in the Gaussian free field series is spatially periodic. -/
theorem periodic_gffPartialSum (L : ℝ) (hL : 0 < L) (g : ℤ → ℂ) (M : ℕ) :
    Function.Periodic (⇑(gffPartialSum L g M)) (2 * Real.pi * L) := by
  intro x
  rw [gffPartialSum_apply_eq_sum, gffPartialSum_apply_eq_sum]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [gffCoeff]
  push_cast
  rw [exp_gffMode_periodic L hL k x]

private lemma measurableSet_periodicContinuousMap (T : ℝ) :
    MeasurableSet {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) T} := by
  have hclosed : IsClosed {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) T} := by
    simpa only [Function.Periodic, Set.ofPred_forall] using
      (isClosed_iInter fun x : ℝ ↦
        isClosed_eq (f := fun φ : C(ℝ, ℂ) ↦ φ (x + T)) (g := fun φ ↦ φ x)
          (continuous_eval_const (x + T)) (continuous_eval_const x))
  exact hclosed.measurableSet

/-- The Gaussian free field measure is a probability measure. -/
theorem isProbabilityMeasure_gff (L : ℝ) (hL : 0 < L) : IsProbabilityMeasure (gff L) := by
  obtain ⟨F, hF, _, hmap⟩ := (gff_characterization.{0} L hL).1
  rw [← hmap, Measure.isProbabilityMeasure_map_iff hF]
  infer_instance

/-- Almost every Gaussian free field sample is periodic with period `2πL`. -/
theorem ae_periodic_gff (L : ℝ) (hL : 0 < L) :
    ∀ᵐ φ : C(ℝ, ℂ) ∂gff L, Function.Periodic (⇑φ) (2 * Real.pi * L) := by
  obtain ⟨F, hF, hlim, hmap⟩ := (gff_characterization.{0} L hL).1
  rw [← hmap, MeasureTheory.ae_map_iff hF
    (measurableSet_periodicContinuousMap (2 * Real.pi * L))]
  filter_upwards [hlim] with g hg
  intro x
  have ht : Tendsto
      (fun m : ℕ ↦ gffPartialSum L g (2 ^ m) x) atTop (𝓝 ((F g) x)) :=
    (continuous_eval_const x).continuousAt.tendsto.comp hg
  have htx : Tendsto
      (fun m : ℕ ↦ gffPartialSum L g (2 ^ m) (x + 2 * Real.pi * L)) atTop
        (𝓝 ((F g) (x + 2 * Real.pi * L))) :=
    (continuous_eval_const (x + 2 * Real.pi * L)).continuousAt.tendsto.comp hg
  have hseq : (fun m : ℕ ↦ gffPartialSum L g (2 ^ m) (x + 2 * Real.pi * L)) =
      fun m : ℕ ↦ gffPartialSum L g (2 ^ m) x := by
    funext m
    exact periodic_gffPartialSum L hL g (2 ^ m) x
  rw [hseq] at htx
  exact tendsto_nhds_unique htx ht

private theorem sum_even_int_interval (f : ℤ → ℝ) (he : ∀ k, f (-k) = f k) (M : ℕ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, f k =
      f 0 + 2 * ∑ n ∈ Finset.range M, f ((n : ℕ) + 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hset : Finset.Icc (-((M + 1 : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
          insert (-((M + 1 : ℕ) : ℤ)) (insert ((M + 1 : ℕ) : ℤ)
            (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hset]
      rw [Finset.sum_insert (by
        simp only [Finset.mem_insert]
        intro h
        rcases h with h | h
        · omega
        · simp only [Finset.mem_Icc] at h
          omega)]
      rw [Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      rw [he]
      rw [ih]
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_succ]
      ring

private lemma norm_gffCoeff_sq (L x : ℝ) (hL : 0 < L) (k : ℤ) :
    ‖gffCoeff L x k‖ ^ 2 =
      (2 * Real.pi * L)⁻¹ * (1 + ((k : ℝ) / L) ^ 2)⁻¹ := by
  have hbase : 0 < 2 * Real.pi * L := by positivity
  have hA : 0 < (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos hbase _
  have hB : 0 < Real.sqrt (1 + ((k : ℝ) / L) ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  have hExp : ‖Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * x)‖ = 1 := by
    rw [Complex.norm_exp]
    simp
  unfold gffCoeff
  rw [Complex.norm_mul, Complex.norm_div, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs]
  rw [abs_of_pos hA, abs_of_pos hB, hExp]
  simp only [mul_one]
  rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + ((k : ℝ) / L) ^ 2)]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase.le]
  simp [Real.rpow_neg_eq_inv_rpow]
  field_simp

private theorem test_integral (L : ℝ) (hL : 0 < L) (M : ℕ) :
    ∫ x in (0 : ℝ)..(M : ℝ), (1 + (x / L) ^ 2)⁻¹ ≤ L * (Real.pi / 2) := by
  have hfun : (fun x : ℝ ↦ (1 + (x / L) ^ 2)⁻¹) =
      (fun x ↦ (1 + (L⁻¹ * x) ^ 2)⁻¹) := by
    funext x
    simp [div_eq_mul_inv, mul_comm]
  rw [hfun]
  rw [intervalIntegral.integral_comp_mul_left (f := fun x : ℝ ↦ (1 + x ^ 2)⁻¹)
    (a := 0) (b := (M : ℝ)) (c := L⁻¹) (by positivity)]
  rw [integral_inv_one_add_sq]
  have hArctan : Real.arctan (L⁻¹ * (M : ℝ)) ≤ Real.pi / 2 :=
    (Real.arctan_lt_pi_div_two _).le
  simpa [smul_eq_mul, Real.arctan_zero] using
    (mul_le_mul_of_nonneg_left hArctan hL.le)

private theorem sum_gffCoeff_rational_le (L : ℝ) (hL : 1 ≤ L) (M : ℕ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (1 + ((k : ℝ) / L) ^ 2)⁻¹ ≤ 1 + Real.pi * L := by
  let f : ℝ → ℝ := fun x ↦ (1 + (x / L) ^ 2)⁻¹
  let g : ℤ → ℝ := fun k ↦ f k
  have he : ∀ k, g (-k) = g k := by
    intro k
    simp [g, f, neg_div]
  have hanti : AntitoneOn f (Set.Ici 0) := by
    intro s hs t ht hst
    have hdiv : s / L ≤ t / L := by
      have hmul := mul_le_mul_of_nonneg_right hst (inv_nonneg.mpr (by linarith : 0 ≤ L))
      simpa [div_eq_mul_inv] using hmul
    have hsdiv : 0 ≤ s / L := div_nonneg hs (by linarith)
    have htdiv : 0 ≤ t / L := div_nonneg ht (by linarith)
    have hsquare : (s / L) ^ 2 ≤ (t / L) ^ 2 := (sq_le_sq₀ hsdiv htdiv).2 hdiv
    change (1 + (t / L) ^ 2)⁻¹ ≤ (1 + (s / L) ^ 2)⁻¹
    have hbase : 1 + (s / L) ^ 2 ≤ 1 + (t / L) ^ 2 := by
      simpa [add_comm] using add_le_add_left hsquare 1
    simpa [add_comm] using one_div_le_one_div_of_le (by positivity) hbase
  have hpart : ∑ n ∈ Finset.range M, f ((n : ℕ) + 1) ≤ L * (Real.pi / 2) := by
    have hanti' : AntitoneOn f (Set.Icc 0 (0 + (M : ℝ))) :=
      hanti.mono (by intro x hx; exact hx.1)
    calc
      ∑ n ∈ Finset.range M, f ((n : ℝ) + 1) ≤ ∫ x in (0 : ℝ)..(M : ℝ), f x := by
        simpa using hanti'.sum_le_integral
      _ ≤ L * (Real.pi / 2) := by
        exact test_integral L (by linarith [hL]) M
  have hsymm : ∑ k ∈ Finset.Icc (-(M : ℤ)) M, f k =
      1 + 2 * ∑ n ∈ Finset.range M, f ((n : ℕ) + 1) := by
    simpa [g, f] using sum_even_int_interval g he M
  rw [show (∑ k ∈ Finset.Icc (-(M : ℤ)) M, (1 + ((k : ℝ) / L) ^ 2)⁻¹) =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M, f k by rfl]
  rw [hsymm]
  calc
    1 + 2 * ∑ n ∈ Finset.range M, f ((n : ℕ) + 1) ≤
        1 + 2 * (L * (Real.pi / 2)) := by gcongr
    _ = 1 + Real.pi * L := by ring

/-- Uniform pointwise variance for the Gaussian free field coefficients. -/
theorem sum_norm_gffCoeff_sq_le (L : ℝ) (hL : 1 ≤ L) (x : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖gffCoeff L x k‖ ^ 2 ≤ 1 := by
  have hLpos : 0 < L := by linarith
  have hsum := sum_gffCoeff_rational_le L hL M
  calc
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖gffCoeff L x k‖ ^ 2 =
        (2 * Real.pi * L)⁻¹ *
          ∑ k ∈ Finset.Icc (-(M : ℤ)) M, (1 + ((k : ℝ) / L) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact norm_gffCoeff_sq L x hLpos k
    _ ≤ (2 * Real.pi * L)⁻¹ * (1 + Real.pi * L) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 1 := by
      have htop : 1 + Real.pi * L ≤ 2 * Real.pi * L := by
        nlinarith [Real.two_le_pi, hL]
      have hden : 0 < 2 * Real.pi * L := by positivity
      rw [show (2 * Real.pi * L)⁻¹ * (1 + Real.pi * L) =
          (1 + Real.pi * L) / (2 * Real.pi * L) by rw [div_eq_mul_inv, mul_comm]]
      exact (div_le_one hden).2 htop

end InfiniteVolume
