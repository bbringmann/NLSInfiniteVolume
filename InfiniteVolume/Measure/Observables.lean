module

public import InfiniteVolume.LittlewoodPaley.Operators
public import InfiniteVolume.GFF.Coefficients
public import Mathlib.Analysis.PSeries

/-!
# Littlewood–Paley Gaussian observables

Finite Fourier-mode formulas and uniform square-sum bounds for Littlewood–Paley blocks of
Gaussian free-field partial sums.
-/

@[expose] public section

open MeasureTheory
open Filter
open Topology
open scoped ENNReal

namespace InfiniteVolume

private lemma coeff_mode_phase (L y : ℝ) (k : ℤ) :
    gffCoeff L y k =
      gffCoeff L 0 k * Complex.exp (Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * y) := by
  simp [gffCoeff]

private theorem integrable_gff_mode (N x L : ℝ) (k : ℤ) (gk : ℂ) :
    Integrable (fun y : ℝ =>
      lpKernel N (x - y) * (gffCoeff L y k * gk)) := by
  have hK : Integrable (fun y : ℝ => lpKernel N (x - y)) := by
    exact ((volume.measurePreserving_sub_left x).integrable_comp
      (integrable_lpKernel N).aestronglyMeasurable).mpr (integrable_lpKernel N)
  let ξ : ℝ := (k : ℝ) / L
  have hEcont : Continuous (fun y : ℝ => Complex.exp (Complex.I * ξ * y)) := by fun_prop
  have hphase : Integrable (fun y : ℝ =>
      lpKernel N (x - y) * Complex.exp (Complex.I * ξ * y)) := by
    apply hK.mul_bdd (c := 1) hEcont.aestronglyMeasurable
    filter_upwards [] with y
    rw [Complex.norm_exp]
    simp [ξ]
  let c : ℂ := gffCoeff L 0 k * gk
  have hc : Integrable (fun y : ℝ => c *
      (lpKernel N (x - y) * Complex.exp (Complex.I * ξ * y))) := hphase.const_mul c
  apply hc.congr
  filter_upwards [] with y
  have hcoeff := coeff_mode_phase L y k
  dsimp [c, ξ]
  rw [hcoeff]
  ring

private theorem lowPass_gffPartialSum_formula (N : ℝ) (hN : 0 < N)
    (L : ℝ) (g : ℤ → ℂ) (M : ℕ) (x : ℝ) :
    lowPass N (gffPartialSum L g M) x =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        ((lpBump (((k : ℝ) / L) / N) : ℂ) * gffCoeff L x k) * g k := by
  unfold lowPass
  simp_rw [gffPartialSum_apply_eq_sum]
  have hInt (k : ℤ) (hk : k ∈ Finset.Icc (-(M : ℤ)) M) :
      Integrable (fun y : ℝ => lpKernel N (x - y) * (gffCoeff L y k * g k)) :=
    integrable_gff_mode N x L k (g k)
  calc
    (∫ y : ℝ, lpKernel N (x - y) *
        ∑ k ∈ Finset.Icc (-(M : ℤ)) M, gffCoeff L y k * g k) =
        ∫ y : ℝ, ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          lpKernel N (x - y) * (gffCoeff L y k * g k) := by
      congr 1
      funext y
      exact Finset.mul_sum _ _ _
    _ = ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          ∫ y : ℝ, lpKernel N (x - y) * (gffCoeff L y k * g k) := by
      rw [integral_finsetSum _ hInt]
    _ = ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
          ((lpBump ((((k : ℝ) / L) / N)) : ℂ) * gffCoeff L x k) * g k := by
      apply Finset.sum_congr rfl
      intro k hk
      let ξ : ℝ := (k : ℝ) / L
      let c : ℂ := gffCoeff L 0 k * g k
      calc
        (∫ y : ℝ, lpKernel N (x - y) * (gffCoeff L y k * g k)) =
            c * ∫ y : ℝ, lpKernel N (x - y) * Complex.exp (Complex.I * ξ * y) := by
          rw [show (fun y : ℝ => lpKernel N (x - y) * (gffCoeff L y k * g k)) =
              (fun y => c * (lpKernel N (x - y) * Complex.exp (Complex.I * ξ * y))) by
            funext y
            rw [coeff_mode_phase]
            dsimp [c, ξ]
            ring]
          rw [integral_const_mul]
        _ = ((lpBump (ξ / N) : ℂ) * gffCoeff L x k) * g k := by
          have hmode :
              (∫ y : ℝ, lpKernel N (x - y) * Complex.exp (Complex.I * ξ * y)) =
                (lpBump (ξ / N) : ℂ) * Complex.exp (Complex.I * ξ * x) := by
            simpa only [lowPass] using lowPass_exp N hN ξ x
          rw [hmode, coeff_mode_phase L x k]
          dsimp [c]
          ring

theorem lpBlock_gffPartialSum (L : ℝ) (hL : 0 < L) (j : ℕ) (g : ℤ → ℂ)
    (M : ℕ) (x : ℝ) :
    lpBlock j (gffPartialSum L g M) x =
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        ((lpBlockSymbol j ((k : ℝ) / L) : ℂ) * gffCoeff L x k) * g k := by
  have _hL : 0 < L := hL
  cases j with
  | zero =>
      simpa [lpBlock, lpBlockSymbol] using
        lowPass_gffPartialSum_formula 1 (by norm_num) L g M x
  | succ j =>
      have h₁ := lowPass_gffPartialSum_formula (2 ^ (j + 1)) (by positivity) L g M x
      have h₀ := lowPass_gffPartialSum_formula (2 ^ j) (by positivity) L g M x
      rw [lpBlock, h₁, h₀, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      simp only [lpBlockSymbol]
      push_cast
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

private lemma lpBlockSymbol_neg (j : ℕ) (ξ : ℝ) :
    lpBlockSymbol j (-ξ) = lpBlockSymbol j ξ := by
  cases j <;> simp [lpBlockSymbol, lpBump_neg, neg_div]

private lemma sum_even_int_interval (f : ℤ → ℝ) (he : ∀ k, f (-k) = f k) (M : ℕ) :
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

private lemma sum_inv_sq_nat_tail_le (F M : ℕ) (hF : 0 < F) :
    ∑ n ∈ Finset.range M,
      (if F ≤ n then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) ≤ (F : ℝ)⁻¹ := by
  have hrewrite :
      (∑ n ∈ Finset.range M,
        (if F ≤ n then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0)) =
      ∑ n ∈ Finset.Ico F M, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
    rw [← Finset.sum_filter]
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  by_cases hFM : F ≤ M
  · have hshift :
        (∑ n ∈ Finset.Ico F M, (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹) =
        ∑ n ∈ Finset.Ioc F M, ((n : ℝ) ^ 2)⁻¹ := by
      rw [Finset.sum_Ico_add' (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) F M 1]
      have hset : Finset.Ico (F + 1) (M + 1) = Finset.Ioc F M := by
        ext n
        simp only [Finset.mem_Ico, Finset.mem_Ioc]
        omega
      rw [hset]
    rw [hrewrite, hshift]
    calc
      (∑ n ∈ Finset.Ioc F M, ((n : ℝ) ^ 2)⁻¹) ≤ (F : ℝ)⁻¹ - (M : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub (by omega) hFM
      _ ≤ (F : ℝ)⁻¹ := by
        have hMnonneg : 0 ≤ (M : ℝ)⁻¹ := by positivity
        linarith
  · rw [hrewrite, Finset.Ico_eq_empty_of_le (Nat.le_of_not_ge hFM)]
    simp

private theorem sum_norm_lpBlockCoeff_sq_le_succ (L : ℝ) (hL : 1 ≤ L)
    (j : ℕ) (x : ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
      ‖(lpBlockSymbol (j + 1) ((k : ℝ) / L) : ℂ) * gffCoeff L x k‖ ^ 2 ≤
      (4 / Real.pi) * ((2 : ℝ) ^ (j + 1))⁻¹ := by
  have hLpos : 0 < L := by linarith
  let A : ℝ := L * (2 : ℝ) ^ j
  let F : ℕ := Nat.floor A
  let g : ℤ → ℝ := fun k =>
    ‖(lpBlockSymbol (j + 1) ((k : ℝ) / L) : ℂ) * gffCoeff L x k‖ ^ 2
  have hAone : 1 ≤ A := by
    dsimp [A]
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith
  have hFpos : 0 < F := by
    dsimp [F]
    rw [Nat.floor_pos]
    exact hAone
  have hFle : (F : ℝ) ≤ A := by
    dsimp [F]
    exact Nat.floor_le (by linarith [hAone])
  have hAltF : A < (F : ℝ) + 1 := by
    dsimp [F]
    exact Nat.lt_floor_add_one A
  have hFhalf : A / 2 ≤ (F : ℝ) := by
    have hFone : 1 ≤ (F : ℝ) := by exact_mod_cast (show 1 ≤ F from hFpos)
    linarith
  have hzero : g 0 = 0 := by
    dsimp [g]
    have hz : lpBlockSymbol (j + 1) ((0 : ℤ) / L) = 0 := by
      apply lpBlockSymbol_eq_zero
      right
      refine ⟨Nat.succ_ne_zero _, ?_⟩
      norm_num
      exact div_nonneg (pow_nonneg (by norm_num) _) (by norm_num)
    have hz' : lpBlockSymbol (j + 1) (0 : ℝ) = 0 := by simpa using hz
    simp [hz']
  have heven : ∀ k : ℤ, g (-k) = g k := by
    intro k
    dsimp [g]
    have hξ : ((-k : ℤ) : ℝ) / L = -((k : ℝ) / L) := by
      rw [Int.cast_neg, neg_div]
    have hsym : lpBlockSymbol (j + 1) (((-k : ℤ) : ℝ) / L) =
        lpBlockSymbol (j + 1) ((k : ℝ) / L) := by
      rw [hξ, lpBlockSymbol_neg]
    have hcoeff : ‖gffCoeff L x (-k)‖ ^ 2 = ‖gffCoeff L x k‖ ^ 2 := by
      rw [norm_gffCoeff_sq L x hLpos (-k), norm_gffCoeff_sq L x hLpos k]
      simp [Int.cast_neg, neg_div]
    calc
      _ = |lpBlockSymbol (j + 1) (((-k : ℤ) : ℝ) / L)| ^ 2 *
          ‖gffCoeff L x (-k)‖ ^ 2 := by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      _ = |lpBlockSymbol (j + 1) ((k : ℝ) / L)| ^ 2 *
          ‖gffCoeff L x k‖ ^ 2 := by rw [hsym, hcoeff]
      _ = _ := by simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  have hpoint (n : ℕ) :
      g ((n + 1 : ℕ) : ℤ) ≤ (L / (2 * Real.pi)) *
        (if F ≤ n then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
    by_cases hn : F ≤ n
    · have hncast : (F : ℝ) ≤ n := by exact_mod_cast hn
      have hfreq : A < ((n + 1 : ℕ) : ℝ) := by
        have hncast' : (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) := by norm_cast
        calc
          A < (F : ℝ) + 1 := hAltF
          _ ≤ (n : ℝ) + 1 := by linarith
          _ = ((n + 1 : ℕ) : ℝ) := hncast'
      have hposN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
      have hxi : 0 < (((n + 1 : ℕ) : ℝ) / L) := div_pos hposN hLpos
      have hcoeff := norm_gffCoeff_sq L x hLpos ((n + 1 : ℕ) : ℤ)
      have hsymbol := abs_lpBlockSymbol_le (j + 1) (((n + 1 : ℕ) : ℝ) / L)
      have hterm :
          g ((n + 1 : ℕ) : ℤ) =
            |lpBlockSymbol (j + 1) (((n + 1 : ℕ) : ℝ) / L)| ^ 2 *
              ‖gffCoeff L x ((n + 1 : ℕ) : ℤ)‖ ^ 2 := by
        simp [g, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hden :
          (1 + (((n + 1 : ℕ) : ℝ) / L) ^ 2)⁻¹ ≤
            (L / ((n + 1 : ℕ) : ℝ)) ^ 2 := by
        have hrec := one_div_le_one_div_of_le (sq_pos_of_pos hxi)
          (show (((n + 1 : ℕ) : ℝ) / L) ^ 2 ≤
            1 + (((n + 1 : ℕ) : ℝ) / L) ^ 2 by linarith)
        calc
          (1 + (((n + 1 : ℕ) : ℝ) / L) ^ 2)⁻¹ ≤
              ((((n + 1 : ℕ) : ℝ) / L) ^ 2)⁻¹ := by simpa only [one_div] using hrec
          _ = (L / ((n + 1 : ℕ) : ℝ)) ^ 2 := by field_simp
      calc
        g ((n + 1 : ℕ) : ℤ) =
            |lpBlockSymbol (j + 1) (((n + 1 : ℕ) : ℝ) / L)| ^ 2 *
              ‖gffCoeff L x ((n + 1 : ℕ) : ℤ)‖ ^ 2 := hterm
        _ ≤ ‖gffCoeff L x ((n + 1 : ℕ) : ℤ)‖ ^ 2 := by
          have hsquare :
              |lpBlockSymbol (j + 1) (((n + 1 : ℕ) : ℝ) / L)| ^ 2 ≤ 1 := by
            exact pow_le_one₀ (abs_nonneg _) hsymbol
          exact (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)).trans_eq (by simp)
        _ = (2 * Real.pi * L)⁻¹ *
            (1 + (((n + 1 : ℕ) : ℝ) / L) ^ 2)⁻¹ := hcoeff
        _ ≤ (2 * Real.pi * L)⁻¹ * (L / ((n + 1 : ℕ) : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (L / (2 * Real.pi)) * (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by field_simp
        _ = (L / (2 * Real.pi)) *
            (if F ≤ n then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by simp [hn]
    · have hleNat : n + 1 ≤ F := Nat.succ_le_of_lt (Nat.lt_of_not_ge hn)
      have hleReal : ((n + 1 : ℕ) : ℝ) ≤ A := by
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ (F : ℝ) := by exact_mod_cast hleNat
        exact hcast.trans hFle
      have hlow : |(((n + 1 : ℕ) : ℝ) / L)| ≤ (2 : ℝ) ^ j := by
        rw [abs_of_nonneg (div_nonneg (by positivity) hLpos.le)]
        apply (div_le_iff₀ hLpos).2
        simpa [A, mul_comm] using hleReal
      have hpow : (2 : ℝ) ^ (j + 1) / 2 = (2 : ℝ) ^ j := by
        rw [pow_succ]
        ring
      have hz : lpBlockSymbol (j + 1) (((n + 1 : ℕ) : ℝ) / L) = 0 := by
        apply lpBlockSymbol_eq_zero
        right
        refine ⟨Nat.succ_ne_zero _, ?_⟩
        rw [hpow]
        exact hlow
      have hz' : lpBlockSymbol (j + 1) (((n : ℝ) + 1) / L) = 0 := by
        convert hz using 1
        norm_cast
      simp [g, hz', hn]
  have hsumEven := sum_even_int_interval g heven M
  have hsumPoint :
      ∑ n ∈ Finset.range M, g ((n + 1 : ℕ) : ℤ) ≤
        (L / (2 * Real.pi)) *
          ∑ n ∈ Finset.range M,
            (if F ≤ n then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
    calc
      _ ≤ ∑ n ∈ Finset.range M,
          (L / (2 * Real.pi)) *
            (if F ≤ n then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
        apply Finset.sum_le_sum
        intro n hn
        exact hpoint n
      _ = _ := by rw [Finset.mul_sum]
  have hsumPoint' :
      ∑ n ∈ Finset.range M, g ((n : ℕ) + 1) ≤
        (L / (2 * Real.pi)) *
          ∑ n ∈ Finset.range M,
            (if F ≤ n then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0) := by
    simpa only [Nat.cast_add, Nat.cast_one] using hsumPoint
  have htail := sum_inv_sq_nat_tail_le F M hFpos
  calc
    ∑ k ∈ Finset.Icc (-(M : ℤ)) M, g k =
        g 0 + 2 * ∑ n ∈ Finset.range M, g ((n : ℕ) + 1) := hsumEven
    _ = 2 * ∑ n ∈ Finset.range M, g ((n : ℕ) + 1) := by rw [hzero]; ring
    _ ≤ 2 * ((L / (2 * Real.pi)) *
          ∑ n ∈ Finset.range M,
            (if F ≤ n then (((n + 1 : ℕ) : ℝ) ^ 2)⁻¹ else 0)) :=
      mul_le_mul_of_nonneg_left hsumPoint' (by positivity)
    _ ≤ 2 * ((L / (2 * Real.pi)) * (F : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left htail (by positivity)) (by positivity)
    _ ≤ (4 / Real.pi) * ((2 : ℝ) ^ (j + 1))⁻¹ := by
      have hInv : (F : ℝ)⁻¹ ≤ 2 / A := by
        have h := one_div_le_one_div_of_le (by positivity : 0 < A / 2) hFhalf
        calc
          (F : ℝ)⁻¹ ≤ (A / 2)⁻¹ := by simpa only [one_div] using h
          _ = 2 / A := by field_simp
      calc
        2 * ((L / (2 * Real.pi)) * (F : ℝ)⁻¹) ≤
            2 * ((L / (2 * Real.pi)) * (2 / A)) := by gcongr
        _ = (4 / Real.pi) * ((2 : ℝ) ^ (j + 1))⁻¹ := by
          dsimp [A]
          rw [pow_succ]
          field_simp
          ring

theorem sum_norm_lpBlockCoeff_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 1 ≤ L → ∀ j : ℕ, ∀ x : ℝ, ∀ M : ℕ,
      ∑ k ∈ Finset.Icc (-(M : ℤ)) M,
        ‖(lpBlockSymbol j ((k : ℝ) / L) : ℂ) * gffCoeff L x k‖ ^ 2 ≤
          C * ((2 : ℝ) ^ j)⁻¹ := by
  refine ⟨1 + 4 / Real.pi, by positivity, ?_⟩
  intro L hL j x M
  cases j with
  | zero =>
      calc
        (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
            ‖(lpBlockSymbol 0 ((k : ℝ) / L) : ℂ) * gffCoeff L x k‖ ^ 2) ≤
            ∑ k ∈ Finset.Icc (-(M : ℤ)) M, ‖gffCoeff L x k‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          have hsymbol := abs_lpBlockSymbol_le 0 ((k : ℝ) / L)
          calc
            ‖(lpBlockSymbol 0 ((k : ℝ) / L) : ℂ) * gffCoeff L x k‖ ^ 2 =
                |lpBlockSymbol 0 ((k : ℝ) / L)| ^ 2 * ‖gffCoeff L x k‖ ^ 2 := by
              simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
            _ ≤ ‖gffCoeff L x k‖ ^ 2 := by
              have hsquare : |lpBlockSymbol 0 ((k : ℝ) / L)| ^ 2 ≤ 1 := by
                nlinarith [abs_nonneg (lpBlockSymbol 0 ((k : ℝ) / L)), hsymbol]
              exact (mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)).trans_eq (by simp)
        _ ≤ 1 := sum_norm_gffCoeff_sq_le L hL x M
        _ ≤ (1 + 4 / Real.pi) * ((2 : ℝ) ^ 0)⁻¹ := by
          simpa only [pow_zero, inv_one, mul_one] using
            (le_add_of_nonneg_right (by positivity : 0 ≤ 4 / Real.pi))
  | succ j =>
      calc
        (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
            ‖(lpBlockSymbol (j + 1) ((k : ℝ) / L) : ℂ) * gffCoeff L x k‖ ^ 2) ≤
            (4 / Real.pi) * ((2 : ℝ) ^ (j + 1))⁻¹ :=
          sum_norm_lpBlockCoeff_sq_le_succ L hL j x M
        _ ≤ (1 + 4 / Real.pi) * ((2 : ℝ) ^ (j + 1))⁻¹ :=
          mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by positivity))

end InfiniteVolume
