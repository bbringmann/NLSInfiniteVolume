module

public import InfiniteVolume.Periodic.Fourier
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Bernstein inequalities for trigonometric polynomials

This module proves the three pointwise estimates in Lemma 2.4 of
`docs/notes/periodic-flow-strichartz.md`.
-/

@[expose] public section

open scoped BigOperators Pointwise

namespace InfiniteVolume.Periodic

private lemma mode_norm_eq (L : ℝ) (hL : 0 < L) (k : ℤ) (x : ℝ) :
    ‖mode L k x‖ = (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) := by
  simp only [mode, ContinuousMap.coe_mk, Complex.norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [abs_of_pos]
  exact Real.rpow_pos_of_pos (by positivity) _

private lemma modeB_apply_eq (L : ℝ) (k : ℤ) (x : ℝ) :
    modeB L k x = mode L k x := rfl

private lemma synthB_apply_eq (L : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    synthB L S c x = ∑ k ∈ S, c k * mode L k x := by
  simp only [synthB, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, modeB_apply_eq, smul_eq_mul]

private lemma mode_mul_eq (L : ℝ) (k j : ℤ) (x : ℝ) :
    mode L k x * mode L j x =
      ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) * mode L (k + j) x := by
  let A : ℂ := (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let θ : ℤ → ℂ := fun n => ((((n : ℝ) / L * x : ℝ) : ℂ) * Complex.I)
  change A * Complex.exp (θ k) * (A * Complex.exp (θ j)) =
    A * (A * Complex.exp (θ (k + j)))
  have hθ : θ k + θ j = θ (k + j) := by
    dsimp [θ]
    push_cast
    ring
  calc
    A * Complex.exp (θ k) * (A * Complex.exp (θ j)) =
        A * A * (Complex.exp (θ k) * Complex.exp (θ j)) := by ring
    _ = A * A * Complex.exp (θ k + θ j) := by rw [← Complex.exp_add]
    _ = A * (A * Complex.exp (θ (k + j))) := by rw [hθ]; ring

private noncomputable def convCoeff (L : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) : ℤ → ℂ :=
  fun m => (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
    ∑ p ∈ (S.product S).filter (fun p => p.1 + p.2 = m), c p.1 * c p.2

private lemma synthB_sq_eq (L : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    synthB L (S + S) (convCoeff L S c) x = (synthB L S c x) ^ 2 := by
  rw [synthB_apply_eq, synthB_apply_eq]
  have hmaps : ∀ p ∈ S.product S, p.1 + p.2 ∈ S + S := by
    intro p hp
    change p ∈ S ×ˢ S at hp
    rw [Finset.mem_product] at hp
    exact Finset.mem_add.mpr ⟨p.1, hp.1, p.2, hp.2, rfl⟩
  let A : ℂ := (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hfiber :
      (∑ k ∈ S + S, ∑ p ∈ (S.product S).filter (fun p => p.1 + p.2 = k),
        c p.1 * c p.2 * mode L k x) =
      ∑ p ∈ S.product S, c p.1 * c p.2 * mode L (p.1 + p.2) x := by
    calc
      (∑ k ∈ S + S, ∑ p ∈ (S.product S).filter (fun p => p.1 + p.2 = k),
        c p.1 * c p.2 * mode L k x) =
        ∑ k ∈ S + S, ∑ p ∈ (S.product S).filter (fun p => p.1 + p.2 = k),
          c p.1 * c p.2 * mode L (p.1 + p.2) x := by
            apply Finset.sum_congr rfl
            intro k hk
            apply Finset.sum_congr rfl
            intro p hp
            rw [(Finset.mem_filter.mp hp).2]
      _ = ∑ p ∈ S.product S, c p.1 * c p.2 * mode L (p.1 + p.2) x :=
        Finset.sum_fiberwise_of_maps_to hmaps _
  calc
    (∑ k ∈ S + S, convCoeff L S c k * mode L k x) =
        A * ∑ k ∈ S + S,
          ∑ p ∈ (S.product S).filter (fun p => p.1 + p.2 = k),
            c p.1 * c p.2 * mode L k x := by
      change ∑ k ∈ S + S, (A *
        ∑ p ∈ (S.product S).filter (fun p => p.1 + p.2 = k), c p.1 * c p.2) *
        mode L k x = _
      calc
        _ = ∑ k ∈ S + S, A *
            ((∑ p ∈ (S.product S).filter (fun p => p.1 + p.2 = k),
              c p.1 * c p.2) * mode L k x) := by
          apply Finset.sum_congr rfl
          intro k hk
          ring
        _ = ∑ k ∈ S + S, A *
            ∑ p ∈ (S.product S).filter (fun p => p.1 + p.2 = k),
              c p.1 * c p.2 * mode L k x := by
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_mul]
        _ = _ := by rw [Finset.mul_sum]
    _ = A * ∑ p ∈ S.product S,
          c p.1 * c p.2 * mode L (p.1 + p.2) x := by
      rw [hfiber, Finset.mul_sum]
    _ = (∑ k ∈ S, c k * mode L k x) ^ 2 := by
      change A * (∑ p ∈ S ×ˢ S, c p.1 * c p.2 * mode L (p.1 + p.2) x) = _
      rw [Finset.sum_product]
      calc
        A * (∑ k ∈ S, ∑ j ∈ S,
          c k * c j * mode L (k + j) x) =
            ∑ k ∈ S, ∑ j ∈ S, (c k * mode L k x) * (c j * mode L j x) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          calc
            A * (c k * c j * mode L (k + j) x) =
                c k * c j * (A * mode L (k + j) x) := by ring
            _ = c k * c j * (mode L k x * mode L j x) := by
              rw [← mode_mul_eq]
            _ = (c k * mode L k x) * (c j * mode L j x) := by ring
        _ = (∑ k ∈ S, c k * mode L k x) ^ 2 := by
          rw [pow_two, Finset.sum_mul_sum]

/-- Lemma 2.4, first bound (`L²` Bernstein). -/
theorem norm_synthB_le (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ) (x : ℝ) :
    ‖synthB L S c x‖ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt S.card *
      Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) := by
  have hcs : ∑ k ∈ S, ‖c k‖ ≤ Real.sqrt S.card *
      Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) := by
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, Nat.cast_ofNat,
      mul_one] using Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => 1) (fun k => ‖c k‖)
  have hterm (k : ℤ) : ‖c k * mode L k x‖ =
      (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * ‖c k‖ := by
    rw [norm_mul, mode_norm_eq L hL k x, mul_comm]
  rw [synthB_apply_eq]
  calc
    ‖∑ k ∈ S, c k * mode L k x‖ ≤ ∑ k ∈ S, ‖c k * mode L k x‖ :=
      norm_sum_le S _
    _ = (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * ∑ k ∈ S, ‖c k‖ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      exact hterm k
    _ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) *
        (Real.sqrt S.card * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2)) := by
      gcongr
    _ = _ := by ring

/-- Lemma 2.4, second bound (squaring trick). -/
theorem norm_synthB_pow_four_le (L : ℝ) (hL : 0 < L) (M : ℝ) (hM : 1 ≤ M) (S : Finset ℤ)
    (hS : ∀ k ∈ S, |(k : ℝ) / L| < M) (c : ℤ → ℂ) (x : ℝ) :
    ‖synthB L S c x‖ ^ 4 ≤ (2 * Real.pi * L)⁻¹ * (4 * M * L + 1) *
      ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4 := by
  let T : Finset ℤ := S + S
  let d : ℤ → ℂ := convCoeff L S c
  let A : ℝ := (2 * Real.pi * L) ^ (-(1 / 2 : ℝ))
  have hsq (y : ℝ) : synthB L T d y = (synthB L S c y) ^ 2 := by
    exact synthB_sq_eq L S c y
  have hsub : T ⊆ modes L (2 * M) := by
    intro m hm
    change m ∈ S + S at hm
    rcases Finset.mem_add.mp hm with ⟨k, hk, j, hj, hkj⟩
    rw [← hkj]
    apply (mem_modes L (2 * M) hL (k + j)).2
    calc
      |((k + j : ℤ) : ℝ) / L| = |(k : ℝ) / L + (j : ℝ) / L| := by
        rw [Int.cast_add, add_div]
      _ ≤ |(k : ℝ) / L| + |(j : ℝ) / L| := abs_add_le _ _
      _ < M + M := add_lt_add (hS k hk) (hS j hj)
      _ = 2 * M := by ring
  have hcard : (T.card : ℝ) ≤ 4 * M * L + 1 := by
    calc
      (T.card : ℝ) ≤ ((modes L (2 * M)).card : ℝ) := by
        exact Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ 2 * (2 * M) * L + 1 := card_modes_le L (2 * M) hL (by linarith [hM])
      _ = 4 * M * L + 1 := by ring
  have hsumCoeff : (∑ k ∈ T, ‖d k‖ ^ 2) =
      ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L T d y‖ ^ 2 := by
    have hpars := hasSum_norm_coeff_sq L hL (synthB L T d)
      (synthB L T d).continuous (periodic_synthB L hL T d)
    have htsum : (∑' k : ℤ, ‖coeff L k (synthB L T d)‖ ^ 2) =
        ∑ k ∈ T, ‖d k‖ ^ 2 := by
      rw [tsum_eq_sum (s := T) (fun k hk => by
        rw [coeff_synthB L hL T d k, ite_eq_right hk]
        simp only [norm_zero]
        norm_num)]
      apply Finset.sum_congr rfl
      intro k hk
      rw [coeff_synthB L hL T d k, ite_eq_left hk]
    calc
      (∑ k ∈ T, ‖d k‖ ^ 2) = ∑' k : ℤ, ‖coeff L k (synthB L T d)‖ ^ 2 :=
        htsum.symm
      _ = ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L T d y‖ ^ 2 := hpars.tsum_eq
  have hsqnorm (y : ℝ) : ‖synthB L T d y‖ ^ 2 = ‖synthB L S c y‖ ^ 4 := by
    rw [hsq y, norm_pow]
    rw [← pow_mul]
  have hsumIntegral : (∑ k ∈ T, ‖d k‖ ^ 2) =
      ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4 := by
    calc
      (∑ k ∈ T, ‖d k‖ ^ 2) =
          ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L T d y‖ ^ 2 := hsumCoeff
      _ = ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4 := by
        apply intervalIntegral.integral_congr
        intro y hy
        exact hsqnorm y
  have hcard_nonneg : (0 : ℝ) ≤ T.card := Nat.cast_nonneg _
  have hsum_nonneg : 0 ≤ ∑ k ∈ T, ‖d k‖ ^ 2 :=
    Finset.sum_nonneg fun k _ => sq_nonneg _
  have hbound_sq : ‖synthB L T d x‖ ^ 2 ≤
      A ^ 2 * T.card * ∑ k ∈ T, ‖d k‖ ^ 2 := by
    have hpoint := norm_synthB_le L hL T d x
    have hsquared := (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hpoint
    calc
      ‖synthB L T d x‖ ^ 2 ≤
          (A * Real.sqrt T.card * Real.sqrt (∑ k ∈ T, ‖d k‖ ^ 2)) ^ 2 := by
        simpa only [A] using hsquared
      _ = A ^ 2 * T.card * ∑ k ∈ T, ‖d k‖ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hcard_nonneg, Real.sq_sqrt hsum_nonneg]
  have hAsq : A ^ 2 = (2 * Real.pi * L)⁻¹ := by
    dsimp [A]
    calc
      ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ))) ^ (2 : ℕ) =
          ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) := by
        exact (Real.rpow_natCast _ 2).symm
      _ = (2 * Real.pi * L) ^ ((-(1 / 2 : ℝ)) * 2) :=
        (Real.rpow_mul (by positivity) _ _).symm
      _ = (2 * Real.pi * L) ^ (-1 : ℝ) := by congr 1; norm_num
      _ = (2 * Real.pi * L)⁻¹ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_one]
  have hint_nonneg :
      0 ≤ ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4 :=
    intervalIntegral.integral_nonneg_of_forall (by positivity) fun _ => by positivity
  calc
    ‖synthB L S c x‖ ^ 4 = ‖synthB L T d x‖ ^ 2 := (hsqnorm x).symm
    _ ≤ A ^ 2 * T.card * ∑ k ∈ T, ‖d k‖ ^ 2 := hbound_sq
    _ = (2 * Real.pi * L)⁻¹ * T.card *
        (∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4) := by
      rw [hAsq, hsumIntegral]
    _ ≤ (2 * Real.pi * L)⁻¹ * (4 * M * L + 1) *
        ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4 := by
      calc
        (2 * Real.pi * L)⁻¹ * T.card *
            (∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4) =
          (2 * Real.pi * L)⁻¹ * (T.card *
            ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4) := by ring
        _ ≤ (2 * Real.pi * L)⁻¹ * ((4 * M * L + 1) *
            ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖synthB L S c y‖ ^ 4) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hcard hint_nonneg) (by positivity)
        _ = _ := by ring

/-- Lemma 2.4, third bound. -/
theorem norm_deriv_synthB_le (L : ℝ) (hL : 0 < L) (M : ℝ) (hM : 1 ≤ M) (S : Finset ℤ)
    (hS : ∀ k ∈ S, |(k : ℝ) / L| < M) (c : ℤ → ℂ) (x : ℝ) :
    ‖deriv (synthB L S c) x‖ ≤ M * (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt S.card *
      Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) := by
  let d : ℤ → ℂ := fun k => Complex.I * ((k : ℝ) / L : ℝ) * c k
  have hd : deriv (synthB L S c) x = synthB L S d x := by
    simpa only [d] using (hasDerivAt_synthB L S c x).deriv
  have hcoef (k : ℤ) (hk : k ∈ S) : ‖d k‖ ≤ M * ‖c k‖ := by
    dsimp [d]
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_of_lt (hS k hk)) (norm_nonneg _)
  have hsum : (∑ k ∈ S, ‖d k‖ ^ 2) ≤ M ^ 2 * ∑ k ∈ S, ‖c k‖ ^ 2 := by
    calc
      (∑ k ∈ S, ‖d k‖ ^ 2) ≤ ∑ k ∈ S, (M * ‖c k‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        gcongr
        exact hcoef k hk
      _ = M ^ 2 * ∑ k ∈ S, ‖c k‖ ^ 2 := by
        simp only [mul_pow]
        rw [← Finset.mul_sum]
  have hroot : Real.sqrt (∑ k ∈ S, ‖d k‖ ^ 2) ≤
      M * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) := by
    calc
      Real.sqrt (∑ k ∈ S, ‖d k‖ ^ 2) ≤ Real.sqrt (M ^ 2 * ∑ k ∈ S, ‖c k‖ ^ 2) :=
        Real.sqrt_le_sqrt hsum
      _ = M * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq_eq_abs,
          abs_of_nonneg (by linarith [hM])]
  rw [hd]
  calc
    ‖synthB L S d x‖ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt S.card *
        Real.sqrt (∑ k ∈ S, ‖d k‖ ^ 2) := norm_synthB_le L hL S d x
    _ ≤ (2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) * Real.sqrt S.card *
        (M * Real.sqrt (∑ k ∈ S, ‖c k‖ ^ 2)) := by
      gcongr
    _ = _ := by ring

end InfiniteVolume.Periodic

end
