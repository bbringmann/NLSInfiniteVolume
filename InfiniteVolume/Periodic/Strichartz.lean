module

public import InfiniteVolume.Periodic.Fourier

public import InfiniteVolume.Periodic.Sobolev
import InfiniteVolume.Periodic.Bernstein
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Periodic Strichartz estimates

The space-time L⁴ estimate follows from Fourier orthogonality and the resonance count.
Bernstein estimates and a dyadic summation give the L⁸ time estimates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `S(t)f` for `f = ∑_{k ∈ S} c_k e_{k/L}`, as a bounded continuous function of `x`. -/
noncomputable def freeSynth (L : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (t : ℝ) : ℝ →ᵇ ℂ :=
  synthB L S fun k ↦ Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) * c k

/-- `C_B(ℓ) = 2L(4L+1)(2L+1)²/(2πL)³ · (ℓ/(2πL²) + 1)` (Lemma 3.2). -/
noncomputable def blockConst (L ℓ : ℝ) : ℝ :=
  2 * L * (4 * L + 1) * (2 * L + 1) ^ 2 / (2 * Real.pi * L) ^ 3 *
    (ℓ / (2 * Real.pi * L ^ 2) + 1)

end InfiniteVolume.Periodic

end

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace InfiniteVolume.Periodic

/-- A sum and a sum of squares determine an ordered pair up to interchange. -/
theorem card_sum_sumSq_fiber_le (S : Finset ℤ) (a b : ℤ) :
    ((S ×ˢ S).filter fun q : ℤ × ℤ ↦ q.1 + q.2 = a ∧ q.1 ^ 2 + q.2 ^ 2 = b).card ≤ 2 := by
  classical
  let F := (S ×ˢ S).filter fun q : ℤ × ℤ ↦ q.1 + q.2 = a ∧ q.1 ^ 2 + q.2 ^ 2 = b
  by_cases hF : F.Nonempty
  · obtain ⟨r, hr⟩ := hF
    have hrr := (Finset.mem_filter.mp hr).2
    have hsub : F ⊆ {r, (r.2, r.1)} := by
      intro q hq
      have hqq := (Finset.mem_filter.mp hq).2
      have hq2 : q.2 = r.1 + r.2 - q.1 := by linarith [hqq.1, hrr.1]
      have he : (q.1 - r.1) * (q.1 - r.2) = 0 := by
        rw [hq2] at hqq
        nlinarith [hqq.2, hrr.2]
      rcases mul_eq_zero.mp he with he | he
      · have hq1 : q.1 = r.1 := sub_eq_zero.mp he
        have hq2 : q.2 = r.2 := by linarith [hqq.1, hrr.1]
        have hqr : q = r := Prod.ext hq1 hq2
        exact Finset.mem_insert.mpr (Or.inl hqr)
      · have hq1 : q.1 = r.2 := sub_eq_zero.mp he
        have hq2 : q.2 = r.1 := by linarith [hqq.1, hrr.1]
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext hq1 hq2)))
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _ |>.trans (by simp))
  · have he : F = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
    change F.card ≤ 2
    rw [he, Finset.card_empty]
    norm_num

private noncomputable def osc_aux (R : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((((n : ℝ) / R * x : ℝ) : ℂ) * Complex.I)

private theorem integral_osc_aux (R : ℝ) (hR : 0 < R) (n : ℤ) :
    (∫ x in (0 : ℝ)..2 * Real.pi * R, osc_aux R n x) =
      if n = 0 then ((2 * Real.pi * R : ℝ) : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst n
    simp only [osc_aux, Int.cast_zero, zero_div, zero_mul, Complex.ofReal_zero,
      Complex.exp_zero, intervalIntegral.integral_const, sub_zero,
      Complex.real_smul, mul_one, ite_true]
  · rw [ite_eq_right hn]
    let c := (((n : ℝ) / R : ℝ) : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (div_ne_zero (by exact_mod_cast hn) hR.ne')) Complex.I_ne_zero
    have he (x : ℝ) : osc_aux R n x = Complex.exp (c * (x : ℂ)) := by
      unfold osc_aux c
      congr 1
      push_cast
      ring
    simp_rw [he]
    rw [integral_exp_mul_complex hc]
    have he' : c * ((2 * Real.pi * R : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hR.ne']
    rw [he', Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, sub_self, zero_div]

private noncomputable def wave_aux (L : ℝ) (q : ℤ × ℤ) (t x : ℝ) : ℂ :=
  Complex.exp (((((q.1 : ℝ) / L * x - (q.2 : ℝ) / L ^ 2 * t) : ℝ) : ℂ) * Complex.I)

private theorem wave_mul_conj_aux (L : ℝ) (q r : ℤ × ℤ) (t x : ℝ) :
    wave_aux L q t x * starRingEnd ℂ (wave_aux L r t x) =
      osc_aux L (q.1 - r.1) x * osc_aux (L ^ 2) (r.2 - q.2) t := by
  unfold wave_aux osc_aux
  rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hs (y : ℝ) : starRingEnd ℂ (y : ℂ) = (y : ℂ) := by
    apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero]
  simp only [map_mul, hs, Complex.conj_I]
  push_cast
  ring

private theorem integral_wave_mul_conj_aux (L : ℝ) (hL : 0 < L) (q r : ℤ × ℤ) :
    (∫ t in (0 : ℝ)..2 * Real.pi * L ^ 2, ∫ x in (0 : ℝ)..2 * Real.pi * L,
      wave_aux L q t x * starRingEnd ℂ (wave_aux L r t x)) =
      if q = r then ((4 * Real.pi ^ 2 * L ^ 3 : ℝ) : ℂ) else 0 := by
  simp_rw [wave_mul_conj_aux]
  simp_rw [intervalIntegral.integral_mul_const, integral_osc_aux L hL]
  rw [intervalIntegral.integral_const_mul, integral_osc_aux (L ^ 2) (sq_pos_of_pos hL)]
  by_cases h1 : q.1 = r.1
  · rw [sub_eq_zero.mpr h1, ite_eq_left rfl]
    by_cases h2 : q.2 = r.2
    · rw [sub_eq_zero.mpr h2.symm, ite_eq_left rfl, ite_eq_left (Prod.ext h1 h2)]
      push_cast
      ring
    · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm h2)), mul_zero,
        ite_eq_right (fun h ↦ h2 (congrArg Prod.snd h))]
  · rw [ite_eq_right (sub_ne_zero.mpr h1), zero_mul,
      ite_eq_right (fun h ↦ h1 (congrArg Prod.fst h))]

private def pair_freq_aux (q : ℤ × ℤ) : ℤ × ℤ := (q.1 + q.2, q.1 ^ 2 + q.2 ^ 2)

private theorem single_wave_mul_aux (L : ℝ) (i j : ℤ) (t x : ℝ) :
    wave_aux L (i, i ^ 2) t x * wave_aux L (j, j ^ 2) t x =
      wave_aux L (pair_freq_aux (i, j)) t x := by
  unfold wave_aux pair_freq_aux
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem freeSynth_apply_aux (L : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) (t x : ℝ) :
    freeSynth L S c t x = ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) *
      ∑ k ∈ S, c k * wave_aux L (k, k ^ 2) t x := by
  unfold freeSynth synthB
  rw [Finset.mul_sum]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k hk
  change (Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) * c k) *
    ((((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)) = _
  have he : Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) *
      Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I) =
      wave_aux L (k, k ^ 2) t x := by
    rw [← Complex.exp_add]
    unfold wave_aux
    congr 1
    push_cast
    ring
  calc
    _ = (((2 * Real.pi * L) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * c k *
        (Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) *
          Complex.exp ((((k : ℝ) / L * x : ℝ) : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [he]; ring

private theorem freeSynth_square_aux (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ)
    (t x : ℝ) :
    freeSynth L S c t x ^ 2 = (((2 * Real.pi * L)⁻¹ : ℝ) : ℂ) *
      ∑ q ∈ S ×ˢ S, (c q.1 * c q.2) * wave_aux L (pair_freq_aux q) t x := by
  have hr : ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 * Real.pi * L)⁻¹ := by
    rw [← Real.rpow_mul_natCast (by positivity),
      show -(1 / 2 : ℝ) * (2 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
  rw [freeSynth_apply_aux, mul_pow, ← Complex.ofReal_pow, hr, pow_two,
    Finset.sum_mul_sum, Finset.sum_product]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  calc
    _ = (c i * c j) * (wave_aux L (i, i ^ 2) t x * wave_aux L (j, j ^ 2) t x) := by ring
    _ = _ := by rw [single_wave_mul_aux]

private theorem wave_energy_aux {ι : Type*} (L : ℝ) (hL : 0 < L) (T : Finset ι)
    (f : ι → ℤ × ℤ) (c : ι → ℂ) :
    (∫ t in (0 : ℝ)..2 * Real.pi * L ^ 2, ∫ x in (0 : ℝ)..2 * Real.pi * L,
      (∑ i ∈ T, c i * wave_aux L (f i) t x) *
        starRingEnd ℂ (∑ j ∈ T, c j * wave_aux L (f j) t x)) =
      ((4 * Real.pi ^ 2 * L ^ 3 : ℝ) : ℂ) *
        ∑ i ∈ T, ∑ j ∈ T, if f i = f j then c i * starRingEnd ℂ (c j) else 0 := by
  classical
  let F := fun i j t x ↦ (c i * starRingEnd ℂ (c j)) *
    (wave_aux L (f i) t x * starRingEnd ℂ (wave_aux L (f j) t x))
  have hF (i j : ι) : Continuous (fun z : ℝ × ℝ ↦ F i j z.1 z.2) := by
    dsimp [F, wave_aux]
    fun_prop
  have hFx (i j : ι) (t : ℝ) : Continuous (F i j t) :=
    (hF i j).comp (continuous_const.prodMk continuous_id)
  have hFt (i j : ι) : Continuous (fun t ↦ ∫ x in (0 : ℝ)..2 * Real.pi * L, F i j t x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (hF i j) _ _
  have hp (t x : ℝ) : (∑ i ∈ T, c i * wave_aux L (f i) t x) *
      starRingEnd ℂ (∑ j ∈ T, c j * wave_aux L (f j) t x) = ∑ i ∈ T, ∑ j ∈ T, F i j t x := by
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [map_mul]
    dsimp [F]
    ring
  simp_rw [hp]
  have hx (t : ℝ) : (∫ x in (0 : ℝ)..2 * Real.pi * L, ∑ i ∈ T, ∑ j ∈ T, F i j t x) =
      ∑ i ∈ T, ∑ j ∈ T, ∫ x in (0 : ℝ)..2 * Real.pi * L, F i j t x := by
    rw [intervalIntegral.integral_finsetSum (fun i hi ↦
      (continuous_finsetSum T (fun j hj ↦ hFx i j t)).intervalIntegrable _ _)]
    apply Finset.sum_congr rfl
    intro i hi
    exact intervalIntegral.integral_finsetSum (fun j hj ↦ (hFx i j t).intervalIntegrable _ _)
  simp_rw [hx]
  rw [intervalIntegral.integral_finsetSum (fun i hi ↦
    (continuous_finsetSum T (fun j hj ↦ hFt i j)).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_finsetSum (fun j hj ↦ (hFt _ j).intervalIntegrable _ _)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  dsimp [F]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [integral_wave_mul_conj_aux L hL]
  split_ifs <;> ring

private theorem pair_freq_eq_aux (q r : ℤ × ℤ) (h : pair_freq_aux q = pair_freq_aux r) :
    q = r ∨ q = (r.2, r.1) := by
  have h1 : q.1 + q.2 = r.1 + r.2 := congrArg Prod.fst h
  have h2 : q.1 ^ 2 + q.2 ^ 2 = r.1 ^ 2 + r.2 ^ 2 := congrArg Prod.snd h
  have hq : q.2 = r.1 + r.2 - q.1 := by linarith
  have he : (q.1 - r.1) * (q.1 - r.2) = 0 := by rw [hq] at h2; nlinarith [h2]
  rcases mul_eq_zero.mp he with he | he
  · left
    exact Prod.ext (sub_eq_zero.mp he) (by linarith [sub_eq_zero.mp he])
  · right
    exact Prod.ext (sub_eq_zero.mp he) (by linarith [sub_eq_zero.mp he])

private theorem resonant_sum_aux (S : Finset ℤ) (c : ℤ → ℂ) (q : ℤ × ℤ) :
    (∑ r ∈ S ×ˢ S, if pair_freq_aux q = pair_freq_aux r then
      (c q.1 * c q.2) * starRingEnd ℂ (c r.1 * c r.2) else 0) =
      (((((S ×ˢ S).filter fun r ↦ pair_freq_aux q = pair_freq_aux r).card : ℕ) : ℝ) : ℂ) *
        ((‖c q.1 * c q.2‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [← Finset.sum_filter]
  have he : ∀ r ∈ (S ×ˢ S).filter (fun r ↦ pair_freq_aux q = pair_freq_aux r),
      (c q.1 * c q.2) * starRingEnd ℂ (c r.1 * c r.2) = ((‖c q.1 * c q.2‖ ^ 2 : ℝ) : ℂ) := by
    intro r hr
    have hf := (Finset.mem_filter.mp hr).2
    have hc : c r.1 * c r.2 = c q.1 * c q.2 := by
      rcases pair_freq_eq_aux r q hf.symm with rfl | he
      · rfl
      · rw [he]; ring
    rw [hc, Complex.mul_conj']
    norm_cast
  rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul]
  norm_cast

private theorem resonant_card_aux (S : Finset ℤ) (q : ℤ × ℤ) :
    ((S ×ˢ S).filter fun r ↦ pair_freq_aux q = pair_freq_aux r).card ≤ 2 := by
  have he : (S ×ˢ S).filter (fun r ↦ pair_freq_aux q = pair_freq_aux r) =
      (S ×ˢ S).filter (fun r : ℤ × ℤ ↦ r.1 + r.2 = q.1 + q.2 ∧
        r.1 ^ 2 + r.2 ^ 2 = q.1 ^ 2 + q.2 ^ 2) := by
    ext r
    simp only [Finset.mem_filter, pair_freq_aux, Prod.mk.injEq]
    constructor
    · rintro ⟨hr, h1, h2⟩
      exact ⟨hr, h1.symm, h2.symm⟩
    · rintro ⟨hr, h1, h2⟩
      exact ⟨hr, h1.symm, h2.symm⟩
  rw [he]
  exact card_sum_sumSq_fiber_le S _ _

/-- The space-time `L⁴` estimate with the explicit constant `2L`. -/
theorem l4_strichartz (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ) :
    ∫ t in (0 : ℝ)..2 * Real.pi * L ^ 2, ∫ x in (0 : ℝ)..2 * Real.pi * L,
        ‖freeSynth L S c t x‖ ^ 4 ≤ 2 * L * (∑ k ∈ S, ‖c k‖ ^ 2) ^ 2 := by
  classical
  let A : ℂ := (((2 * Real.pi * L)⁻¹ : ℝ) : ℂ)
  let U := fun t x ↦ ∑ q ∈ S ×ˢ S, (c q.1 * c q.2) * wave_aux L (pair_freq_aux q) t x
  have hp (t x : ℝ) : ((‖freeSynth L S c t x‖ ^ 4 : ℝ) : ℂ) =
      A ^ 2 * (U t x * starRingEnd ℂ (U t x)) := by
    have hn : ((‖freeSynth L S c t x‖ ^ 4 : ℝ) : ℂ) =
        freeSynth L S c t x ^ 2 * starRingEnd ℂ (freeSynth L S c t x ^ 2) := by
      rw [Complex.mul_conj', norm_pow]
      push_cast
      ring
    rw [hn, freeSynth_square_aux L hL, map_mul]
    have hA : starRingEnd ℂ A = A := by dsimp [A]; exact Complex.conj_ofReal _
    change (A * U t x) * (starRingEnd ℂ A * starRingEnd ℂ (U t x)) = _
    rw [hA]
    ring
  have hi : (((∫ t in (0 : ℝ)..2 * Real.pi * L ^ 2, ∫ x in (0 : ℝ)..2 * Real.pi * L,
      ‖freeSynth L S c t x‖ ^ 4) : ℝ) : ℂ) =
      (L : ℂ) * ∑ q ∈ S ×ˢ S,
        (((((S ×ˢ S).filter fun r ↦ pair_freq_aux q = pair_freq_aux r).card : ℕ) : ℝ) : ℂ) *
          ((‖c q.1 * c q.2‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [← intervalIntegral.integral_ofReal, hp, intervalIntegral.integral_const_mul]
    rw [wave_energy_aux L hL (S ×ˢ S) pair_freq_aux (fun q ↦ c q.1 * c q.2)]
    simp_rw [resonant_sum_aux]
    have hnorm : A ^ 2 * ((4 * Real.pi ^ 2 * L ^ 3 : ℝ) : ℂ) = (L : ℂ) := by
      dsimp [A]
      push_cast
      field_simp
      ring
    rw [← mul_assoc, hnorm]
  have he : (∫ t in (0 : ℝ)..2 * Real.pi * L ^ 2, ∫ x in (0 : ℝ)..2 * Real.pi * L,
      ‖freeSynth L S c t x‖ ^ 4) = L * ∑ q ∈ S ×ˢ S,
        (((S ×ˢ S).filter fun r ↦ pair_freq_aux q = pair_freq_aux r).card : ℝ) *
          ‖c q.1 * c q.2‖ ^ 2 := by
    exact_mod_cast hi
  rw [he]
  calc
    _ ≤ L * ∑ q ∈ S ×ˢ S, 2 * ‖c q.1 * c q.2‖ ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      apply Finset.sum_le_sum
      intro q hq
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast resonant_card_aux S q) (sq_nonneg _)
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_product, pow_two, Finset.sum_mul_sum]
      simp_rw [norm_mul, mul_pow]
      ring

private theorem continuous_freeSynth_aux (L : ℝ) (S : Finset ℤ) (c : ℤ → ℂ) :
    Continuous (freeSynth L S c) := by
  unfold freeSynth synthB
  apply continuous_finsetSum
  intro k hk
  have hc : Continuous (fun t : ℝ ↦
      Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) * c k) := by fun_prop
  exact hc.smul continuous_const

private theorem periodic_freeSynth_aux (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ) :
    Function.Periodic (freeSynth L S c) (2 * Real.pi * L ^ 2) := by
  intro t
  unfold freeSynth
  congr 1
  funext k
  have he : Complex.exp (((-((t + 2 * Real.pi * L ^ 2) * ((k : ℝ) / L) ^ 2)) : ℝ) *
        Complex.I) = Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) *
        Complex.exp ((-(k ^ 2) : ℤ) * (2 * Real.pi * Complex.I)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne']
    ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem periodic_integral_bound_aux {P ℓ a b : ℝ} (hP : 0 < P) (_hℓ : 0 < ℓ)
    (hab : a ≤ b) (hba : b - a ≤ ℓ) {g : ℝ → ℝ} (hg : Continuous g)
    (hp : Function.Periodic g P) (hpos : ∀ t, 0 ≤ g t) :
    (∫ t in a..b, g t) ≤ (ℓ / P + 1) * ∫ t in (0 : ℝ)..P, g t := by
  let n : ℤ := ⌈ℓ / P⌉
  have hn : ℓ / P ≤ (n : ℝ) := Int.le_ceil _
  have hn' : (n : ℝ) ≤ ℓ / P + 1 := (Int.ceil_lt_add_one _).le
  have hend : b ≤ a + n • P := by
    rw [zsmul_eq_mul]
    have hmul := (div_le_iff₀ hP).mp hn
    linarith
  have hi : (∫ t in a..a + n • P, g t) = (n : ℝ) * ∫ t in (0 : ℝ)..P, g t := by
    rw [hp.intervalIntegral_add_zsmul_eq n a (fun x y ↦ hg.intervalIntegrable x y),
      hp.intervalIntegral_add_eq a 0, zero_add, zsmul_eq_mul]
  calc
    _ ≤ ∫ t in a..a + n • P, g t :=
      intervalIntegral.integral_mono_interval le_rfl hab hend
        (Filter.Eventually.of_forall hpos) (hg.intervalIntegrable _ _)
    _ = _ := hi
    _ ≤ _ := mul_le_mul_of_nonneg_right hn'
      (intervalIntegral.integral_nonneg hP.le (fun t ht ↦ hpos t))

private theorem norm_attained_periodic_aux (F : ℝ →ᵇ ℂ) {P : ℝ} (hP : P ≠ 0)
    (hper : Function.Periodic F P) : ∃ x, ‖F‖ = ‖F x‖ := by
  have hcomp := hper.compact_of_continuous hP F.continuous
  obtain ⟨z, ⟨x, rfl⟩, hmax⟩ := hcomp.exists_isMaxOn (Set.range_nonempty F)
    continuous_norm.continuousOn
  refine ⟨x, le_antisymm ?_ (F.norm_coe_le_norm x)⟩
  apply (BoundedContinuousFunction.norm_le (norm_nonneg (F x))).mpr
  intro y
  exact hmax ⟨y, rfl⟩

private theorem freeSynth_norm_eighth_aux (L : ℝ) (hL : 0 < L) (M : ℝ) (hM : 1 ≤ M)
    (S : Finset ℤ) (hS : ∀ k ∈ S, |(k : ℝ) / L| < M) (c : ℤ → ℂ) (t : ℝ) :
    ‖freeSynth L S c t‖ ^ 8 ≤
      (4 * M * L + 1) * (2 * M * L + 1) ^ 2 / (2 * Real.pi * L) ^ 3 *
        (∑ k ∈ S, ‖c k‖ ^ 2) ^ 2 *
          ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖freeSynth L S c t x‖ ^ 4 := by
  let ct := fun k : ℤ ↦ Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) * c k
  have hct : (∑ k ∈ S, ‖ct k‖ ^ 2) = ∑ k ∈ S, ‖c k‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [ct]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hper := periodic_synthB L hL S ct
  obtain ⟨x, hx⟩ := norm_attained_periodic_aux (freeSynth L S c t) (by positivity) hper
  have h1 := norm_synthB_le L hL S ct x
  have h2 := norm_synthB_pow_four_le L hL M hM S hS ct x
  rw [hct] at h1
  have hcard : (S.card : ℝ) ≤ 2 * M * L + 1 := by
    have hs : S ⊆ modes L M := fun k hk ↦ (mem_modes L M hL k).mpr (hS k hk)
    have hc' : (S.card : ℝ) ≤ ((modes L M).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hs
    exact hc'.trans (card_modes_le L M hL (by linarith))
  have h1' : ‖freeSynth L S c t‖ ^ 4 ≤
      (2 * Real.pi * L)⁻¹ ^ 2 * (2 * M * L + 1) ^ 2 * (∑ k ∈ S, ‖c k‖ ^ 2) ^ 2 := by
    rw [hx]
    have hh := pow_le_pow_left₀ (norm_nonneg _) h1 4
    have hr : ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ))) ^ 4 = (2 * Real.pi * L)⁻¹ ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
      have he : ((2 * Real.pi * L) ^ (-(1 / 2 : ℝ))) ^ 2 = (2 * Real.pi * L)⁻¹ := by
        rw [← Real.rpow_mul_natCast (by positivity),
          show -(1 / 2 : ℝ) * (2 : ℕ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
      rw [he]
    have he (r : ℝ) (hr : 0 ≤ r) : Real.sqrt r ^ 4 = r ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hr]
    rw [mul_pow, mul_pow, hr, he _ (by positivity), he _ (by positivity)] at hh
    exact hh.trans (by gcongr)
  have h2' : ‖freeSynth L S c t‖ ^ 4 ≤ (2 * Real.pi * L)⁻¹ * (4 * M * L + 1) *
      ∫ y in (0 : ℝ)..2 * Real.pi * L, ‖freeSynth L S c t y‖ ^ 4 := by
    rw [hx]
    exact h2
  have hprod := mul_le_mul h1' h2' (by positivity : 0 ≤ ‖freeSynth L S c t‖ ^ 4)
    (by positivity : 0 ≤ (2 * Real.pi * L)⁻¹ ^ 2 * (2 * M * L + 1) ^ 2 *
      (∑ k ∈ S, ‖c k‖ ^ 2) ^ 2)
  rw [← pow_add] at hprod
  convert hprod using 1
  ring

private theorem lintegral_norm_pow_eq_aux {E : Type*} [NormedAddCommGroup E]
    (F : ℝ → E) (hF : Continuous F) (a b : ℝ) (hab : a ≤ b) (n : ℕ) :
    (∫⁻ t in Set.Icc a b, ‖F t‖ₑ ^ n) =
      ENNReal.ofReal (∫ t in a..b, ‖F t‖ ^ n) := by
  simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hInt : IntegrableOn (fun t ↦ ‖F t‖ ^ n) (Set.Icc a b) :=
    (hF.norm.pow n).continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Filter.Eventually.of_forall (fun t ↦ by positivity)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]

/-- The frequency-localized `L⁸` estimate with the explicit period-dependent constant. -/
theorem l8_block_estimate (L : ℝ) (hL : 0 < L) (ℓ : ℝ) (hℓ : 0 < ℓ) (a b : ℝ) (hab : a ≤ b)
    (hbaℓ : b - a ≤ ℓ) (M : ℝ) (hM : 1 ≤ M) (S : Finset ℤ) (hS : ∀ k ∈ S, |(k : ℝ) / L| < M)
    (c : ℤ → ℂ) :
    Continuous (freeSynth L S c) ∧
      ∫⁻ t in Set.Icc a b, ‖freeSynth L S c t‖ₑ ^ 8 ≤
        ENNReal.ofReal (blockConst L ℓ * M ^ 3) * (∑ k ∈ S, ‖c k‖ₑ ^ 2) ^ 4 := by
  have hcont := continuous_freeSynth_aux L S c
  refine ⟨hcont, ?_⟩
  let E := ∑ k ∈ S, ‖c k‖ ^ 2
  let P := 2 * Real.pi * L ^ 2
  let C₀ := (4 * L + 1) * (2 * L + 1) ^ 2 / (2 * Real.pi * L) ^ 3
  let g := fun t ↦ ∫ x in (0 : ℝ)..2 * Real.pi * L, ‖freeSynth L S c t x‖ ^ 4
  have hP : 0 < P := by dsimp [P]; positivity
  have hg : Continuous g := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have he : Continuous (fun z : ℝ × ℝ ↦ freeSynth L S c z.1 z.2) :=
      continuous_eval.comp ((hcont.comp continuous_fst).prodMk continuous_snd)
    exact he.norm.pow 4
  have hgp : Function.Periodic g P := by
    intro t
    dsimp [g]
    rw [periodic_freeSynth_aux L hL S c t]
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ intervalIntegral.integral_nonneg (by positivity)
    (fun x hx ↦ by positivity)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hE : 0 ≤ E := Finset.sum_nonneg (fun k hk ↦ sq_nonneg _)
  have hcoef : (4 * M * L + 1) * (2 * M * L + 1) ^ 2 / (2 * Real.pi * L) ^ 3 ≤ M ^ 3 * C₀ := by
    have h1 : 4 * M * L + 1 ≤ M * (4 * L + 1) := by nlinarith
    have h2 : 2 * M * L + 1 ≤ M * (2 * L + 1) := by nlinarith
    rw [show M ^ 3 * C₀ = (M * (4 * L + 1)) * (M * (2 * L + 1)) ^ 2 /
      (2 * Real.pi * L) ^ 3 by dsimp [C₀]; ring]
    gcongr
  have hb (t : ℝ) : ‖freeSynth L S c t‖ ^ 8 ≤ (M ^ 3 * C₀ * E ^ 2) * g t := by
    exact (freeSynth_norm_eighth_aux L hL M hM S hS c t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (sq_nonneg E)) (hg0 t))
  have ht : (∫ t in a..b, ‖freeSynth L S c t‖ ^ 8) ≤
      blockConst L ℓ * M ^ 3 * E ^ 4 := by
    calc
      _ ≤ ∫ t in a..b, (M ^ 3 * C₀ * E ^ 2) * g t :=
        intervalIntegral.integral_mono hab ((hcont.norm.pow 8).intervalIntegrable _ _)
          ((continuous_const.mul hg).intervalIntegrable _ _) hb
      _ = (M ^ 3 * C₀ * E ^ 2) * ∫ t in a..b, g t := intervalIntegral.integral_const_mul _ _
      _ ≤ (M ^ 3 * C₀ * E ^ 2) * ((ℓ / P + 1) * (2 * L * E ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (periodic_integral_bound_aux hP hℓ hab hbaℓ hg hgp hg0).trans
          (mul_le_mul_of_nonneg_left (l4_strichartz L hL S c) (by positivity))
      _ = _ := by dsimp [C₀, P, blockConst]; ring
  rw [lintegral_norm_pow_eq_aux _ hcont a b hab 8]
  have hsum : (∑ k ∈ S, ‖c k‖ₑ ^ 2) = ENNReal.ofReal E := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ sq_nonneg _)).symm
  rw [hsum, ← ENNReal.ofReal_pow hE, ← ENNReal.ofReal_mul (by
    dsimp [blockConst]
    positivity)]
  exact ENNReal.ofReal_le_ofReal ht

private theorem freeSynth_blocks_aux (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ) :
    ∃ K : ℕ, freeSynth L S c = ∑ j ∈ Finset.range (K + 1),
      freeSynth L (S ∩ blockModes L j) c := by
  classical
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (∑ k ∈ S, |(k : ℝ) / L| + 1)
    (by norm_num : 1 < (2 : ℝ))
  have hsub : S ⊆ modes L (2 ^ K) := by
    intro k hk
    apply (mem_modes L (2 ^ K) hL k).mpr
    have hs : |(k : ℝ) / L| ≤ ∑ i ∈ S, |(i : ℝ) / L| :=
      Finset.single_le_sum (fun (i : ℤ) hi ↦ abs_nonneg ((i : ℝ) / L)) hk
    linarith
  obtain ⟨hu, hdisj⟩ := modes_pow_eq_biUnion L hL K
  have hset : S = (Finset.range (K + 1)).biUnion (fun j ↦ S ∩ blockModes L j) := by
    ext k
    simp only [Finset.mem_biUnion, Finset.mem_inter]
    constructor
    · intro hk
      have hm := hsub hk
      rw [hu] at hm
      obtain ⟨j, hj, hk'⟩ := Finset.mem_biUnion.mp hm
      exact ⟨j, hj, hk, hk'⟩
    · rintro ⟨j, hj, hk, hk'⟩
      exact hk
  have hd : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ)
      (fun j ↦ S ∩ blockModes L j) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
  refine ⟨K, ?_⟩
  funext t
  rw [Finset.sum_apply]
  unfold freeSynth synthB
  conv_lhs => rw [hset, Finset.sum_biUnion hd]

private theorem dyadic_energy_aux (L : ℝ) (hL : 0 < L) (S : Finset ℤ) (c : ℤ → ℂ) (j : ℕ) :
    (∑ k ∈ S ∩ blockModes L j, ‖c k‖ ^ 2) ≤
      (((2 : ℝ) ^ j / 2) ^ (-(2 * sigma))) *
        ∑ k ∈ S, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖c k‖ ^ 2 := by
  let m := (2 : ℝ) ^ j / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have hq : 0 ≤ 2 * sigma := by unfold sigma; norm_num
  have hpoint (k : ℤ) (hk : k ∈ blockModes L j) : m ≤ jp ((k : ℝ) / L) := by
    have hj1 : 1 ≤ jp ((k : ℝ) / L) := by
      have hs : jp ((k : ℝ) / L) ^ 2 = 1 + ((k : ℝ) / L) ^ 2 := Real.sq_sqrt (by positivity)
      have hn : 0 ≤ jp ((k : ℝ) / L) := Real.sqrt_nonneg _
      nlinarith only [hs, hn, sq_nonneg ((k : ℝ) / L)]
    have hja : |(k : ℝ) / L| ≤ jp ((k : ℝ) / L) := by
      have hs : jp ((k : ℝ) / L) ^ 2 = 1 + ((k : ℝ) / L) ^ 2 := Real.sq_sqrt (by positivity)
      have hn : 0 ≤ jp ((k : ℝ) / L) := Real.sqrt_nonneg _
      nlinarith only [hs, hn, sq_abs ((k : ℝ) / L), abs_nonneg ((k : ℝ) / L)]
    cases j with
    | zero => dsimp [m]; norm_num; linarith
    | succ j =>
      have hh := ((mem_blockModes L hL (j + 1) k (by omega)).mp hk).1
      dsimp [m]
      rw [pow_succ]
      have he : (2 : ℝ) ^ j * 2 / 2 = 2 ^ j := by ring
      rw [he]
      have hl : (2 : ℝ) ^ j ≤ |(k : ℝ) / L| := by
        simpa only [Nat.add_sub_cancel] using hh
      exact hl.trans hja
  calc
    _ ≤ ∑ k ∈ S ∩ blockModes L j,
        m ^ (-(2 * sigma)) * (jp ((k : ℝ) / L) ^ (2 * sigma) * ‖c k‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := (Finset.mem_inter.mp hk).2
      have he : 1 = m ^ (-(2 * sigma)) * m ^ (2 * sigma) := by
        rw [← Real.rpow_add hm, neg_add_cancel, Real.rpow_zero]
      have hw : 1 ≤ m ^ (-(2 * sigma)) * jp ((k : ℝ) / L) ^ (2 * sigma) := by
        rw [he]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le (hpoint k hk') hq) (by positivity)
      calc
        _ = 1 * ‖c k‖ ^ 2 := (one_mul _).symm
        _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = m ^ (-(2 * sigma)) * ∑ k ∈ S ∩ blockModes L j,
        jp ((k : ℝ) / L) ^ (2 * sigma) * ‖c k‖ ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
      intro k hk hk'
      exact mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _)

private theorem dyadic_factor_aux (j : ℕ) :
    (2 : ℝ) ^ (3 * j) * ((((2 : ℝ) ^ j / 2) ^ (-(2 * sigma))) ^ 4) =
      ((2 : ℝ) ^ sigma * ((2 : ℝ) ^ (3 / 8 - sigma)) ^ j) ^ 8 := by
  have hm : (2 : ℝ) ^ j / 2 = (2 : ℝ) ^ ((j : ℝ) - 1) := by
    rw [Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast]
  rw [hm, ← Real.rpow_mul (by norm_num), ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    mul_pow, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
    ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

private theorem block_elp_bound_aux (L : ℝ) (hL : 0 < L) (ℓ : ℝ) (hℓ : 0 < ℓ)
    (a b : ℝ) (hab : a ≤ b) (hba : b - a ≤ ℓ) (S : Finset ℤ) (c : ℤ → ℂ) (j : ℕ) :
    eLpNorm (freeSynth L (S ∩ blockModes L j) c) 8 (volume.restrict (Set.Icc a b)) ≤
      ENNReal.ofReal ((blockConst L ℓ) ^ (1 / 8 : ℝ) *
        ((2 : ℝ) ^ sigma * ((2 : ℝ) ^ (3 / 8 - sigma)) ^ j) *
          Real.sqrt (∑ k ∈ S, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖c k‖ ^ 2)) := by
  let B := blockConst L ℓ
  let T := S ∩ blockModes L j
  let W := ∑ k ∈ S, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖c k‖ ^ 2
  let E := ∑ k ∈ T, ‖c k‖ ^ 2
  let A := ((2 : ℝ) ^ j / 2) ^ (-(2 * sigma))
  let δ := (2 : ℝ) ^ sigma * ((2 : ℝ) ^ (3 / 8 - sigma)) ^ j
  have hB : 0 < B := by dsimp [B, blockConst]; positivity
  have hW : 0 ≤ W := Finset.sum_nonneg (fun k hk ↦ mul_nonneg
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _))
  have hE : 0 ≤ E := Finset.sum_nonneg (fun k hk ↦ sq_nonneg _)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hT : ∀ k ∈ T, |(k : ℝ) / L| < (2 : ℝ) ^ j := by
    intro k hk
    have hk' := (Finset.mem_inter.mp hk).2
    cases j with
    | zero => exact (mem_modes L 1 hL k).mp hk'
    | succ j => exact ((mem_blockModes L hL (j + 1) k (by omega)).mp hk').2
  have hb := (l8_block_estimate L hL ℓ hℓ a b hab hba ((2 : ℝ) ^ j)
    (one_le_pow₀ (by norm_num)) T hT c).2
  have he : (∑ k ∈ T, ‖c k‖ₑ ^ 2) = ENNReal.ofReal E := by
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k hk ↦ sq_nonneg _)).symm
  rw [he, ← ENNReal.ofReal_pow hE, ← ENNReal.ofReal_mul (by positivity)] at hb
  have hEW : E ≤ A * W := dyadic_energy_aux L hL S c j
  have hroot : (B ^ (1 / 8 : ℝ)) ^ 8 = B := by
    simpa only [one_div, Nat.cast_ofNat] using
      Real.rpow_inv_natCast_pow hB.le (by norm_num : (8 : ℕ) ≠ 0)
  have hsqrt : Real.sqrt W ^ 8 = W ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt hW]
  have hfac : B * ((2 : ℝ) ^ j) ^ 3 * (A * W) ^ 4 =
      (B ^ (1 / 8 : ℝ) * δ * Real.sqrt W) ^ 8 := by
    have hj : ((2 : ℝ) ^ j) ^ 3 = 2 ^ (3 * j) := by rw [← pow_mul, Nat.mul_comm j 3]
    rw [mul_pow, mul_pow, mul_pow, hroot, hsqrt, hj]
    change B * 2 ^ (3 * j) * (A ^ 4 * W ^ 4) = B * δ ^ 8 * W ^ 4
    rw [show B * 2 ^ (3 * j) * (A ^ 4 * W ^ 4) = B * (2 ^ (3 * j) * A ^ 4) * W ^ 4 by ring]
    rw [dyadic_factor_aux]
  have hpow : (∫⁻ t in Set.Icc a b, ‖freeSynth L T c t‖ₑ ^ 8) ≤
      ENNReal.ofReal ((B ^ (1 / 8 : ℝ) * δ * Real.sqrt W) ^ 8) := by
    apply hb.trans
    apply ENNReal.ofReal_le_ofReal
    rw [← hfac]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hE hEW 4) (by positivity)
  apply (ENNReal.pow_le_pow_left_iff (n := 8) (by norm_num)).mp
  have hm := eLpNorm_nnreal_pow_eq_lintegral (μ := volume.restrict (Set.Icc a b))
    (p := (8 : NNReal)) (by norm_num) (continuous_freeSynth_aux L T c).aestronglyMeasurable
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at hm
  change eLpNorm (freeSynth L T c) 8 (volume.restrict (Set.Icc a b)) ^ 8 ≤
    ENNReal.ofReal (B ^ (1 / 8 : ℝ) * δ * Real.sqrt W) ^ 8
  rw [hm, ← ENNReal.ofReal_pow (by positivity)]
  exact hpow

/-- The `L⁸` estimate from `H^sigma`, obtained by summing a decaying dyadic series. -/
theorem l8_estimate (L : ℝ) (hL : 0 < L) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a b : ℝ, a ≤ b → b - a ≤ ℓ → ∀ (S : Finset ℤ) (c : ℤ → ℂ),
      ∫⁻ t in Set.Icc a b, ‖freeSynth L S c t‖ₑ ^ 8 ≤
        ENNReal.ofReal C *
          (∑ k ∈ S, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖c k‖ₑ ^ 2) ^ 4 := by
  let r := (2 : ℝ) ^ (3 / 8 - sigma)
  let B := blockConst L ℓ
  let K := B ^ (1 / 8 : ℝ) * (2 : ℝ) ^ sigma * (1 - r)⁻¹
  have hr0 : 0 < r := by dsimp [r]; positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by unfold sigma; norm_num)
  have hB : 0 < B := by dsimp [B, blockConst]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K ^ 8, by positivity, ?_⟩
  intro a b hab hba S c
  let μ := volume.restrict (Set.Icc a b)
  let W := ∑ k ∈ S, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖c k‖ ^ 2
  have hW : 0 ≤ W := Finset.sum_nonneg (fun k hk ↦ mul_nonneg
    (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _))
  obtain ⟨N, hdecomp⟩ := freeSynth_blocks_aux L hL S c
  have hseries : ∀ n : ℕ, (∑ j ∈ Finset.range n, r ^ j) ≤ (1 - r)⁻¹ := by
    have hr : ‖r‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    intro n
    exact (summable_geometric_of_norm_lt_one hr).sum_le_tsum (Finset.range n)
      (fun j hj ↦ pow_nonneg hr0.le j) |>.trans_eq (tsum_geometric_of_norm_lt_one hr)
  have hnorm : eLpNorm (freeSynth L S c) 8 μ ≤ ENNReal.ofReal (K * Real.sqrt W) := by
    calc
      _ = eLpNorm (∑ j ∈ Finset.range (N + 1), freeSynth L (S ∩ blockModes L j) c) 8 μ := by
        rw [hdecomp]
      _ ≤ ∑ j ∈ Finset.range (N + 1), eLpNorm (freeSynth L (S ∩ blockModes L j) c) 8 μ :=
        eLpNorm_sum_le (by norm_num)
      _ ≤ ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal
          (B ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ sigma * r ^ j) * Real.sqrt W) := by
        apply Finset.sum_le_sum
        intro j hj
        exact block_elp_bound_aux L hL ℓ hℓ a b hab hba S c j
      _ = ENNReal.ofReal (B ^ (1 / 8 : ℝ) * (2 : ℝ) ^ sigma *
          (∑ j ∈ Finset.range (N + 1), r ^ j) * Real.sqrt W) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j hj ↦ by positivity)]
        congr 1
        simp_rw [mul_assoc]
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        dsimp [K]
        gcongr
        exact hseries (N + 1)
  have hm := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := (8 : NNReal)) (by norm_num)
    (continuous_freeSynth_aux L S c).aestronglyMeasurable
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat, ENNReal.rpow_ofNat] at hm
  have hWe : (∑ k ∈ S, ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖c k‖ₑ ^ 2) =
      ENNReal.ofReal W := by
    symm
    dsimp [W]
    rw [ENNReal.ofReal_sum_of_nonneg (s := S)
      (f := fun k : ℤ ↦ jp ((k : ℝ) / L) ^ (2 * sigma) * ‖c k‖ ^ 2)
      (fun k hk ↦ mul_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) (sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro k hk
    rw [ENNReal.ofReal_mul (show 0 ≤ jp ((k : ℝ) / L) ^ (2 * sigma) from
      Real.rpow_nonneg (Real.sqrt_nonneg _) _),
      ENNReal.ofReal_pow (norm_nonneg (c k)), ofReal_norm]
  have hsqrt : Real.sqrt W ^ 8 = W ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, Real.sq_sqrt hW]
  rw [hWe]
  calc
    _ = eLpNorm (freeSynth L S c) 8 μ ^ 8 := hm.symm
    _ ≤ ENNReal.ofReal (K * Real.sqrt W) ^ 8 := ENNReal.pow_le_pow_left hnorm
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by positivity), mul_pow, hsqrt,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hW]

end InfiniteVolume.Periodic

end
