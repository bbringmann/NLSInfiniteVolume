module

public import InfiniteVolume.Probability.GaussianFamily
import InfiniteVolume.Probability.TailMoment
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Gaussian chaining on a parabolic box

Lemma S3.4 of `docs/notes/stochastic-heat-langevin.md`: for a complex Gaussian family on the
parabolic dyadic grid of a unit box with parabolic increment bounds, the supremum has moments
`C₀√(Aq)` and the tail `e^{-λ}` at level `eC₀√(Aλ)`, with `C₀ = 150`, and the family is almost
surely uniformly continuous on the grid. Replaces the two-parameter Kolmogorov–Chentsov theorem.
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Stochastic

/-- The parabolic dyadic grid `D_Q = ⋃_m G_m` of `Q = [t₀, t₀ + 1] × [x₀, x₀ + 1]` (temporal mesh
`4^{-m}`, spatial mesh `2^{-m}`). -/
def parabolicGrid (t₀ x₀ : ℝ) : Set (ℝ × ℝ) :=
  {d | ∃ m i j : ℕ, i ≤ 4 ^ m ∧ j ≤ 2 ^ m ∧ d = (t₀ + i / 4 ^ m, x₀ + j / 2 ^ m)}

/-- The universal chaining constant `C₀` of Lemma S3.4 (`C₀ ≤ 150` works). -/
def chainC0 : ℝ := 150

private abbrev GridIndex (m : ℕ) := Fin (4 ^ m + 1) × Fin (2 ^ m + 1)

private def gridPoint (t₀ x₀ : ℝ) (m : ℕ) (i : GridIndex m) : ℝ × ℝ :=
  (t₀ + (i.1 : ℕ) / (4 : ℝ) ^ m, x₀ + (i.2 : ℕ) / (2 : ℝ) ^ m)

private def gridFinset (t₀ x₀ : ℝ) (m : ℕ) : Finset (ℝ × ℝ) := by
  classical
  exact ((Finset.range (4 ^ m + 1)).product (Finset.range (2 ^ m + 1))).image
    (fun ij : ℕ × ℕ => (t₀ + ij.1 / (4 : ℝ) ^ m, x₀ + ij.2 / (2 : ℝ) ^ m))

private theorem mem_gridFinset_iff (t₀ x₀ : ℝ) (m : ℕ) (d : ℝ × ℝ) :
    d ∈ gridFinset t₀ x₀ m ↔ ∃ i : GridIndex m, d = gridPoint t₀ x₀ m i := by
  classical
  constructor
  · intro hd
    obtain ⟨⟨i, j⟩, hij, heq⟩ := Finset.mem_image.mp hd
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hij).1
    have hj := Finset.mem_range.mp (Finset.mem_product.mp hij).2
    exact ⟨(⟨i, hi⟩, ⟨j, hj⟩), heq.symm⟩
  · rintro ⟨i, rfl⟩
    apply Finset.mem_image.mpr
    exact ⟨(i.1, i.2), Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr i.1.isLt, Finset.mem_range.mpr i.2.isLt⟩, rfl⟩

private theorem gridPoint_mem (t₀ x₀ : ℝ) (m : ℕ) (i : GridIndex m) :
    gridPoint t₀ x₀ m i ∈ parabolicGrid t₀ x₀ := by
  refine ⟨m, i.1, i.2, by omega, by omega, ?_⟩
  simp [gridPoint]

private def gridParent (m : ℕ) (i : GridIndex (m + 1)) : GridIndex m :=
  (⟨i.1 / 4, by
    have hi := i.1.isLt
    have hp : 4 ^ (m + 1) = 4 ^ m * 4 := pow_succ _ _
    omega⟩,
   ⟨i.2 / 2, by
    have hi := i.2.isLt
    have hp : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ _ _
    omega⟩)

private theorem grid_covers (t₀ x₀ : ℝ) (d : ℝ × ℝ) (hd : d ∈ parabolicGrid t₀ x₀) :
    ∃ (m : ℕ) (i : GridIndex m), d = gridPoint t₀ x₀ m i := by
  classical
  obtain ⟨m, i, j, hi, hj, rfl⟩ := hd
  refine ⟨m, ?_⟩
  apply (mem_gridFinset_iff t₀ x₀ m _).mp
  apply Finset.mem_image.mpr
  refine ⟨(i, j), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩, ?_⟩
  simp

private theorem parabolicGrid_countable (t₀ x₀ : ℝ) : (parabolicGrid t₀ x₀).Countable := by
  apply (Set.countable_range (fun n : ℕ × ℕ × ℕ =>
    (t₀ + (n.2.1 : ℝ) / (4 : ℝ) ^ n.1, x₀ + (n.2.2 : ℝ) / (2 : ℝ) ^ n.1))).mono
  intro d hd
  obtain ⟨m, i, j, _, _, rfl⟩ := hd
  exact ⟨(m, i, j), by simp⟩

private theorem gaussian_integrable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y) (i : ι) : Integrable (Y i) P := by
  apply Integrable.re_im_iff.mp
  constructor
  · simpa using (hY.1.hasGaussianLaw_eval (i, false)).integrable
  · simpa using (hY.1.hasGaussianLaw_eval (i, true)).integrable

private theorem gaussian_re {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y) (i : ι) :
    HasGaussianLaw (fun ω => (Y i ω).re) P ∧ ∫ ω, (Y i ω).re ∂P = 0 := by
  refine ⟨by simpa using hY.1.hasGaussianLaw_eval (i, false), ?_⟩
  change (∫ ω, RCLike.re (Y i ω) ∂P) = 0
  rw [integral_re (gaussian_integrable hY i), hY.2.2 i]
  rfl

private theorem gaussian_im {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y) (i : ι) :
    HasGaussianLaw (fun ω => (Y i ω).im) P ∧ ∫ ω, (Y i ω).im ∂P = 0 := by
  refine ⟨by simpa using hY.1.hasGaussianLaw_eval (i, true), ?_⟩
  change (∫ ω, RCLike.im (Y i ω) ∂P) = 0
  rw [integral_im (gaussian_integrable hY i), hY.2.2 i]
  rfl

private theorem gaussian_sub_re {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y) (i j : ι) :
    HasGaussianLaw (fun ω => (Y i ω - Y j ω).re) P ∧
      ∫ ω, (Y i ω - Y j ω).re ∂P = 0 := by
  refine ⟨by simpa using (hY.1.hasGaussianLaw_fun_sub
    (s := (i, false)) (t := (j, false))), ?_⟩
  simp only [Complex.sub_re]
  rw [integral_sub ((gaussian_re hY i).1.integrable) ((gaussian_re hY j).1.integrable),
    (gaussian_re hY i).2, (gaussian_re hY j).2, sub_self]

private theorem gaussian_sub_im {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y) (i j : ι) :
    HasGaussianLaw (fun ω => (Y i ω - Y j ω).im) P ∧
      ∫ ω, (Y i ω - Y j ω).im ∂P = 0 := by
  refine ⟨by simpa using (hY.1.hasGaussianLaw_fun_sub
    (s := (i, true)) (t := (j, true))), ?_⟩
  simp only [Complex.sub_im]
  rw [integral_sub ((gaussian_im hY i).1.integrable) ((gaussian_im hY j).1.integrable),
    (gaussian_im hY i).2, (gaussian_im hY j).2, sub_self]

private theorem grid_div_error (b m i : ℕ) (hb : 0 < b) :
    0 ≤ (i : ℝ) / (b : ℝ) ^ (m + 1) - (i / b : ℕ) / (b : ℝ) ^ m ∧
    (i : ℝ) / (b : ℝ) ^ (m + 1) - (i / b : ℕ) / (b : ℝ) ^ m ≤
      1 / (b : ℝ) ^ m := by
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hi : (i : ℝ) = (i % b : ℕ) + (b : ℝ) * (i / b : ℕ) := by
    exact_mod_cast (Nat.mod_add_div i b).symm
  have hmod : ((i % b : ℕ) : ℝ) < b := by exact_mod_cast Nat.mod_lt i hb
  have heq : (i : ℝ) / (b : ℝ) ^ (m + 1) - (i / b : ℕ) / (b : ℝ) ^ m =
      (i % b : ℕ) / (b : ℝ) ^ (m + 1) := by
    rw [pow_succ]
    field_simp
    nlinarith
  rw [heq]
  constructor
  · positivity
  · rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
    nlinarith [pow_pos hbR m]

private theorem grid_parent_distance (t₀ x₀ : ℝ) (m : ℕ) (i : GridIndex (m + 1)) :
    |(gridPoint t₀ x₀ (m + 1) i).1 - (gridPoint t₀ x₀ m (gridParent m i)).1| ^
        (1 / 2 : ℝ) +
      |(gridPoint t₀ x₀ (m + 1) i).2 - (gridPoint t₀ x₀ m (gridParent m i)).2| ≤
        2 * (1 / 2 : ℝ) ^ m := by
  have ht := grid_div_error 4 m i.1 (by norm_num)
  have hx := grid_div_error 2 m i.2 (by norm_num)
  norm_num only [Nat.cast_ofNat] at ht hx
  dsimp [gridPoint, gridParent]
  simp only [add_sub_add_left_eq_sub, abs_of_nonneg ht.1, abs_of_nonneg hx.1]
  rw [← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt ((i.1 : ℕ) / (4 : ℝ) ^ (m + 1) -
      (i.1 / 4 : ℕ) / (4 : ℝ) ^ m) ≤ (1 / 2 : ℝ) ^ m := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    convert ht.2 using 1
    simp only [one_div, inv_pow, inv_inj]
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have hx' : (i.2 : ℕ) / (2 : ℝ) ^ (m + 1) - (i.2 / 2 : ℕ) / (2 : ℝ) ^ m ≤
      (1 / 2 : ℝ) ^ m := by simpa [div_pow] using hx.2
  linarith

private theorem gaussian_memLp_two {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : ι → Ω → ℂ} (hY : IsComplexGaussianFamily P Y) (i : ι) : MemLp (Y i) 2 P := by
  apply memLp_re_im_iff.mp
  exact ⟨(gaussian_re hY i).1.memLp_two, (gaussian_im hY i).1.memLp_two⟩

private def baseMaximum {Ω : Type*} (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i : GridIndex 0, ‖X (gridPoint t₀ x₀ 0 i) ω‖ₑ

private def levelMaximum {Ω : Type*} (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ i : GridIndex (m + 1), ‖X (gridPoint t₀ x₀ (m + 1) i) ω -
    X (gridPoint t₀ x₀ m (gridParent m i)) ω‖ₑ

private theorem grid_zero_distance (t₀ x₀ : ℝ) (i : GridIndex 0) :
    |(gridPoint t₀ x₀ 0 i).1 - t₀| ^ (1 / 2 : ℝ) +
      |(gridPoint t₀ x₀ 0 i).2 - x₀| ≤ 2 := by
  have hi : i.1.val ≤ 1 := by simpa using Nat.le_of_lt_succ i.1.isLt
  have hj : i.2.val ≤ 1 := by simpa using Nat.le_of_lt_succ i.2.isLt
  have hi' : (i.1.val : ℝ) ≤ 1 := by exact_mod_cast hi
  have hj' : (i.2.val : ℝ) ≤ 1 := by exact_mod_cast hj
  dsimp [gridPoint]
  simp only [pow_zero, div_one, add_sub_cancel_left, Nat.abs_cast]
  rw [← Real.sqrt_eq_rpow]
  have hs : Real.sqrt (i.1.val : ℝ) ≤ 1 := (Real.sqrt_le_one).mpr hi'
  linarith

private theorem point_enorm_le_chain {Ω : Type*} (t₀ x₀ : ℝ)
    (X : ℝ × ℝ → Ω → ℂ) (ω : Ω) (m : ℕ) (i : GridIndex m) :
    ‖X (gridPoint t₀ x₀ m i) ω‖ₑ ≤ baseMaximum t₀ x₀ X ω +
      ∑ n ∈ Finset.range m, levelMaximum t₀ x₀ X n ω := by
  induction m with
  | zero => simpa [baseMaximum] using
      (le_iSup (fun j : GridIndex 0 => ‖X (gridPoint t₀ x₀ 0 j) ω‖ₑ) i)
  | succ m ih =>
    calc
      _ = ‖(X (gridPoint t₀ x₀ (m + 1) i) ω -
          X (gridPoint t₀ x₀ m (gridParent m i)) ω) +
          X (gridPoint t₀ x₀ m (gridParent m i)) ω‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖X (gridPoint t₀ x₀ (m + 1) i) ω -
          X (gridPoint t₀ x₀ m (gridParent m i)) ω‖ₑ +
          ‖X (gridPoint t₀ x₀ m (gridParent m i)) ω‖ₑ := enorm_add_le _ _
      _ ≤ levelMaximum t₀ x₀ X m ω +
          (baseMaximum t₀ x₀ X ω + ∑ n ∈ Finset.range m, levelMaximum t₀ x₀ X n ω) :=
        add_le_add (show _ ≤ levelMaximum t₀ x₀ X m ω from le_iSup
          (fun j : GridIndex (m + 1) => ‖X (gridPoint t₀ x₀ (m + 1) j) ω -
            X (gridPoint t₀ x₀ m (gridParent m j)) ω‖ₑ) i) (ih (gridParent m i))
      _ = _ := by rw [Finset.sum_range_succ]; ac_rfl

private theorem sup_enorm_le_chain {Ω : Type*} (t₀ x₀ : ℝ)
    (X : ℝ × ℝ → Ω → ℂ) (ω : Ω) :
    (⨆ d ∈ parabolicGrid t₀ x₀, ‖X d ω‖ₑ) ≤
      baseMaximum t₀ x₀ X ω + ∑' m, levelMaximum t₀ x₀ X m ω := by
  refine iSup₂_le fun d hd => ?_
  obtain ⟨m, i, rfl⟩ := grid_covers t₀ x₀ d hd
  apply (point_enorm_le_chain t₀ x₀ X ω m i).trans
  exact add_le_add le_rfl (sum_le_tsum (Finset.range m))

private theorem baseMaximum_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t₀ x₀ A : ℝ) (hA : 0 < A) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d))
    (h0 : ∫ ω, ‖X (t₀, x₀) ω‖ ^ 2 ∂P ≤ A)
    (hinc : ∀ d ∈ parabolicGrid t₀ x₀, ∀ d' ∈ parabolicGrid t₀ x₀,
      ∫ ω, ‖X d ω - X d' ω‖ ^ 2 ∂P ≤
        A * (|d.1 - d'.1| ^ (1 / 2 : ℝ) + |d.2 - d'.2|)) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, baseMaximum t₀ x₀ X ω ^ q ∂P) ^ (1 / q) ≤
      ENNReal.ofReal (6 * Real.sqrt (6 * A) * Real.sqrt (q + Real.log 4)) := by
  have hbase : (t₀, x₀) ∈ parabolicGrid t₀ x₀ := by
    refine ⟨0, 0, 0, by norm_num, by norm_num, ?_⟩
    simp
  let g (i : GridIndex 0) : parabolicGrid t₀ x₀ :=
    ⟨gridPoint t₀ x₀ 0 i, gridPoint_mem t₀ x₀ 0 i⟩
  let b : parabolicGrid t₀ x₀ := ⟨(t₀, x₀), hbase⟩
  have hvar (i : GridIndex 0) : ∫ ω, ‖X (gridPoint t₀ x₀ 0 i) ω‖ ^ 2 ∂P ≤
      Real.sqrt (6 * A) ^ 2 := by
    have hgi := gaussian_memLp_two hX (g i)
    have hbi := gaussian_memLp_two hX b
    have hd := hinc (g i) (g i).2 b b.2
    have hdist := grid_zero_distance t₀ x₀ i
    have hdiff : ∫ ω, ‖X (g i) ω - X b ω‖ ^ 2 ∂P ≤ 2 * A := by
      apply hd.trans
      dsimp [g, b] at *
      nlinarith
    rw [Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∫ ω, 2 * ‖X (g i) ω - X b ω‖ ^ 2 + 2 * ‖X b ω‖ ^ 2 ∂P := by
        apply integral_mono_ae (hgi.integrable_norm_pow (by norm_num : 2 ≠ 0))
          (((hgi.sub hbi).integrable_norm_pow (by norm_num : 2 ≠ 0)).const_mul 2 |>.add
            ((hbi.integrable_norm_pow (by norm_num : 2 ≠ 0)).const_mul 2))
        filter_upwards with ω
        dsimp only [Pi.add_apply, Pi.sub_apply]
        have htri := norm_add_le (X (g i) ω - X b ω) (X b ω)
        rw [sub_add_cancel] at htri
        have hn := norm_nonneg (X (g i) ω)
        nlinarith [sq_nonneg (‖X (g i) ω - X b ω‖ - ‖X b ω‖)]
      _ = 2 * (∫ ω, ‖X (g i) ω - X b ω‖ ^ 2 ∂P) +
          2 * (∫ ω, ‖X b ω‖ ^ 2 ∂P) := by
        rw [integral_add (f := fun ω => 2 * ‖X (g i) ω - X b ω‖ ^ 2)
          (g := fun ω => 2 * ‖X b ω‖ ^ 2)
          (((hgi.sub hbi).integrable_norm_pow (by norm_num : 2 ≠ 0)).const_mul 2)
          ((hbi.integrable_norm_pow (by norm_num : 2 ≠ 0)).const_mul 2),
          integral_const_mul, integral_const_mul]
      _ ≤ 6 * A := by dsimp [b]; linarith
  have h := lintegral_iSup_norm_rpow_le P
    (fun i : GridIndex 0 => X (gridPoint t₀ x₀ 0 i))
    (fun i => hX.2.1 (g i)) (fun i => gaussian_re hX (g i))
    (fun i => gaussian_im hX (g i)) _ (Real.sqrt_nonneg _) hvar q hq
  simpa only [baseMaximum, Fintype.card_prod, Fintype.card_fin, pow_zero, Nat.reduceAdd,
    Nat.reduceMul, Nat.cast_ofNat] using h

private theorem levelMaximum_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t₀ x₀ A : ℝ) (hA : 0 < A) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d))
    (hinc : ∀ d ∈ parabolicGrid t₀ x₀, ∀ d' ∈ parabolicGrid t₀ x₀,
      ∫ ω, ‖X d ω - X d' ω‖ ^ 2 ∂P ≤
        A * (|d.1 - d'.1| ^ (1 / 2 : ℝ) + |d.2 - d'.2|))
    (m : ℕ) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, levelMaximum t₀ x₀ X m ω ^ q ∂P) ^ (1 / q) ≤
      ENNReal.ofReal (6 * Real.sqrt (2 * A * (1 / 2 : ℝ) ^ m) *
        Real.sqrt (q + Real.log ((4 ^ (m + 1) + 1) * (2 ^ (m + 1) + 1)))) := by
  let g (i : GridIndex (m + 1)) : parabolicGrid t₀ x₀ :=
    ⟨gridPoint t₀ x₀ (m + 1) i, gridPoint_mem t₀ x₀ (m + 1) i⟩
  let b (i : GridIndex (m + 1)) : parabolicGrid t₀ x₀ :=
    ⟨gridPoint t₀ x₀ m (gridParent m i), gridPoint_mem t₀ x₀ m (gridParent m i)⟩
  have hvar (i : GridIndex (m + 1)) : ∫ ω, ‖X (g i) ω - X (b i) ω‖ ^ 2 ∂P ≤
      Real.sqrt (2 * A * (1 / 2 : ℝ) ^ m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    apply (hinc (g i) (g i).2 (b i) (b i).2).trans
    have hd := grid_parent_distance t₀ x₀ m i
    dsimp [g, b] at *
    nlinarith
  have h := lintegral_iSup_norm_rpow_le P
    (fun i : GridIndex (m + 1) => fun ω => X (g i) ω - X (b i) ω)
    (fun i => (hX.2.1 (g i)).sub (hX.2.1 (b i)))
    (fun i => gaussian_sub_re hX (g i) (b i))
    (fun i => gaussian_sub_im hX (g i) (b i)) _ (Real.sqrt_nonneg _) hvar q hq
  simpa only [levelMaximum, g, b, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using h

private theorem log_grid_card_le (m : ℕ) :
    Real.log (((4 : ℝ) ^ (m + 1) + 1) * (2 ^ (m + 1) + 1)) ≤ 3 * m + 5 := by
  have h4 : 1 ≤ (4 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have h2 : 1 ≤ (2 : ℝ) ^ (m + 1) := one_le_pow₀ (by norm_num)
  have hc : ((4 : ℝ) ^ (m + 1) + 1) * (2 ^ (m + 1) + 1) ≤
      (2 * 4 ^ (m + 1)) * (2 * 2 ^ (m + 1)) := by nlinarith
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  calc
    _ ≤ Real.log ((2 * (4 : ℝ) ^ (m + 1)) * (2 * 2 ^ (m + 1))) :=
      Real.log_le_log (by positivity) hc
    _ = (3 * (m : ℝ) + 5) * Real.log 2 := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow, hlog4]
      push_cast
      ring
    _ ≤ 3 * m + 5 := by nlinarith

private theorem chaining_base_scalar (A q : ℝ) (hA : 0 < A) (hq : 1 ≤ q) :
    6 * Real.sqrt (6 * A) * Real.sqrt (q + Real.log 4) ≤ 30 * Real.sqrt (A * q) := by
  have hlog : Real.log 4 ≤ 3 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  have h1 : Real.sqrt (6 * A) ≤ (5 / 2) * Real.sqrt A := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hA.le]
  have h2 : Real.sqrt (q + Real.log 4) ≤ 2 * Real.sqrt q := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ q)]
  calc
    _ ≤ 6 * ((5 / 2) * Real.sqrt A) * (2 * Real.sqrt q) := by gcongr
    _ = _ := by rw [Real.sqrt_mul hA.le]; ring

private theorem chaining_level_scalar (A q : ℝ) (m : ℕ) (hA : 0 < A) (hq : 1 ≤ q) :
    6 * Real.sqrt (2 * A * (1 / 2 : ℝ) ^ m) *
      Real.sqrt (q + Real.log (((4 : ℝ) ^ (m + 1) + 1) * (2 ^ (m + 1) + 1))) ≤
        (9 / 2 : ℝ) * (m + 5) * (5 / 7 : ℝ) ^ m * Real.sqrt (A * q) := by
  have hp : (1 / 2 : ℝ) ^ m ≤ ((5 / 7 : ℝ) ^ m) ^ 2 := by
    rw [sq, ← mul_pow]
    apply pow_le_pow_left₀ (by norm_num) (by norm_num)
  have h1 : Real.sqrt (2 * A * (1 / 2 : ℝ) ^ m) ≤
      (3 / 2) * Real.sqrt A * (5 / 7 : ℝ) ^ m := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
    nlinarith [mul_nonneg hA.le (sq_nonneg ((5 / 7 : ℝ) ^ m)),
      mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 2 * A)]
  have h2 : Real.sqrt (q + Real.log (((4 : ℝ) ^ (m + 1) + 1) * (2 ^ (m + 1) + 1))) ≤
      Real.sqrt q * ((m : ℝ) + 5) / 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [div_pow, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ q)]
    have hl := log_grid_card_le m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hq0 : 0 ≤ q := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hq) (by positivity : 0 ≤ 3 * (m : ℝ) + 5),
      mul_nonneg hq0 (sq_nonneg ((m : ℝ) - 1))]
  calc
    _ ≤ 6 * ((3 / 2) * Real.sqrt A * (5 / 7 : ℝ) ^ m) *
        (Real.sqrt q * ((m : ℝ) + 5) / 2) := by gcongr
    _ = _ := by rw [Real.sqrt_mul hA.le]; ring

private theorem chaining_coeff_sum :
    HasSum (fun m : ℕ => (9 / 2 : ℝ) * (m + 5) * (5 / 7 : ℝ) ^ m) (945 / 8 : ℝ) := by
  have h1 := hasSum_coe_mul_geometric_of_norm_lt_one (r := (5 / 7 : ℝ)) (by norm_num)
  have h0 := hasSum_geometric_of_lt_one (r := (5 / 7 : ℝ)) (by norm_num) (by norm_num)
  have h := (h1.add (h0.mul_left 5)).mul_left (9 / 2)
  convert h using 1
  · funext m
    ring
  · norm_num

private theorem baseMaximum_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d)) :
    Measurable (baseMaximum t₀ x₀ X) := by
  apply Measurable.iSup
  intro i
  exact (hX.2.1 ⟨_, gridPoint_mem t₀ x₀ 0 i⟩).enorm

private theorem levelMaximum_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d)) (m : ℕ) :
    Measurable (levelMaximum t₀ x₀ X m) := by
  apply Measurable.iSup
  intro i
  exact ((hX.2.1 ⟨_, gridPoint_mem t₀ x₀ (m + 1) i⟩).sub
    (hX.2.1 ⟨_, gridPoint_mem t₀ x₀ m (gridParent m i)⟩)).enorm

private theorem chaining_sup_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d)) :
    Measurable (fun ω => ⨆ d ∈ parabolicGrid t₀ x₀, ‖X d ω‖ₑ) := by
  let : Countable (parabolicGrid t₀ x₀) := (parabolicGrid_countable t₀ x₀).to_subtype
  have heq : (fun ω => ⨆ d ∈ parabolicGrid t₀ x₀, ‖X d ω‖ₑ) =
      (fun ω => ⨆ d : parabolicGrid t₀ x₀, ‖X d ω‖ₑ) := by
    funext ω
    apply le_antisymm
    · exact iSup₂_le fun d hd => le_iSup (fun e : parabolicGrid t₀ x₀ => ‖X e ω‖ₑ) ⟨d, hd⟩
    · exact iSup_le fun d => le_iSup_of_le d.1 (le_iSup (fun _ => ‖X d ω‖ₑ) d.2)
  rw [heq]
  exact Measurable.iSup (fun d => (hX.2.1 d).enorm)

private theorem chaining_sup_moment {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t₀ x₀ A : ℝ) (hA : 0 < A) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d))
    (h0 : ∫ ω, ‖X (t₀, x₀) ω‖ ^ 2 ∂P ≤ A)
    (hinc : ∀ d ∈ parabolicGrid t₀ x₀, ∀ d' ∈ parabolicGrid t₀ x₀,
      ∫ ω, ‖X d ω - X d' ω‖ ^ 2 ∂P ≤
        A * (|d.1 - d'.1| ^ (1 / 2 : ℝ) + |d.2 - d'.2|)) (q : ℝ) (hq : 1 ≤ q) :
    (∫⁻ ω, (⨆ d ∈ parabolicGrid t₀ x₀, ‖X d ω‖ₑ) ^ q ∂P) ^ (1 / q) ≤
      ENNReal.ofReal (chainC0 * Real.sqrt (A * q)) := by
  have hbase := (baseMaximum_moment P t₀ x₀ A hA X hX h0 hinc q hq).trans
    (ENNReal.ofReal_le_ofReal (chaining_base_scalar A q hA hq))
  have hlevel (m : ℕ) := (levelMaximum_moment P t₀ x₀ A hA X hX hinc m q hq).trans
    (ENNReal.ofReal_le_ofReal (chaining_level_scalar A q m hA hq))
  have hsum : (∫⁻ ω, (∑' m, levelMaximum t₀ x₀ X m ω) ^ q ∂P) ^ (1 / q) ≤
      ENNReal.ofReal ((945 / 8 : ℝ) * Real.sqrt (A * q)) := by
    calc
      _ ≤ ∑' m, (∫⁻ ω, levelMaximum t₀ x₀ X m ω ^ q ∂P) ^ (1 / q) :=
        lintegral_tsum_rpow_le P q hq _
          (fun m => (levelMaximum_measurable t₀ x₀ X hX m).aemeasurable)
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((9 / 2 : ℝ) * (m + 5) * (5 / 7 : ℝ) ^ m *
          Real.sqrt (A * q)) := tsum_le_tsum hlevel
      _ = _ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (chaining_coeff_sum.mul_right (Real.sqrt (A * q))).summable,
          (chaining_coeff_sum.mul_right (Real.sqrt (A * q))).tsum_eq]
  calc
    _ ≤ (∫⁻ ω, (baseMaximum t₀ x₀ X ω + ∑' m, levelMaximum t₀ x₀ X m ω) ^ q ∂P) ^
        (1 / q) := by
      apply ENNReal.rpow_le_rpow _ (by positivity)
      exact lintegral_mono (fun ω => ENNReal.rpow_le_rpow (sup_enorm_le_chain t₀ x₀ X ω)
        (by linarith))
    _ ≤ (∫⁻ ω, baseMaximum t₀ x₀ X ω ^ q ∂P) ^ (1 / q) +
        (∫⁻ ω, (∑' m, levelMaximum t₀ x₀ X m ω) ^ q ∂P) ^ (1 / q) :=
      ENNReal.lintegral_Lp_add_le (baseMaximum_measurable t₀ x₀ X hX).aemeasurable
        (Measurable.tsum (fun m => levelMaximum_measurable t₀ x₀ X hX m)).aemeasurable hq
    _ ≤ ENNReal.ofReal (30 * Real.sqrt (A * q)) +
        ENNReal.ofReal ((945 / 8 : ℝ) * Real.sqrt (A * q)) := add_le_add hbase hsum
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      dsimp [chainC0]
      nlinarith [Real.sqrt_nonneg (A * q)]

private theorem chaining_tail_of_moment {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (S : Ω → ℝ≥0∞) (hS : Measurable S) (B lam : ℝ)
    (hB : 0 < B) (hlam : 0 < lam)
    (hmoment : (∫⁻ ω, S ω ^ lam ∂P) ^ (1 / lam) ≤ ENNReal.ofReal B) :
    P {ω | ENNReal.ofReal (Real.exp 1 * B) ≤ S ω} ≤ ENNReal.ofReal (Real.exp (-lam)) := by
  have hm : (∫⁻ ω, S ω ^ lam ∂P) ≤ ENNReal.ofReal B ^ lam := by
    exact (ENNReal.rpow_inv_le_iff hlam).1 (by simpa only [one_div] using hmoment)
  have hE : 0 < Real.exp 1 * B := mul_pos (Real.exp_pos _) hB
  have hp0 : ENNReal.ofReal (Real.exp 1 * B) ^ lam ≠ 0 := by positivity
  have hpt : ENNReal.ofReal (Real.exp 1 * B) ^ lam ≠ ⊤ := by finiteness
  calc
    _ ≤ P {ω | ENNReal.ofReal (Real.exp 1 * B) ^ lam ≤ S ω ^ lam} := by
      apply measure_mono
      intro ω hω
      exact ENNReal.rpow_le_rpow hω hlam.le
    _ ≤ (∫⁻ ω, S ω ^ lam ∂P) / ENNReal.ofReal (Real.exp 1 * B) ^ lam :=
      meas_ge_le_lintegral_div (hS.pow_const lam).aemeasurable hp0 hpt
    _ ≤ ENNReal.ofReal B ^ lam / ENNReal.ofReal (Real.exp 1 * B) ^ lam :=
      ENNReal.div_le_div_right hm _
    _ = ENNReal.ofReal (Real.exp (-lam)) := by
      rw [← ENNReal.div_rpow_of_nonneg _ _ hlam.le,
        ← ENNReal.ofReal_div_of_pos hE,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hlam.le]
      congr 1
      have hratio : B / (Real.exp 1 * B) = Real.exp (-1) := by
        rw [Real.exp_neg]
        field_simp
      rw [hratio, ← Real.exp_mul]
      congr 1
      ring

private def parabolicBox (t₀ x₀ : ℝ) : Set (ℝ × ℝ) :=
  Icc t₀ (t₀ + 1) ×ˢ Icc x₀ (x₀ + 1)

private theorem grid_subset_box (t₀ x₀ : ℝ) : parabolicGrid t₀ x₀ ⊆ parabolicBox t₀ x₀ := by
  intro d hd
  obtain ⟨m, i, rfl⟩ := grid_covers t₀ x₀ d hd
  have hi : (i.1.val : ℝ) ≤ (4 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt_succ i.1.isLt
  have hj : (i.2.val : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.le_of_lt_succ i.2.isLt
  have hi0 : 0 ≤ (i.1.val : ℝ) / (4 : ℝ) ^ m := by positivity
  have hj0 : 0 ≤ (i.2.val : ℝ) / (2 : ℝ) ^ m := by positivity
  have hi1 : (i.1.val : ℝ) / (4 : ℝ) ^ m ≤ 1 :=
    (div_le_one (by positivity)).mpr hi
  have hj1 : (i.2.val : ℝ) / (2 : ℝ) ^ m ≤ 1 :=
    (div_le_one (by positivity)).mpr hj
  exact ⟨⟨by dsimp [gridPoint]; linarith, by dsimp [gridPoint]; linarith⟩,
    ⟨by dsimp [gridPoint]; linarith, by dsimp [gridPoint]; linarith⟩⟩

private def roundIndex (t₀ x₀ : ℝ) (m : ℕ) (d : parabolicBox t₀ x₀) : GridIndex m :=
  (⟨Nat.floor ((d.1.1 - t₀) * (4 : ℝ) ^ m), by
    apply Nat.lt_succ_iff.mpr
    apply Nat.floor_le_of_le
    have hd := d.2.1.2
    have hm : 0 ≤ (4 : ℝ) ^ m := by positivity
    norm_cast
    nlinarith⟩,
   ⟨Nat.floor ((d.1.2 - x₀) * (2 : ℝ) ^ m), by
    apply Nat.lt_succ_iff.mpr
    apply Nat.floor_le_of_le
    have hd := d.2.2.2
    have hm : 0 ≤ (2 : ℝ) ^ m := by positivity
    norm_cast
    nlinarith⟩)

private def roundPoint (t₀ x₀ : ℝ) (m : ℕ) (d : parabolicBox t₀ x₀) : ℝ × ℝ :=
  gridPoint t₀ x₀ m (roundIndex t₀ x₀ m d)

private theorem floor_scale_parent (b m : ℕ) (v : ℝ) (hb : 0 < b) :
    Nat.floor (v * (b : ℝ) ^ (m + 1)) / b = Nat.floor (v * (b : ℝ) ^ m) := by
  rw [← Nat.floor_div_natCast]
  congr 1
  rw [pow_succ]
  field_simp

private theorem roundIndex_parent (t₀ x₀ : ℝ) (m : ℕ) (d : parabolicBox t₀ x₀) :
    gridParent m (roundIndex t₀ x₀ (m + 1) d) = roundIndex t₀ x₀ m d := by
  apply Prod.ext <;> apply Fin.ext
  · exact floor_scale_parent 4 m (d.1.1 - t₀) (by norm_num)
  · exact floor_scale_parent 2 m (d.1.2 - x₀) (by norm_num)

private theorem floor_scale_grid (b k m i : ℕ) (hb : 0 < b) (hkm : k ≤ m) :
    Nat.floor (((i : ℝ) / (b : ℝ) ^ k) * (b : ℝ) ^ m) = i * b ^ (m - k) := by
  have hp : (b : ℝ) ^ m = (b : ℝ) ^ k * (b : ℝ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [hp]
  have heq : (i : ℝ) / (b : ℝ) ^ k * ((b : ℝ) ^ k * (b : ℝ) ^ (m - k)) =
      ((i * b ^ (m - k) : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [heq, Nat.floor_natCast]

private theorem roundPoint_fixed (t₀ x₀ : ℝ) (m k : ℕ) (i : GridIndex k)
    (hkm : k ≤ m) (hd : gridPoint t₀ x₀ k i ∈ parabolicBox t₀ x₀) :
    roundPoint t₀ x₀ m ⟨gridPoint t₀ x₀ k i, hd⟩ = gridPoint t₀ x₀ k i := by
  have hcoord (b j : ℕ) (hb : 0 < b) :
      (Nat.floor (((j : ℝ) / (b : ℝ) ^ k) * (b : ℝ) ^ m) : ℝ) / (b : ℝ) ^ m =
        (j : ℝ) / (b : ℝ) ^ k := by
    rw [floor_scale_grid b k m j hb hkm]
    push_cast
    rw [show (b : ℝ) ^ m = (b : ℝ) ^ k * (b : ℝ) ^ (m - k) by
      rw [← pow_add, Nat.add_sub_of_le hkm]]
    field_simp
  apply Prod.ext
  · dsimp [roundPoint, gridPoint, roundIndex]
    simp only [add_sub_cancel_left]
    congr 1
    simpa only [Nat.cast_ofNat] using hcoord 4 i.1 (by norm_num)
  · dsimp [roundPoint, gridPoint, roundIndex]
    simp only [add_sub_cancel_left]
    congr 1
    simpa only [Nat.cast_ofNat] using hcoord 2 i.2 (by norm_num)

private theorem roundPoint_error (t₀ x₀ : ℝ) (m : ℕ) (d : parabolicBox t₀ x₀) :
    |d.1.1 - (roundPoint t₀ x₀ m d).1| ≤ 1 / (4 : ℝ) ^ m ∧
      |d.1.2 - (roundPoint t₀ x₀ m d).2| ≤ 1 / (2 : ℝ) ^ m := by
  have hcoord (a u : ℝ) (b : ℕ) (hb : 0 < b) (hau : a ≤ u) :
      |u - (a + (Nat.floor ((u - a) * (b : ℝ) ^ m) : ℝ) / (b : ℝ) ^ m)| ≤
        1 / (b : ℝ) ^ m := by
    have hnon : 0 ≤ (u - a) * (b : ℝ) ^ m := by positivity
    have hlo := Nat.floor_le hnon
    have hhi := Nat.lt_floor_add_one ((u - a) * (b : ℝ) ^ m)
    have hp : 0 < (b : ℝ) ^ m := by positivity
    have hFlo : (Nat.floor ((u - a) * (b : ℝ) ^ m) : ℝ) / (b : ℝ) ^ m ≤ u - a :=
      (div_le_iff₀ hp).mpr hlo
    have hFhi : u - a < ((Nat.floor ((u - a) * (b : ℝ) ^ m) : ℝ) + 1) / (b : ℝ) ^ m :=
      (lt_div_iff₀ hp).mpr hhi
    rw [add_div] at hFhi
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact ⟨hcoord t₀ d.1.1 4 (by norm_num) d.2.1.1,
    hcoord x₀ d.1.2 2 (by norm_num) d.2.2.1⟩

private theorem round_step_bound {Ω : Type*} (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (d : parabolicBox t₀ x₀) (m : ℕ) (ω : Ω) :
    ‖X (roundPoint t₀ x₀ (m + 1) d) ω - X (roundPoint t₀ x₀ m d) ω‖ₑ ≤
      levelMaximum t₀ x₀ X m ω := by
  have h := le_iSup (fun i : GridIndex (m + 1) =>
    ‖X (gridPoint t₀ x₀ (m + 1) i) ω - X (gridPoint t₀ x₀ m (gridParent m i)) ω‖ₑ)
      (roundIndex t₀ x₀ (m + 1) d)
  simpa only [roundIndex_parent, roundPoint, levelMaximum] using h

private theorem round_chain_bound {Ω : Type*} (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (d : parabolicBox t₀ x₀) (m k : ℕ) (ω : Ω) :
    ‖X (roundPoint t₀ x₀ (m + k) d) ω - X (roundPoint t₀ x₀ m d) ω‖ₑ ≤
      ∑ n ∈ Finset.range k, levelMaximum t₀ x₀ X (m + n) ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ ‖X (roundPoint t₀ x₀ (m + k + 1) d) ω - X (roundPoint t₀ x₀ (m + k) d) ω‖ₑ +
          ‖X (roundPoint t₀ x₀ (m + k) d) ω - X (roundPoint t₀ x₀ m d) ω‖ₑ := by
        have h := enorm_add_le
          (X (roundPoint t₀ x₀ (m + k + 1) d) ω - X (roundPoint t₀ x₀ (m + k) d) ω)
          (X (roundPoint t₀ x₀ (m + k) d) ω - X (roundPoint t₀ x₀ m d) ω)
        simpa only [sub_add_sub_cancel, Nat.add_assoc] using h
      _ ≤ levelMaximum t₀ x₀ X (m + k) ω +
          ∑ n ∈ Finset.range k, levelMaximum t₀ x₀ X (m + n) ω :=
        add_le_add (round_step_bound t₀ x₀ X d (m + k) ω) ih
      _ = _ := by rw [Finset.sum_range_succ, add_comm]

private theorem point_round_bound {Ω : Type*} (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (d : parabolicGrid t₀ x₀) (m : ℕ) (ω : Ω) :
    ‖X d ω - X (roundPoint t₀ x₀ m ⟨d, grid_subset_box t₀ x₀ d.2⟩) ω‖ₑ ≤
      ∑' n, levelMaximum t₀ x₀ X (m + n) ω := by
  obtain ⟨k, i, hi⟩ := grid_covers t₀ x₀ d d.2
  let db : parabolicBox t₀ x₀ := ⟨d, grid_subset_box t₀ x₀ d.2⟩
  have hfixed : roundPoint t₀ x₀ (m + k) db = d := by
    have h := roundPoint_fixed t₀ x₀ (m + k) k i (by omega)
      (grid_subset_box t₀ x₀ (gridPoint_mem t₀ x₀ k i))
    simpa only [← hi] using h
  have h := round_chain_bound t₀ x₀ X db m k ω
  rw [hfixed] at h
  exact h.trans (sum_le_tsum (Finset.range k))

private theorem square_mesh (m : ℕ) : ((1 / 2 : ℝ) ^ m) ^ 2 = 1 / (4 : ℝ) ^ m := by
  simp only [one_div, inv_pow, inv_inj]
  rw [← pow_mul, mul_comm m 2, pow_mul]
  norm_num

private def gridNeighbours (t₀ x₀ : ℝ) (m : ℕ) (i j : GridIndex m) : Prop :=
  |(gridPoint t₀ x₀ m i).1 - (gridPoint t₀ x₀ m j).1| ≤ 3 / (4 : ℝ) ^ m ∧
    |(gridPoint t₀ x₀ m i).2 - (gridPoint t₀ x₀ m j).2| ≤ 3 / (2 : ℝ) ^ m

private def neighbourTarget (t₀ x₀ : ℝ) (m : ℕ) (i j : GridIndex m) : GridIndex m := by
  classical
  exact if gridNeighbours t₀ x₀ m i j then j else i

private def neighbourMaximum {Ω : Type*} (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (m : ℕ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ ij : GridIndex m × GridIndex m, ‖X (gridPoint t₀ x₀ m ij.1) ω -
    X (gridPoint t₀ x₀ m (neighbourTarget t₀ x₀ m ij.1 ij.2)) ω‖ₑ

private theorem neighbourMaximum_measurable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d)) (m : ℕ) :
    Measurable (neighbourMaximum t₀ x₀ X m) := by
  apply Measurable.iSup
  intro ij
  exact ((hX.2.1 ⟨_, gridPoint_mem t₀ x₀ m ij.1⟩).sub
    (hX.2.1 ⟨_, gridPoint_mem t₀ x₀ m (neighbourTarget t₀ x₀ m ij.1 ij.2)⟩)).enorm

private theorem neighbours_distance (t₀ x₀ : ℝ) (m : ℕ) (i j : GridIndex m)
    (hij : gridNeighbours t₀ x₀ m i j) :
    |(gridPoint t₀ x₀ m i).1 - (gridPoint t₀ x₀ m j).1| ^ (1 / 2 : ℝ) +
      |(gridPoint t₀ x₀ m i).2 - (gridPoint t₀ x₀ m j).2| ≤ 5 * (1 / 2 : ℝ) ^ m := by
  have ht : |(gridPoint t₀ x₀ m i).1 - (gridPoint t₀ x₀ m j).1| ^ (1 / 2 : ℝ) ≤
      2 * (1 / 2 : ℝ) ^ m := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, square_mesh]
    have hnon : 0 ≤ 1 / (4 : ℝ) ^ m := by positivity
    have h := hij.1
    simp only [div_eq_mul_inv] at h hnon ⊢
    norm_num only [show (2 : ℝ) ^ 2 = 4 by norm_num]
    nlinarith
  have hx : |(gridPoint t₀ x₀ m i).2 - (gridPoint t₀ x₀ m j).2| ≤
      3 * (1 / 2 : ℝ) ^ m := by simpa [div_pow, div_eq_mul_inv] using hij.2
  linarith

private theorem neighbour_card_log_le (m : ℕ) :
    Real.log (Fintype.card (GridIndex m × GridIndex m)) ≤ 6 * m + 10 := by
  have h4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_succ m)
  have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_succ m)
  have hcard : ((4 : ℝ) ^ m + 1) * (2 ^ m + 1) ≤
      (4 ^ (m + 1) + 1) * (2 ^ (m + 1) + 1) := by gcongr
  have hlog := (Real.log_le_log (by positivity) hcard).trans (log_grid_card_le m)
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add,
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [Real.log_mul (by positivity) (by positivity)]
  linarith

private theorem neighbour_scalar (A : ℝ) (m : ℕ) (hA : 0 < A) :
    6 * Real.sqrt (5 * A * (1 / 2 : ℝ) ^ m) *
      Real.sqrt (1 + Real.log (Fintype.card (GridIndex m × GridIndex m))) ≤
        18 * (m + 5) * (5 / 7 : ℝ) ^ m * Real.sqrt A := by
  have hp : (1 / 2 : ℝ) ^ m ≤ ((5 / 7 : ℝ) ^ m) ^ 2 := by
    rw [sq, ← mul_pow]
    exact pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ (5 / 7) * (5 / 7)) m
  have h1 : Real.sqrt (5 * A * (1 / 2 : ℝ) ^ m) ≤
      3 * Real.sqrt A * (5 / 7 : ℝ) ^ m := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
    nlinarith [mul_nonneg hA.le (sq_nonneg ((5 / 7 : ℝ) ^ m)),
      mul_le_mul_of_nonneg_left hp (by linarith : 0 ≤ 5 * A)]
  have h2 : Real.sqrt (1 + Real.log (Fintype.card (GridIndex m × GridIndex m))) ≤
      (m : ℝ) + 5 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    nlinarith [neighbour_card_log_le m, sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
  calc
    _ ≤ 6 * (3 * Real.sqrt A * (5 / 7 : ℝ) ^ m) * ((m : ℝ) + 5) := by gcongr
    _ = _ := by ring

private theorem neighbourMaximum_mean {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t₀ x₀ A : ℝ) (hA : 0 < A) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d))
    (hinc : ∀ d ∈ parabolicGrid t₀ x₀, ∀ d' ∈ parabolicGrid t₀ x₀,
      ∫ ω, ‖X d ω - X d' ω‖ ^ 2 ∂P ≤
        A * (|d.1 - d'.1| ^ (1 / 2 : ℝ) + |d.2 - d'.2|)) (m : ℕ) :
    ∫⁻ ω, neighbourMaximum t₀ x₀ X m ω ∂P ≤
      ENNReal.ofReal (18 * (m + 5) * (5 / 7 : ℝ) ^ m * Real.sqrt A) := by
  classical
  let g (i : GridIndex m) : parabolicGrid t₀ x₀ := ⟨_, gridPoint_mem t₀ x₀ m i⟩
  have hvar (ij : GridIndex m × GridIndex m) :
      ∫ ω, ‖X (g ij.1) ω - X (g (neighbourTarget t₀ x₀ m ij.1 ij.2)) ω‖ ^ 2 ∂P ≤
        Real.sqrt (5 * A * (1 / 2 : ℝ) ^ m) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    by_cases hij : gridNeighbours t₀ x₀ m ij.1 ij.2
    · have heq : neighbourTarget t₀ x₀ m ij.1 ij.2 = ij.2 := by
        simp [neighbourTarget, hij]
      rw [heq]
      apply (hinc (g ij.1) (g ij.1).2 (g ij.2) (g ij.2).2).trans
      have h := neighbours_distance t₀ x₀ m ij.1 ij.2 hij
      dsimp [g] at *
      nlinarith
    · have heq : neighbourTarget t₀ x₀ m ij.1 ij.2 = ij.1 := by
        simp [neighbourTarget, hij]
      rw [heq]
      simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), integral_zero]
      positivity
  have h := lintegral_iSup_norm_rpow_le P
    (fun ij : GridIndex m × GridIndex m => fun ω =>
      X (g ij.1) ω - X (g (neighbourTarget t₀ x₀ m ij.1 ij.2)) ω)
    (fun ij => (hX.2.1 (g ij.1)).sub (hX.2.1 (g (neighbourTarget t₀ x₀ m ij.1 ij.2))))
    (fun ij => gaussian_sub_re hX _ _) (fun ij => gaussian_sub_im hX _ _)
    _ (Real.sqrt_nonneg _) hvar 1 le_rfl
  simp only [one_div_one, ENNReal.rpow_one] at h
  exact h.trans (ENNReal.ofReal_le_ofReal (neighbour_scalar A m hA))

private theorem round_neighbours (t₀ x₀ : ℝ) (m : ℕ) (d e : parabolicBox t₀ x₀)
    (ht : |d.1.1 - e.1.1| ≤ 1 / (4 : ℝ) ^ m)
    (hx : |d.1.2 - e.1.2| ≤ 1 / (2 : ℝ) ^ m) :
    gridNeighbours t₀ x₀ m (roundIndex t₀ x₀ m d) (roundIndex t₀ x₀ m e) := by
  have hd := roundPoint_error t₀ x₀ m d
  have he := roundPoint_error t₀ x₀ m e
  have hdt := abs_le.mp hd.1
  have hdx := abs_le.mp hd.2
  have het := abs_le.mp he.1
  have hex := abs_le.mp he.2
  have htt := abs_le.mp ht
  have hxx := abs_le.mp hx
  simp only [div_eq_mul_inv] at hdt hdx het hex htt hxx ⊢
  constructor
  · change |(roundPoint t₀ x₀ m d).1 - (roundPoint t₀ x₀ m e).1| ≤ _
    simp only [div_eq_mul_inv]
    rw [abs_le]
    constructor <;> linarith
  · change |(roundPoint t₀ x₀ m d).2 - (roundPoint t₀ x₀ m e).2| ≤ _
    simp only [div_eq_mul_inv]
    rw [abs_le]
    constructor <;> linarith

private theorem chaining_modulus {Ω : Type*} (t₀ x₀ : ℝ) (X : ℝ × ℝ → Ω → ℂ)
    (d e : parabolicGrid t₀ x₀) (m : ℕ) (ω : Ω)
    (ht : |d.1.1 - e.1.1| ≤ 1 / (4 : ℝ) ^ m)
    (hx : |d.1.2 - e.1.2| ≤ 1 / (2 : ℝ) ^ m) :
    ‖X d ω - X e ω‖ₑ ≤ (∑' n, levelMaximum t₀ x₀ X (m + n) ω) +
      neighbourMaximum t₀ x₀ X m ω + ∑' n, levelMaximum t₀ x₀ X (m + n) ω := by
  classical
  let db : parabolicBox t₀ x₀ := ⟨d, grid_subset_box t₀ x₀ d.2⟩
  let eb : parabolicBox t₀ x₀ := ⟨e, grid_subset_box t₀ x₀ e.2⟩
  have hn := round_neighbours t₀ x₀ m db eb ht hx
  have htarget : neighbourTarget t₀ x₀ m (roundIndex t₀ x₀ m db)
      (roundIndex t₀ x₀ m eb) = roundIndex t₀ x₀ m eb := by
    simp [neighbourTarget, hn]
  have hneigh : ‖X (roundPoint t₀ x₀ m db) ω - X (roundPoint t₀ x₀ m eb) ω‖ₑ ≤
      neighbourMaximum t₀ x₀ X m ω := by
    have h := le_iSup (fun ij : GridIndex m × GridIndex m =>
      ‖X (gridPoint t₀ x₀ m ij.1) ω -
        X (gridPoint t₀ x₀ m (neighbourTarget t₀ x₀ m ij.1 ij.2)) ω‖ₑ)
      (roundIndex t₀ x₀ m db, roundIndex t₀ x₀ m eb)
    simpa only [htarget, roundPoint, neighbourMaximum] using h
  have hd := point_round_bound t₀ x₀ X d m ω
  have he := point_round_bound t₀ x₀ X e m ω
  calc
    _ = ‖((X d ω - X (roundPoint t₀ x₀ m db) ω) +
        (X (roundPoint t₀ x₀ m db) ω - X (roundPoint t₀ x₀ m eb) ω)) +
        (X (roundPoint t₀ x₀ m eb) ω - X e ω)‖ₑ := by congr 1; abel
    _ ≤ (‖X d ω - X (roundPoint t₀ x₀ m db) ω‖ₑ +
        ‖X (roundPoint t₀ x₀ m db) ω - X (roundPoint t₀ x₀ m eb) ω‖ₑ) +
        ‖X (roundPoint t₀ x₀ m eb) ω - X e ω‖ₑ :=
      (enorm_add_le _ _).trans (add_le_add (enorm_add_le _ _) le_rfl)
    _ ≤ _ := by
      rw [enorm_sub_rev (X (roundPoint t₀ x₀ m eb) ω) (X e ω)]
      exact add_le_add (add_le_add hd hneigh) he

private theorem chaining_uniformContinuous_of_summable {Ω : Type*} (t₀ x₀ : ℝ)
    (X : ℝ × ℝ → Ω → ℂ) (ω : Ω)
    (hL : ∑' m, levelMaximum t₀ x₀ X m ω ≠ ⊤)
    (hN : ∑' m, neighbourMaximum t₀ x₀ X m ω ≠ ⊤) :
    UniformContinuousOn (fun d => X d ω) (parabolicGrid t₀ x₀) := by
  let T (m : ℕ) := ∑' n, levelMaximum t₀ x₀ X (m + n) ω
  have hT : Tendsto T atTop (𝓝 0) := by
    simpa only [T, Nat.add_comm] using ENNReal.tendsto_sum_nat_add
      (fun m => levelMaximum t₀ x₀ X m ω) hL
  have hNm := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hN
  have hmod : Tendsto (fun m => T m + neighbourMaximum t₀ x₀ X m ω + T m) atTop (𝓝 0) := by
    simpa only [add_zero, zero_add] using (hT.add hNm).add hT
  apply Metric.uniformContinuousOn_iff.mpr
  intro ε hε
  have hεE : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨m, hm⟩ := (hmod.eventually (Iio_mem_nhds hεE)).exists
  refine ⟨min (1 / (4 : ℝ) ^ m) (1 / (2 : ℝ) ^ m), by positivity, ?_⟩
  intro d hd e he hde
  have ht : |d.1 - e.1| ≤ 1 / (4 : ℝ) ^ m := by
    have hfst : |d.1 - e.1| ≤ dist d e := by
      simpa only [Prod.dist_eq, Real.dist_eq] using
        (le_max_left (dist d.1 e.1) (dist d.2 e.2))
    exact hfst.trans (hde.le.trans (min_le_left _ _))
  have hx : |d.2 - e.2| ≤ 1 / (2 : ℝ) ^ m := by
    have hsnd : |d.2 - e.2| ≤ dist d e := by
      simpa only [Prod.dist_eq, Real.dist_eq] using
        (le_max_right (dist d.1 e.1) (dist d.2 e.2))
    exact hsnd.trans (hde.le.trans (min_le_right _ _))
  have hbound := (chaining_modulus t₀ x₀ X ⟨d, hd⟩ ⟨e, he⟩ m ω ht hx).trans_lt hm
  have hnorm : ‖X d ω - X e ω‖ < ε := by
    exact ENNReal.ofReal_lt_ofReal_iff hε |>.mp (by simpa only [ofReal_norm] using hbound)
  simpa only [dist_eq_norm] using hnorm

private theorem chaining_ae_uniformContinuous {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (t₀ x₀ A : ℝ) (hA : 0 < A) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ => X d))
    (hinc : ∀ d ∈ parabolicGrid t₀ x₀, ∀ d' ∈ parabolicGrid t₀ x₀,
      ∫ ω, ‖X d ω - X d' ω‖ ^ 2 ∂P ≤
        A * (|d.1 - d'.1| ^ (1 / 2 : ℝ) + |d.2 - d'.2|)) :
    ∀ᵐ ω ∂P, UniformContinuousOn (fun d => X d ω) (parabolicGrid t₀ x₀) := by
  have hlevel (m : ℕ) : ∫⁻ ω, levelMaximum t₀ x₀ X m ω ∂P ≤
      ENNReal.ofReal ((9 / 2 : ℝ) * (m + 5) * (5 / 7 : ℝ) ^ m * Real.sqrt A) := by
    have h := (levelMaximum_moment P t₀ x₀ A hA X hX hinc m 1 le_rfl).trans
      (ENNReal.ofReal_le_ofReal (chaining_level_scalar A 1 m hA le_rfl))
    simpa only [one_div_one, ENNReal.rpow_one, mul_one] using h
  have hLs : (∫⁻ ω, ∑' m, levelMaximum t₀ x₀ X m ω ∂P) < ⊤ := by
    rw [lintegral_tsum (fun m => (levelMaximum_measurable t₀ x₀ X hX m).aemeasurable)]
    calc
      _ ≤ ∑' m : ℕ, ENNReal.ofReal ((9 / 2 : ℝ) * (m + 5) * (5 / 7 : ℝ) ^ m *
          Real.sqrt A) := tsum_le_tsum hlevel
      _ = ENNReal.ofReal ((945 / 8 : ℝ) * Real.sqrt A) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
          (chaining_coeff_sum.mul_right (Real.sqrt A)).summable,
          (chaining_coeff_sum.mul_right (Real.sqrt A)).tsum_eq]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hcoef : HasSum (fun m : ℕ => 18 * (m + 5) * (5 / 7 : ℝ) ^ m * Real.sqrt A)
      ((945 / 2 : ℝ) * Real.sqrt A) := by
    convert (chaining_coeff_sum.mul_left 4).mul_right (Real.sqrt A) using 1
    · funext m
      ring
    · ring
  have hNs : (∫⁻ ω, ∑' m, neighbourMaximum t₀ x₀ X m ω ∂P) < ⊤ := by
    rw [lintegral_tsum (fun m => (neighbourMaximum_measurable t₀ x₀ X hX m).aemeasurable)]
    calc
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (18 * (m + 5) * (5 / 7 : ℝ) ^ m * Real.sqrt A) :=
        tsum_le_tsum (fun m => neighbourMaximum_mean P t₀ x₀ A hA X hX hinc m)
      _ = ENNReal.ofReal ((945 / 2 : ℝ) * Real.sqrt A) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hcoef.summable,
          hcoef.tsum_eq]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hL := ae_lt_top (Measurable.tsum (fun m => levelMaximum_measurable t₀ x₀ X hX m)) hLs.ne
  have hN := ae_lt_top (Measurable.tsum (fun m => neighbourMaximum_measurable t₀ x₀ X hX m)) hNs.ne
  filter_upwards [hL, hN] with ω hωL hωN
  exact chaining_uniformContinuous_of_summable t₀ x₀ X ω hωL.ne hωN.ne

/-- Lemma S3.4 (Gaussian chaining on a parabolic box): sup moments `C₀√(Aq)`, the tail
`e^{-λ}` at level `eC₀√(Aλ)`, and almost-sure uniform continuity on `D_Q`. -/
theorem gaussian_chaining {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (t₀ x₀ A : ℝ) (ht₀ : 0 ≤ t₀) (hA : 0 < A) (X : ℝ × ℝ → Ω → ℂ)
    (hX : IsComplexGaussianFamily P (fun d : parabolicGrid t₀ x₀ ↦ X d))
    (h0 : ∫ ω, ‖X (t₀, x₀) ω‖ ^ 2 ∂P ≤ A)
    (hinc : ∀ d ∈ parabolicGrid t₀ x₀, ∀ d' ∈ parabolicGrid t₀ x₀,
      ∫ ω, ‖X d ω - X d' ω‖ ^ 2 ∂P ≤ A * (|d.1 - d'.1| ^ (1 / 2 : ℝ) + |d.2 - d'.2|)) :
    (∀ q : ℝ, 1 ≤ q → (∫⁻ ω, (⨆ d ∈ parabolicGrid t₀ x₀, ‖X d ω‖ₑ) ^ q ∂P) ^ (1 / q) ≤
        ENNReal.ofReal (chainC0 * Real.sqrt (A * q))) ∧
      (∀ lam : ℝ, 1 ≤ lam → P {ω | ENNReal.ofReal (Real.exp 1 * chainC0 * Real.sqrt (A * lam)) ≤
        ⨆ d ∈ parabolicGrid t₀ x₀, ‖X d ω‖ₑ} ≤ ENNReal.ofReal (Real.exp (-lam))) ∧
      ∀ᵐ ω ∂P, UniformContinuousOn (fun d ↦ X d ω) (parabolicGrid t₀ x₀) := by
  have _ := ht₀
  refine ⟨fun q hq => chaining_sup_moment P t₀ x₀ A hA X hX h0 hinc q hq, ?_,
    chaining_ae_uniformContinuous P t₀ x₀ A hA X hX hinc⟩
  intro lam hlam
  have hB : 0 < chainC0 * Real.sqrt (A * lam) := by
    dsimp [chainC0]
    positivity
  simpa only [mul_assoc] using chaining_tail_of_moment P _
    (chaining_sup_measurable t₀ x₀ X hX) _ lam hB (by linarith)
      (chaining_sup_moment P t₀ x₀ A hA X hX h0 hinc lam hlam)

end InfiniteVolume.Stochastic
