module

public import Mathlib.MeasureTheory.Measure.Continuity
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Reverse Fatou and random block series

Probability lemmas for tail events and summability of random blocks with fixed-point tails.
-/

public section

open MeasureTheory Set Filter
open scoped ENNReal
open scoped Topology

namespace InfiniteVolume

private lemma exists_unit_grid_index (z : ℝ) (N : ℕ) (hN : 0 < N)
    (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∃ i ∈ Finset.range (N + 1), |z - (i : ℝ) / N| ≤ 1 / N := by
  let i := Nat.floor (z * (N : ℝ))
  have hfloor_le : (i : ℝ) ≤ z * (N : ℝ) := Nat.floor_le (mul_nonneg hz0 (Nat.cast_nonneg N))
  have hfloor_lt : z * (N : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hileR : (i : ℝ) ≤ (N : ℝ) := by
    calc
      (i : ℝ) ≤ z * (N : ℝ) := hfloor_le
      _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hz1 (Nat.cast_nonneg N)
      _ = (N : ℝ) := by ring_nf
  have hi_le : i ≤ N := by exact_mod_cast hileR
  have hlow : 0 ≤ z - (i : ℝ) / N := by
    rw [sub_nonneg, div_le_iff₀ hNreal]
    simpa [mul_comm] using hfloor_le
  have hup : z - (i : ℝ) / N ≤ 1 / N := by
    rw [sub_le_iff_le_add]
    rw [← add_div]
    have hz_eq : z = (z * (N : ℝ)) / N := by field_simp
    rw [hz_eq]
    apply (div_le_div_iff₀ hNreal hNreal).2
    nlinarith [hfloor_lt]
  refine ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi_le), ?_⟩
  rw [abs_of_nonneg hlow]
  exact hup

private lemma exists_interval_grid_point (a b z : ℝ) (N : ℕ) (hN : 0 < N)
    (hab : a ≤ b) (hz : z ∈ Icc a b) :
    ∃ i ∈ Finset.range (N + 1),
      a + (b - a) * ((i : ℝ) / N) ∈ Icc a b ∧
        |z - (a + (b - a) * ((i : ℝ) / N))| ≤ (b - a) / N := by
  by_cases hlen : a = b
  · subst b
    have hz' : z = a := by rcases hz with ⟨hle, hge⟩; linarith
    subst z
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_, ?_⟩ <;> simp
  · have hlenpos : 0 < b - a := by
      have hab' : a < b := lt_of_le_of_ne hab hlen
      linarith
    have hz0 : 0 ≤ (z - a) / (b - a) := by
      apply div_nonneg
      · rcases hz with ⟨hle, hge⟩
        linarith
      · exact le_of_lt hlenpos
    have hz1 : (z - a) / (b - a) ≤ 1 := by
      apply (div_le_iff₀ hlenpos).2
      rcases hz with ⟨hle, hge⟩
      linarith
    obtain ⟨i, hi, hdist⟩ := exists_unit_grid_index ((z - a) / (b - a)) N hN hz0 hz1
    have hi_le : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hfrac0 : 0 ≤ (i : ℝ) / N := by positivity
    have hfrac1 : (i : ℝ) / N ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast hi_le
    have hprod0 : 0 ≤ (b - a) * ((i : ℝ) / N) :=
      mul_nonneg (sub_nonneg.mpr hab) hfrac0
    have hprod1 : (b - a) * ((i : ℝ) / N) ≤ b - a := by
      simpa using mul_le_mul_of_nonneg_left hfrac1 (sub_nonneg.mpr hab)
    have hgrid : a ≤ a + (b - a) * ((i : ℝ) / N) ∧
        a + (b - a) * ((i : ℝ) / N) ≤ b := by
      constructor <;> nlinarith [hprod0, hprod1]
    have hrepr : z = a + (b - a) * ((z - a) / (b - a)) := by
      field_simp
      ring_nf
    refine ⟨i, hi, hgrid, ?_⟩
    have hscale : |(b - a) * ((z - a) / (b - a) - (i : ℝ) / N)| =
        (b - a) * |((z - a) / (b - a) - (i : ℝ) / N)| := by
      rw [abs_mul, abs_of_pos hlenpos]
    have hdiff : z - (a + (b - a) * ((i : ℝ) / N)) =
        (b - a) * ((z - a) / (b - a) - (i : ℝ) / N) := by
      rw [hrepr]
      field_simp [ne_of_gt hlenpos]
      ring_nf
    calc
      |z - (a + (b - a) * ((i : ℝ) / N))| =
          |(b - a) * ((z - a) / (b - a) - (i : ℝ) / N)| := by rw [hdiff]
      _ = (b - a) * |((z - a) / (b - a) - (i : ℝ) / N)| := hscale
      _ ≤ (b - a) * (1 / N) := mul_le_mul_of_nonneg_left hdist (le_of_lt hlenpos)
      _ = (b - a) / N := by ring_nf

private lemma iSup_enorm_le_of_grid {Ω : Type*} (T ℓ β θ R : ℝ) (k : ℕ)
    (hT : 0 ≤ T) (hℓ : 0 ≤ ℓ) (hθ : 0 ≤ θ)
    (X : Ω → ℝ × ℝ → ℂ) (ω : Ω) (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
    (δt δx B : ℝ) (hδt : 0 ≤ δt) (_hδx : 0 ≤ δx)
    (hmeshT : 2 * T / N ≤ δt) (hmeshX : ℓ / M ≤ δx) (hδt1 : δt ≤ 1)
    (hgrid : ∀ i ∈ Finset.range (N + 1), ∀ j ∈ Finset.range (M + 1),
      ‖X ω (-T + (2 * T) * ((i : ℝ) / N), ℓ * ((j : ℝ) / M))‖ ≤ B)
    (hmod : ∀ t ∈ Icc (-T) T, ∀ s ∈ Icc (-T) T, ∀ x ∈ Icc 0 ℓ, ∀ y ∈ Icc 0 ℓ,
      |t - s| ≤ 1 →
        ‖X ω (t, x) - X ω (s, y)‖ ≤
          R * (2 : ℝ) ^ (β * k) * (|t - s| ^ θ + |x - y|)) :
    (⨆ t ∈ Icc (-T) T, ⨆ x ∈ Icc 0 ℓ, ‖X ω (t, x)‖ₑ) ≤
      ENNReal.ofReal (B + |R| * (2 : ℝ) ^ (β * k) * (δt ^ θ + δx)) := by
  have hscale : 0 ≤ (2 : ℝ) ^ (β * k) := by positivity
  have hpowt : 0 ≤ δt ^ θ := Real.rpow_nonneg hδt θ
  have hpowt_bound :
      ∀ t ∈ Icc (-T) T, ∀ x ∈ Icc 0 ℓ,
        ‖X ω (t, x)‖ ≤ B + |R| * (2 : ℝ) ^ (β * k) * (δt ^ θ + δx) := by
    intro t ht x hx
    obtain ⟨i, hi, hit, hdistt⟩ := exists_interval_grid_point (-T) T t N hN (by linarith)
      ht
    obtain ⟨j, hj, hjx, hdistx⟩ := exists_interval_grid_point 0 ℓ x M hM hℓ
      hx
    have hit' : -T + (2 * T) * ((i : ℝ) / N) ∈ Icc (-T) T := by
      convert hit using 1; ring_nf
    have hjx' : ℓ * ((j : ℝ) / M) ∈ Icc 0 ℓ := by simpa using hjx
    have hdT : |t - (-T + (2 * T) * ((i : ℝ) / N))| ≤ δt := by
      have hdistt' : |t - (-T + (2 * T) * ((i : ℝ) / N))| ≤ 2 * T / N := by
        convert hdistt using 1 <;> ring_nf
      exact hdistt'.trans hmeshT
    have hdX : |x - ℓ * ((j : ℝ) / M)| ≤ δx := by
      have hdistx' : |x - ℓ * ((j : ℝ) / M)| ≤ ℓ / M := by
        simpa using hdistx
      exact hdistx'.trans hmeshX
    have hinc := hmod t ht _ hit' x hx _ hjx' (le_trans hdT hδt1)
    have hinc' : ‖X ω (t, x) - X ω (-T + (2 * T) * ((i : ℝ) / N),
        ℓ * ((j : ℝ) / M))‖ ≤
        |R| * (2 : ℝ) ^ (β * k) * (δt ^ θ + δx) := by
      calc
        _ ≤ R * (2 : ℝ) ^ (β * k) *
            (|t - (-T + (2 * T) * ((i : ℝ) / N))| ^ θ +
              |x - ℓ * ((j : ℝ) / M)|) := hinc
        _ ≤ |R| * (2 : ℝ) ^ (β * k) * (δt ^ θ + δx) := by
          have hsmall : |t - (-T + (2 * T) * ((i : ℝ) / N))| ^ θ +
              |x - ℓ * ((j : ℝ) / M)| ≤ δt ^ θ + δx :=
            add_le_add (Real.rpow_le_rpow (abs_nonneg _) hdT hθ) hdX
          have hsmall0 : 0 ≤ |t - (-T + (2 * T) * ((i : ℝ) / N))| ^ θ +
              |x - ℓ * ((j : ℝ) / M)| :=
            add_nonneg (Real.rpow_nonneg (abs_nonneg _) θ) (abs_nonneg _)
          have hRscale : R * (2 : ℝ) ^ (β * k) ≤ |R| * (2 : ℝ) ^ (β * k) :=
            mul_le_mul_of_nonneg_right (le_abs_self R) hscale
          calc
            _ ≤ |R| * (2 : ℝ) ^ (β * k) *
                (|t - (-T + (2 * T) * ((i : ℝ) / N))| ^ θ +
                  |x - ℓ * ((j : ℝ) / M)|) :=
              mul_le_mul_of_nonneg_right hRscale hsmall0
            _ ≤ _ := mul_le_mul_of_nonneg_left hsmall (mul_nonneg (abs_nonneg _) hscale)
    have htri : ‖X ω (t, x)‖ ≤
        ‖X ω (t, x) - X ω (-T + (2 * T) * ((i : ℝ) / N),
          ℓ * ((j : ℝ) / M))‖ +
        ‖X ω (-T + (2 * T) * ((i : ℝ) / N), ℓ * ((j : ℝ) / M))‖ := by
      calc
        ‖X ω (t, x)‖ = ‖(X ω (t, x) -
            X ω (-T + (2 * T) * ((i : ℝ) / N), ℓ * ((j : ℝ) / M)) +
            X ω (-T + (2 * T) * ((i : ℝ) / N), ℓ * ((j : ℝ) / M)))‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    calc
      ‖X ω (t, x)‖ ≤ _ := htri
      _ ≤ |R| * (2 : ℝ) ^ (β * k) * (δt ^ θ + δx) + B :=
        add_le_add hinc' (hgrid i hi j hj)
      _ = B + |R| * (2 : ℝ) ^ (β * k) * (δt ^ θ + δx) := by ring_nf
  refine iSup_le fun t => iSup_le fun ht => iSup_le fun x => iSup_le fun hx => ?_
  calc
    ‖X ω (t, x)‖ₑ = ENNReal.ofReal ‖X ω (t, x)‖ := by
      simp
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hpowt_bound t ht x hx)

private def gridTimeCount (q a k : ℕ) : ℕ := q * 2 ^ (a * k)

private def gridSpaceCount (a k : ℕ) : ℕ := 2 ^ (a * k)

private noncomputable def gridTimeNode (T : ℝ) (N i : ℕ) : ℝ := -T + (2 * T) * ((i : ℝ) / N)

private noncomputable def gridSpaceNode (ℓ : ℝ) (M j : ℕ) : ℝ := ℓ * ((j : ℝ) / M)

private noncomputable def gridThreshold (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℝ) / 4)

private noncomputable def gridBadSet {Ω : Type*} (T ℓ : ℝ) (X : ℕ → Ω → ℝ × ℝ → ℂ)
    (q a a' k : ℕ) : Set Ω :=
  let N := gridTimeCount q a k
  let M := gridSpaceCount a' k
  ⋃ p ∈ (Finset.range (N + 1)).product (Finset.range (M + 1)),
    {ω | gridThreshold k < ‖X k ω (gridTimeNode T N p.1, gridSpaceNode ℓ M p.2)‖}

private lemma gridTimeNode_mem (T : ℝ) (N i : ℕ) (hT : 0 ≤ T) (hN : 0 < N)
    (hi : i ∈ Finset.range (N + 1)) : gridTimeNode T N i ∈ Icc (-T) T := by
  have hi_le : i ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hfrac0 : 0 ≤ (i : ℝ) / N := by positivity
  have hfrac1 : (i : ℝ) / N ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hN)]
    exact_mod_cast hi_le
  have hleft : 0 ≤ (2 * T) * ((i : ℝ) / N) := by positivity
  have hright : (2 * T) * ((i : ℝ) / N) ≤ 2 * T := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac1 (by positivity)
  change -T ≤ -T + (2 * T) * ((i : ℝ) / N) ∧
    -T + (2 * T) * ((i : ℝ) / N) ≤ T
  constructor <;> nlinarith [hleft, hright, hT]

private lemma gridSpaceNode_mem (ℓ : ℝ) (M j : ℕ) (hℓ : 0 ≤ ℓ) (hM : 0 < M)
    (hj : j ∈ Finset.range (M + 1)) : gridSpaceNode ℓ M j ∈ Icc 0 ℓ := by
  have hj_le : j ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hfrac0 : 0 ≤ (j : ℝ) / M := by positivity
  have hfrac1 : (j : ℝ) / M ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hM)]
    exact_mod_cast hj_le
  have hleft : 0 ≤ ℓ * ((j : ℝ) / M) := mul_nonneg hℓ hfrac0
  have hright : ℓ * ((j : ℝ) / M) ≤ ℓ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hfrac1 hℓ
  change 0 ≤ ℓ * ((j : ℝ) / M) ∧ ℓ * ((j : ℝ) / M) ≤ ℓ
  exact ⟨hleft, hright⟩

private noncomputable def gridTailEnvelope (q a a' : ℕ) (C₀ : ℝ) (k : ℕ) : ℝ :=
  ((2 * (q + 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((a + a') * k) * C₀ *
    Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2)) / C₀)

private lemma summable_gridTailEnvelope (q a a' : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) :
    Summable (gridTailEnvelope q a a' C₀) := by
  let u : ℕ → ℝ := fun k => (2 : ℝ) ^ ((k : ℝ) / 2)
  let d : ℝ := (2 * (a + a' + 1) : ℕ)
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) / 2) atTop atTop := by
    convert (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : 0 < (1 / 2 : ℝ)))
      using 1; ext k; ring_nf
  have hu : Tendsto u atTop atTop := by
    change Tendsto (fun k : ℕ => (2 : ℝ) ^ ((k : ℝ) / 2)) atTop atTop
    exact (tendsto_rpow_atTop_of_base_gt_one (2 : ℝ) (by norm_num)).comp hnat
  have hdecay :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero d C₀⁻¹ (by positivity)).comp hu
  have hexp : ∀ k : ℕ,
      (2 : ℝ) ^ ((a + a') * k) * (2 : ℝ) ^ k = u k ^ d := by
    intro k
    dsimp [u, d]
    have hleft :
        (2 : ℝ) ^ ((a + a') * k) * (2 : ℝ) ^ k =
          (2 : ℝ) ^ (((a + a') * k : ℕ) : ℝ) * (2 : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast, Real.rpow_natCast]
    rw [hleft, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  have hmul : Tendsto (fun k => gridTailEnvelope q a a' C₀ k * (2 : ℝ) ^ k)
      atTop (𝓝 0) := by
    have heq : ∀ k, gridTailEnvelope q a a' C₀ k * (2 : ℝ) ^ k =
        (((2 * (q + 1) : ℕ) : ℝ) * C₀) * (u k ^ d * Real.exp (-C₀⁻¹ * u k)) := by
      intro k
      have hexpArg : (-((2 : ℝ) ^ ((k : ℝ) / 2))) / C₀ = -C₀⁻¹ * u k := by
        dsimp [u]
        field_simp [ne_of_gt hC₀]
      calc
        _ = (((2 * (q + 1) : ℕ) : ℝ) * C₀) *
            ((2 : ℝ) ^ ((a + a') * k) * (2 : ℝ) ^ k * Real.exp (-C₀⁻¹ * u k)) := by
              dsimp [gridTailEnvelope]
              rw [hexpArg]
              ring_nf
        _ = (((2 * (q + 1) : ℕ) : ℝ) * C₀) * (u k ^ d * Real.exp (-C₀⁻¹ * u k)) := by
              rw [hexp k]
    have hfun : (fun k => gridTailEnvelope q a a' C₀ k * (2 : ℝ) ^ k) =
        (fun k => (((2 * (q + 1) : ℕ) : ℝ) * C₀) *
          (u k ^ d * Real.exp (-C₀⁻¹ * u k))) := funext heq
    rw [hfun]
    simpa [Function.comp_apply] using
      hdecay.const_mul (((2 * (q + 1) : ℕ) : ℝ) * C₀)
  have hlt : ∀ᶠ k : ℕ in atTop, gridTailEnvelope q a a' C₀ k * (2 : ℝ) ^ k < 1 :=
    hmul.eventually (Iio_mem_nhds (by norm_num))
  have hbound : ∀ᶠ k : ℕ in atTop, gridTailEnvelope q a a' C₀ k ≤ (1 / 2 : ℝ) ^ k := by
    filter_upwards [hlt] with k hk
    have hpow : 0 < (2 : ℝ) ^ k := by positivity
    have hdiv := (le_div_iff₀ hpow).2 hk.le
    simpa only [one_div_pow] using hdiv
  have hgeo : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hnonneg : ∀ k, 0 ≤ gridTailEnvelope q a a' C₀ k := by
    intro k
    simp only [gridTailEnvelope]
    positivity
  exact hgeo.of_norm_bounded_eventually_nat (by
    filter_upwards [hbound] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (hnonneg k)]
    exact hk)

private lemma gridThreshold_eq_pow (k : ℕ) :
    gridThreshold k = ((2 : ℝ) ^ (-(1 : ℝ) / 4)) ^ k := by
  dsimp [gridThreshold]
  rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) (-(1 : ℝ) / 4) k]
  congr 1
  ring_nf

private lemma gridTimeModulus_decay (a k : ℕ) (β θ : ℝ) :
    (2 : ℝ) ^ (β * k) * ((1 / (2 : ℝ) ^ (a * k)) ^ θ) =
      ((2 : ℝ) ^ (β - (a : ℝ) * θ)) ^ k := by
  have hden : (1 / (2 : ℝ) ^ (a * k)) = (2 : ℝ) ^ (-((a * k : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (a * k), one_div, ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
  calc
    _ = (2 : ℝ) ^ (β * k) * ((2 : ℝ) ^ (-((a * k : ℕ) : ℝ))) ^ θ := by rw [hden]
    _ = (2 : ℝ) ^ (β * k) * (2 : ℝ) ^ (-((a * k : ℕ) : ℝ) * θ) := by
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
    _ = (2 : ℝ) ^ (β * k + -((a * k : ℕ) : ℝ) * θ) := by
      rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    _ = (2 : ℝ) ^ ((β - (a : ℝ) * θ) * k) := by
      congr 1; push_cast; ring_nf
    _ = ((2 : ℝ) ^ (β - (a : ℝ) * θ)) ^ k :=
      Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ)) _ _

private lemma gridSpaceModulus_decay (a k : ℕ) (β ℓ : ℝ) :
    (2 : ℝ) ^ (β * k) * (ℓ / (2 : ℝ) ^ (a * k)) =
      ℓ * ((2 : ℝ) ^ (β - (a : ℝ))) ^ k := by
  have hdiv : ℓ / (2 : ℝ) ^ (a * k) = ℓ * (2 : ℝ) ^ (-((a * k : ℕ) : ℝ)) := by
    rw [← Real.rpow_natCast (2 : ℝ) (a * k), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ))]
  have hexp : (2 : ℝ) ^ (β * k) * (2 : ℝ) ^ (-((a * k : ℕ) : ℝ)) =
      (2 : ℝ) ^ ((β - (a : ℝ)) * k) := by
    rw [← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
    congr 1
    push_cast
    ring_nf
  calc
    _ = ℓ * ((2 : ℝ) ^ (β * k) * (2 : ℝ) ^ (-((a * k : ℕ) : ℝ))) := by
      rw [hdiv]; ring_nf
    _ = ℓ * (2 : ℝ) ^ ((β - (a : ℝ)) * k) := by rw [hexp]
    _ = ℓ * ((2 : ℝ) ^ (β - (a : ℝ))) ^ k := by
      rw [Real.rpow_mul_natCast (by norm_num : 0 ≤ (2 : ℝ))]

private noncomputable def gridPathBound (ℓ β θ K : ℝ) (a a' k : ℕ) : ℝ :=
  gridThreshold k + K * (2 : ℝ) ^ (β * k) *
    ((1 / (2 : ℝ) ^ (a * k)) ^ θ + ℓ / (2 : ℝ) ^ (a' * k))

private lemma summable_gridPathBound (ℓ β θ K : ℝ) (a a' : ℕ)
    (hβ₁ : β < (a : ℝ) * θ) (hβ₂ : β < (a' : ℝ)) :
    Summable (gridPathBound ℓ β θ K a a') := by
  let b₀ : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 4)
  let b₁ : ℝ := (2 : ℝ) ^ (β - (a : ℝ) * θ)
  let b₂ : ℝ := (2 : ℝ) ^ (β - (a' : ℝ))
  have hb₀ : 0 ≤ b₀ := by positivity [b₀]
  have hb₀' : b₀ < 1 := by
    dsimp [b₀]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hb₁ : 0 ≤ b₁ := by positivity [b₁]
  have hb₁' : b₁ < 1 := by
    dsimp [b₁]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hb₂ : 0 ≤ b₂ := by positivity [b₂]
  have hb₂' : b₂ < 1 := by
    dsimp [b₂]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h0 : Summable (fun k : ℕ => b₀ ^ k) := summable_geometric_of_lt_one hb₀ hb₀'
  have h1 : Summable (fun k : ℕ => b₁ ^ k) := summable_geometric_of_lt_one hb₁ hb₁'
  have h2 : Summable (fun k : ℕ => b₂ ^ k) := summable_geometric_of_lt_one hb₂ hb₂'
  have hEq : ∀ k, gridPathBound ℓ β θ K a a' k =
      b₀ ^ k + K * b₁ ^ k + (K * ℓ) * b₂ ^ k := by
    intro k
    dsimp [gridPathBound, b₀, b₁, b₂]
    rw [gridThreshold_eq_pow, mul_add]
    rw [mul_assoc, gridTimeModulus_decay a k β θ]
    rw [mul_assoc, gridSpaceModulus_decay a' k β ℓ]
    ring
  have hsum : Summable (fun k : ℕ => b₀ ^ k + K * b₁ ^ k + (K * ℓ) * b₂ ^ k) := by
    exact (h0.add (h1.mul_left K)).add (h2.mul_left (K * ℓ))
  exact hsum.congr fun k => (hEq k).symm

private lemma gridThreshold_sq_mul_pow (k : ℕ) :
    gridThreshold k ^ 2 * (2 : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) / 2) := by
  dsimp [gridThreshold]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(k : ℝ) / 4)) 2,
    ← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), ← Real.rpow_natCast (2 : ℝ) k,
    ← Real.rpow_add (by norm_num : 0 < (2 : ℝ))]
  congr 1
  push_cast
  ring_nf

/-- SF7, reverse Fatou for events (continuity from above). -/
theorem limsup_measure_le_measure_limsup {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (G : ℕ → Set Ω) (hG : ∀ n, MeasurableSet (G n)) :
    limsup (fun n ↦ P (G n)) atTop ≤ P (limsup G atTop) := by
  let H : ℕ → Set Ω := fun m => ⋃ n ≥ m, G n
  have hH_meas : ∀ m, MeasurableSet (H m) := by
    intro m
    exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun hnm => hG n
  have hH_anti : Antitone H := by
    intro m n hmn x hx
    simp only [H, mem_iUnion] at hx ⊢
    rcases hx with ⟨k, hkm, hxk⟩
    exact ⟨k, le_trans hmn hkm, hxk⟩
  have hfinite : ∃ m, P (H m) ≠ ∞ := by
    refine ⟨0, ?_⟩
    apply ne_of_lt
    calc
      P (H 0) ≤ P univ := measure_mono (by
        intro x hx
        exact mem_univ x)
      _ < ∞ := measure_lt_top P univ
  have hmeas : ∀ m, NullMeasurableSet (H m) P := fun m => (hH_meas m).nullMeasurableSet
  have hcont := tendsto_measure_iInter_atTop hmeas hH_anti hfinite
  have hanti : Antitone fun m => P (H m) := fun m n hmn => measure_mono (hH_anti hmn)
  have hlim := tendsto_atTop_iInf hanti
  have hEq : P (⋂ m, H m) = ⨅ m, P (H m) := by
    exact tendsto_nhds_unique hcont hlim
  have hset : limsup G atTop = ⋂ m, H m := by
    rw [limsup_eq_iInf_iSup_of_nat]
    ext x
    simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, H]
  rw [limsup_eq_iInf_iSup_of_nat, hset, hEq]
  apply iInf_mono
  intro m
  apply iSup_le
  intro n
  apply iSup_le
  intro hnm
  exact measure_mono (by
    intro x hx
    change x ∈ ⋃ n ≥ m, G n
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨hnm, hx⟩⟩)

/-- I7, the random-series block lemma: measurable continuous blocks with deterministic pathwise
moduli (`R` arbitrary, neither measurable nor integrable) and Gaussian tails at fixed points have
almost surely summable suprema on `[-T, T] × [0, ℓ]`. Continuity and measurability of the blocks
(hypothesis (i) of the write-up) are not needed: the modulus implies continuity and the tail
events are only bounded from above. -/
theorem ae_tsum_iSup_blocks_lt_top {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T ℓ β θ₀ C₀ : ℝ) (hT : 0 ≤ T) (hℓ : 0 < ℓ) (hβ : 0 ≤ β)
    (hθ₀ : 0 < θ₀) (hθ₀' : θ₀ ≤ 1) (hC₀ : 0 < C₀) (X : ℕ → Ω → ℝ × ℝ → ℂ) (R : Ω → ℝ)
    (hmod : ∀ᵐ ϖ ∂P, ∀ k : ℕ, ∀ t ∈ Set.Icc (-T) T, ∀ s ∈ Set.Icc (-T) T,
      ∀ x ∈ Set.Icc 0 ℓ, ∀ y ∈ Set.Icc 0 ℓ, |t - s| ≤ 1 →
        ‖X k ϖ (t, x) - X k ϖ (s, y)‖ ≤ R ϖ * (2 : ℝ) ^ (β * k) * (|t - s| ^ θ₀ + |x - y|))
    (htail : ∀ (k : ℕ), ∀ t ∈ Set.Icc (-T) T, ∀ x ∈ Set.Icc 0 ℓ, ∀ lam : ℝ, 0 < lam →
      P {ϖ | lam < ‖X k ϖ (t, x)‖} ≤
        ENNReal.ofReal (C₀ * Real.exp (-(lam ^ 2 * (2 : ℝ) ^ k / C₀)))) :
    ∀ᵐ ϖ ∂P, (∑' k, ⨆ t ∈ Set.Icc (-T) T, ⨆ x ∈ Set.Icc 0 ℓ, ‖X k ϖ (t, x)‖ₑ) < ⊤ := by
  classical
  obtain ⟨a, ha⟩ := exists_nat_gt (β / θ₀)
  have hβ_le : β ≤ β / θ₀ := by
    rw [le_div_iff₀ hθ₀]
    nlinarith [mul_le_mul_of_nonneg_right hθ₀' hβ]
  have ha_pos : 0 < (a : ℝ) := by
    have hdiv : 0 ≤ β / θ₀ := div_nonneg hβ (le_of_lt hθ₀)
    linarith
  have haθ : β < (a : ℝ) * θ₀ := by
    calc
      β = (β / θ₀) * θ₀ := by field_simp [ne_of_gt hθ₀]
      _ < (a : ℝ) * θ₀ := mul_lt_mul_of_pos_right ha hθ₀
  obtain ⟨a', ha'₀⟩ := exists_nat_gt (β / θ₀)
  have ha' : β < (a' : ℝ) := lt_of_le_of_lt hβ_le ha'₀
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * T)
  have hqpos : 0 < q := by
    exact_mod_cast (lt_of_le_of_lt (by positivity : (0 : ℝ) ≤ 2 * T) hq)
  have hqR : 2 * T ≤ (q : ℝ) := hq.le
  let N : ℕ → ℕ := gridTimeCount q a
  let M : ℕ → ℕ := gridSpaceCount a'
  let δt : ℕ → ℝ := fun k => 1 / (2 : ℝ) ^ (a * k)
  let δx : ℕ → ℝ := fun k => ℓ / (2 : ℝ) ^ (a' * k)
  have hNpos : ∀ k, 0 < N k := by
    intro k
    change 0 < q * 2 ^ (a * k)
    exact Nat.mul_pos hqpos (by positivity)
  have hMpos : ∀ k, 0 < M k := by
    intro k
    change 0 < 2 ^ (a' * k)
    exact pow_pos (by omega) _
  have hNcast : ∀ k, (N k : ℝ) = (q : ℝ) * (2 : ℝ) ^ (a * k) := by
    intro k
    simp [N, gridTimeCount, Nat.cast_mul, Nat.cast_pow]
  have hMcast : ∀ k, (M k : ℝ) = (2 : ℝ) ^ (a' * k) := by
    intro k
    simp [M, gridSpaceCount, Nat.cast_pow]
  have hmeshT : ∀ k, 2 * T / (N k : ℝ) ≤ δt k := by
    intro k
    rw [hNcast k]
    dsimp [δt]
    apply (div_le_iff₀ (mul_pos (by exact_mod_cast hqpos) (pow_pos (by norm_num) _))).2
    calc
      2 * T ≤ (q : ℝ) := hqR
      _ = (1 / (2 : ℝ) ^ (a * k)) * ((q : ℝ) * (2 : ℝ) ^ (a * k)) := by field_simp
  have hmeshX : ∀ k, ℓ / (M k : ℝ) ≤ δx k := by
    intro k
    rw [hMcast k]
  have hmeshT1 : ∀ k, δt k ≤ 1 := by
    intro k
    dsimp [δt]
    exact (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
  have hδt_nonneg : ∀ k, 0 ≤ δt k := fun k => by positivity [δt]
  have hδx_nonneg : ∀ k, 0 ≤ δx k := fun k => by positivity [δx]
  have htime_mem : ∀ k i, i ∈ Finset.range (N k + 1) →
      gridTimeNode T (N k) i ∈ Icc (-T) T := by
    intro k i hi
    exact gridTimeNode_mem T (N k) i hT (hNpos k) hi
  have hspace_mem : ∀ k j, j ∈ Finset.range (M k + 1) →
      gridSpaceNode ℓ (M k) j ∈ Icc 0 ℓ := by
    intro k j hj
    exact gridSpaceNode_mem ℓ (M k) j hℓ.le (hMpos k) hj
  have hcardNat : ∀ k,
      ((Finset.range (N k + 1)).product (Finset.range (M k + 1))).card ≤
        (2 * (q + 1)) * 2 ^ ((a + a') * k) := by
    intro k
    let p := 2 ^ (a * k)
    let r := 2 ^ (a' * k)
    have hp : 1 ≤ p := by
      simp only [p]
      exact Nat.one_le_pow' _ 1
    have hr : 1 ≤ r := by
      simp only [r]
      exact Nat.one_le_pow' _ 1
    have hN : N k + 1 ≤ (q + 1) * p := by
      change q * p + 1 ≤ (q + 1) * p
      nlinarith [hp]
    have hM : M k + 1 ≤ 2 * r := by
      change r + 1 ≤ 2 * r
      nlinarith [hr]
    have hpr : p * r = 2 ^ ((a + a') * k) := by
      dsimp [p, r]
      rw [← pow_add]
      rw [Nat.add_mul]
    calc
      ((Finset.range (N k + 1)).product (Finset.range (M k + 1))).card =
          (N k + 1) * (M k + 1) := by simp
      _ ≤ ((q + 1) * p) * (2 * r) := Nat.mul_le_mul hN hM
      _ = (2 * (q + 1)) * 2 ^ ((a + a') * k) := by rw [← hpr]; ring_nf
  have hbadBound : ∀ k, P (gridBadSet T ℓ X q a a' k) ≤
      ENNReal.ofReal (gridTailEnvelope q a a' C₀ k) := by
    intro k
    let J := (Finset.range (N k + 1)).product (Finset.range (M k + 1))
    let c : ℝ := C₀ * Real.exp (-((2 : ℝ) ^ ((k : ℝ) / 2)) / C₀)
    have hc : 0 ≤ c := by positivity [c]
    have hterm : ∀ p ∈ J,
        P {ϖ | gridThreshold k <
          ‖X k ϖ (gridTimeNode T (N k) p.1, gridSpaceNode ℓ (M k) p.2)‖} ≤
            ENNReal.ofReal c := by
      intro p hp
      have hp' := Finset.mem_product.mp hp
      have ht := htime_mem k p.1 hp'.1
      have hx := hspace_mem k p.2 hp'.2
      have hlam : 0 < gridThreshold k := by
        dsimp [gridThreshold]
        exact Real.rpow_pos_of_pos (by norm_num) _
      have htail' := htail k (gridTimeNode T (N k) p.1) ht
        (gridSpaceNode ℓ (M k) p.2) hx (gridThreshold k) hlam
      rw [gridThreshold_sq_mul_pow] at htail'
      simpa [c, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using htail'
    have hunion : P (gridBadSet T ℓ X q a a' k) ≤
        ∑ p ∈ J, P {ϖ | gridThreshold k <
          ‖X k ϖ (gridTimeNode T (N k) p.1, gridSpaceNode ℓ (M k) p.2)‖} := by
      simpa [gridBadSet, N, M, J] using
        (measure_biUnion_finset_le J fun p =>
          {ϖ | gridThreshold k <
            ‖X k ϖ (gridTimeNode T (N k) p.1, gridSpaceNode ℓ (M k) p.2)‖})
    have hsum : P (gridBadSet T ℓ X q a a' k) ≤ (J.card : ℝ≥0∞) * ENNReal.ofReal c := by
      calc
        P (gridBadSet T ℓ X q a a' k) ≤ _ := hunion
        _ ≤ ∑ p ∈ J, ENNReal.ofReal c := by
          apply Finset.sum_le_sum
          intro p hp
          exact hterm p hp
        _ = (J.card : ℝ≥0∞) * ENNReal.ofReal c := by simp [Finset.sum_const, nsmul_eq_mul]
    have hcardReal : (J.card : ℝ) ≤ (2 * (q + 1) : ℕ) * (2 : ℝ) ^ ((a + a') * k) := by
      exact_mod_cast hcardNat k
    have hreal : (J.card : ℝ) * c ≤
        ((2 * (q + 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((a + a') * k) * c := by
      exact mul_le_mul_of_nonneg_right hcardReal hc
    calc
      P (gridBadSet T ℓ X q a a' k) ≤ (J.card : ℝ≥0∞) * ENNReal.ofReal c := hsum
      _ = ENNReal.ofReal ((J.card : ℝ) * c) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (J.card : ℝ))]
      _ ≤ ENNReal.ofReal (((2 * (q + 1) : ℕ) : ℝ) * (2 : ℝ) ^ ((a + a') * k) * c) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal (gridTailEnvelope q a a' C₀ k) := by
        simp [gridTailEnvelope, c, mul_assoc]
  have hbadSummable : ∑' k, P (gridBadSet T ℓ X q a a' k) ≠ ⊤ := by
    have henv : Summable (gridTailEnvelope q a a' C₀) :=
      summable_gridTailEnvelope q a a' C₀ hC₀
    have hfinite : ∑' k, ENNReal.ofReal (gridTailEnvelope q a a' C₀ k) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (by
        intro k
        dsimp [gridTailEnvelope]
        positivity) henv]
      exact ENNReal.ofReal_lt_top
    have hle : (∑' k, P (gridBadSet T ℓ X q a a' k)) ≤
        ∑' k, ENNReal.ofReal (gridTailEnvelope q a a' C₀ k) :=
      tsum_le_tsum hbadBound
    exact ne_of_lt (lt_of_le_of_lt hle hfinite)
  have hbadZero : P (limsup (fun k => gridBadSet T ℓ X q a a' k) atTop) = 0 :=
    measure_limsup_atTop_eq_zero hbadSummable
  have hnotBad : ∀ᵐ ω ∂P, ω ∉ limsup (fun k => gridBadSet T ℓ X q a a' k) atTop := by
    rw [ae_iff]
    simpa using hbadZero
  have hlimset : limsup (fun k => gridBadSet T ℓ X q a a' k) atTop =
      ⋂ m, ⋃ k ≥ m, gridBadSet T ℓ X q a a' k := by
    rw [limsup_eq_iInf_iSup_of_nat]
    ext ω
    simp only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion]
  filter_upwards [hmod, hnotBad] with ω hωmod hωbad
  have hωbad' : ω ∉ ⋂ m, ⋃ k ≥ m, gridBadSet T ℓ X q a a' k := by
    rw [← hlimset]
    exact hωbad
  have hfreq : ¬ ∀ m, ∃ k, m ≤ k ∧ ω ∈ gridBadSet T ℓ X q a a' k := by
    simpa only [iInf_eq_iInter, iSup_eq_iUnion, mem_iInter, mem_iUnion, exists_prop] using hωbad'
  obtain ⟨K, hK⟩ : ∃ K, ∀ k ≥ K, ω ∉ gridBadSet T ℓ X q a a' k := by
    by_contra h
    push Not at h
    apply hfreq
    intro m
    obtain ⟨k, hmk, hmem⟩ := h m
    exact ⟨k, hmk, by simpa using hmem⟩
  let gridSum : ℕ → ℝ := fun k =>
    ∑ p ∈ (Finset.range (N k + 1)).product (Finset.range (M k + 1)),
      ‖X k ω (gridTimeNode T (N k) p.1, gridSpaceNode ℓ (M k) p.2)‖
  let err : ℕ → ℝ := fun k =>
    |R ω| * (2 : ℝ) ^ (β * k) * (δt k ^ θ₀ + δx k)
  let pathBound : ℕ → ℝ := fun k => gridPathBound ℓ β θ₀ |R ω| a a' k
  let C : ℕ → ℝ := fun k => if k < K then gridSum k + err k else pathBound k
  have hgridSum_nonneg : ∀ k, 0 ≤ gridSum k := by
    intro k
    apply Finset.sum_nonneg
    intro p hp
    exact norm_nonneg _
  have herr_nonneg : ∀ k, 0 ≤ err k := by
    intro k
    dsimp [err]
    positivity
  have hpath_nonneg : ∀ k, 0 ≤ pathBound k := by
    intro k
    have hthreshold : 0 ≤ gridThreshold k := by
      have hpos : 0 < gridThreshold k := by
        dsimp [gridThreshold]
        exact Real.rpow_pos_of_pos (by norm_num) _
      exact hpos.le
    simpa [pathBound, gridPathBound, err, δt, δx] using
      add_nonneg hthreshold (herr_nonneg k)
  have hC_nonneg : ∀ k, 0 ≤ C k := by
    intro k
    by_cases hk : k < K
    · simpa [C, hk] using add_nonneg (hgridSum_nonneg k) (herr_nonneg k)
    · simpa [C, hk] using hpath_nonneg k
  have hgridAny : ∀ k i, i ∈ Finset.range (N k + 1) → ∀ j,
      j ∈ Finset.range (M k + 1) →
        ‖X k ω (gridTimeNode T (N k) i, gridSpaceNode ℓ (M k) j)‖ ≤ gridSum k := by
    intro k i hi j hj
    let J := (Finset.range (N k + 1)).product (Finset.range (M k + 1))
    change ‖X k ω (gridTimeNode T (N k) i, gridSpaceNode ℓ (M k) j)‖ ≤
      ∑ p ∈ J, ‖X k ω (gridTimeNode T (N k) p.1, gridSpaceNode ℓ (M k) p.2)‖
    exact Finset.single_le_sum (s := J)
      (f := fun p : ℕ × ℕ =>
        ‖X k ω (gridTimeNode T (N k) p.1, gridSpaceNode ℓ (M k) p.2)‖)
      (fun p hp => norm_nonneg _) (a := (i, j)) (Finset.mem_product.mpr ⟨hi, hj⟩)
  have hgridGood : ∀ k, K ≤ k → ∀ i, i ∈ Finset.range (N k + 1) → ∀ j,
      j ∈ Finset.range (M k + 1) →
        ‖X k ω (gridTimeNode T (N k) i, gridSpaceNode ℓ (M k) j)‖ ≤ gridThreshold k := by
    intro k hk i hi j hj
    apply le_of_not_gt
    intro hlt
    have hmem : ω ∈ gridBadSet T ℓ X q a a' k := by
      simp only [gridBadSet, mem_iUnion]
      exact ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, hlt⟩
    exact hK k hk hmem
  have hpath_summable : Summable pathBound := by
    simpa [pathBound] using summable_gridPathBound ℓ β θ₀ |R ω| a a' haθ ha'
  have hC_summable : Summable C :=
    hpath_summable.of_norm_bounded_eventually_nat (by
      filter_upwards [eventually_ge_atTop K] with k hk
      have hEq : C k = pathBound k := by simp [C, Nat.not_lt.mpr hk]
      rw [hEq, Real.norm_eq_abs, abs_of_nonneg (hpath_nonneg k)])
  have hsup_bound : ∀ k,
      (⨆ t ∈ Icc (-T) T, ⨆ x ∈ Icc 0 ℓ, ‖X k ω (t, x)‖ₑ) ≤ ENNReal.ofReal (C k) := by
    intro k
    by_cases hk : k < K
    · have hs := iSup_enorm_le_of_grid T ℓ β θ₀ (R ω) k hT hℓ.le hθ₀.le
        (X k) ω (N k) (M k) (hNpos k) (hMpos k) (δt k) (δx k) (gridSum k)
        (hδt_nonneg k) (hδx_nonneg k) (hmeshT k) (hmeshX k) (hmeshT1 k)
        (fun i hi j hj => hgridAny k i hi j hj) (hωmod k)
      simpa [C, hk, err, δt, δx] using hs
    · have hk' : K ≤ k := Nat.le_of_not_gt hk
      have hs := iSup_enorm_le_of_grid T ℓ β θ₀ (R ω) k hT hℓ.le hθ₀.le
        (X k) ω (N k) (M k) (hNpos k) (hMpos k) (δt k) (δx k) (gridThreshold k)
        (hδt_nonneg k) (hδx_nonneg k) (hmeshT k) (hmeshX k) (hmeshT1 k)
        (fun i hi j hj => hgridGood k hk' i hi j hj) (hωmod k)
      simpa [C, hk, pathBound, gridPathBound, δt, δx] using hs
  have hsum_finite : ∑' k, ENNReal.ofReal (C k) < ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hC_nonneg hC_summable]
    exact ENNReal.ofReal_lt_top
  have hsum_le : (∑' k, ⨆ t ∈ Icc (-T) T, ⨆ x ∈ Icc 0 ℓ, ‖X k ω (t, x)‖ₑ) ≤
      ∑' k, ENNReal.ofReal (C k) := tsum_le_tsum hsup_bound
  exact hsum_le.trans_lt hsum_finite

end InfiniteVolume
