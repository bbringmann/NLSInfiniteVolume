module

public import InfiniteVolume.LittlewoodPaley.HolderEstimates
public import InfiniteVolume.LittlewoodPaley.Weighted
public import InfiniteVolume.NLS.Nonlinearity
public import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# The good event of Section 5

One solution's half of the good event `good_{L,T,R}` (difference:def-good-event, lines 1354–1362)
and the event for the pair `(u_L, u_{L/2})`. The weighted `L^∞` bounds are transcribed pointwise:
`‖log(T+R+⟨x⟩)^{-γ} g‖_{L^∞} ≤ A₀ ⟺ ∀ x, ‖g x‖ ≤ A₀ log(T+R+⟨x⟩)^γ`, for continuous `g`.
-/

@[expose] public section

namespace InfiniteVolume

/-- One solution's half of the good event (difference:def-good-event, lines 1354–1362):
`‖log(T+R+⟨x⟩)^{-2/(p+3)} u‖_{L^∞([-T,T]×ℝ)} ≤ A₀` and, for every real `N ≥ 1`,
`N^{1/2-δ} ‖log(T+R+⟨x⟩)^{-1/2} P_{>N} u‖_{L^∞([-T,T]×ℝ)} ≤ A₀`, `P_{>N} = I - P_{≤N}`. -/
def IsGoodSolution (p δ A₀ T R : ℝ) (u : C(ℝ × ℝ, ℂ)) : Prop :=
  (∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ, ‖u (t, x)‖ ≤ A₀ * Real.log (T + R + jp x) ^ (2 / (p + 3))) ∧
  ∀ N : ℝ, 1 ≤ N → ∀ t ∈ Set.Icc (-T) T, ∀ x : ℝ,
    N ^ (1 / 2 - δ) * ‖u (t, x) - lowPass N (fun y ↦ u (t, y)) x‖ ≤
      A₀ * Real.log (T + R + jp x) ^ (1 / 2 : ℝ)

/-- The good event `good_{L,T,R}` for the pair `(u_L, u_{L/2})` (difference:eq-good-event). -/
def goodEvent (p δ A₀ T R : ℝ) (uL uM : C(ℝ × ℝ, ℂ)) : Prop :=
  IsGoodSolution p δ A₀ T R uL ∧ IsGoodSolution p δ A₀ T R uM

end InfiniteVolume

public section

open MeasureTheory
open scoped ENNReal

namespace InfiniteVolume

private lemma good_jp_one_le (x : ℝ) : 1 ≤ jp x := by
  have hsquare : jp x ^ 2 = 1 + x ^ 2 := by
    rw [jp, Real.sq_sqrt]
    positivity
  have hnonneg : 0 ≤ jp x := by
    unfold jp
    positivity
  nlinarith

private lemma good_log_ge_one (S x : ℝ) (hS : 10 ≤ S) :
    1 ≤ Real.log (S + jp x) := by
  have harg : Real.exp 1 ≤ S + jp x := by
    have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
    nlinarith [good_jp_one_le x]
  calc
    1 = Real.log (Real.exp 1) := by rw [Real.log_exp]
    _ ≤ Real.log (S + jp x) :=
      Real.log_le_log (Real.exp_pos _) harg

private lemma good_slice_continuous (u : C(ℝ × ℝ, ℂ)) (t : ℝ) :
    Continuous fun x ↦ u (t, x) :=
  u.continuous.comp (continuous_const.prodMk continuous_id)

private lemma weightedSup_log_le_of_pointwise (γ S B : ℝ)
    (hS : 10 ≤ S) (f : ℝ → ℂ)
    (hf : ∀ x, ‖f x‖ ≤ B * Real.log (S + jp x) ^ γ) :
    weightedSup (fun x ↦ Real.log (S + jp x) ^ (-γ)) f ≤
      ENNReal.ofReal B := by
  rw [weightedSup]
  refine iSup_le fun x ↦ ?_
  let L := Real.log (S + jp x)
  have hL : 1 ≤ L := by dsimp [L]; exact good_log_ge_one S x hS
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hweight : 0 ≤ L ^ (-γ) := Real.rpow_nonneg (by linarith [hL]) _
  have hcancel : L ^ (-γ) * L ^ γ = 1 := by
    calc
      L ^ (-γ) * L ^ γ = L ^ ((-γ) + γ) :=
        (Real.rpow_add hLpos _ _).symm
      _ = 1 := by simp
  have hprod : L ^ (-γ) * ‖f x‖ ≤ B := by
    calc
      L ^ (-γ) * ‖f x‖ ≤ L ^ (-γ) * (B * L ^ γ) :=
        mul_le_mul_of_nonneg_left (hf x) hweight
      _ = B * (L ^ (-γ) * L ^ γ) := by ring
      _ = B := by rw [hcancel]; ring
  calc
    ENNReal.ofReal (L ^ (-γ)) * ‖f x‖ₑ =
        ENNReal.ofReal (L ^ (-γ) * ‖f x‖) := by
          calc
            ENNReal.ofReal (L ^ (-γ)) * ‖f x‖ₑ =
                ENNReal.ofReal (L ^ (-γ)) * ENNReal.ofReal ‖f x‖ := by
                  rw [← ofReal_norm (f x)]
            _ = ENNReal.ofReal (L ^ (-γ) * ‖f x‖) := by
              rw [← ENNReal.ofReal_mul hweight]
    _ ≤ ENNReal.ofReal B := ENNReal.ofReal_le_ofReal hprod

private lemma norm_le_of_weightedSup_log (γ S B : ℝ)
    (hS : 10 ≤ S) (hB : 0 ≤ B) (f : ℝ → ℂ)
    (hF : weightedSup (fun x ↦ Real.log (S + jp x) ^ (-γ)) f ≤
      ENNReal.ofReal B) (x : ℝ) :
    ‖f x‖ ≤ B * Real.log (S + jp x) ^ γ := by
  let L := Real.log (S + jp x)
  have hL : 1 ≤ L := by dsimp [L]; exact good_log_ge_one S x hS
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hweight : 0 ≤ L ^ (-γ) := Real.rpow_nonneg (by linarith [hL]) _
  have hcancel : L ^ γ * L ^ (-γ) = 1 := by
    calc
      L ^ γ * L ^ (-γ) = L ^ (γ + (-γ)) :=
        (Real.rpow_add hLpos _ _).symm
      _ = 1 := by simp
  have hterm :
      ENNReal.ofReal (L ^ (-γ)) * ‖f x‖ₑ ≤ ENNReal.ofReal B := by
    exact (le_iSup_of_le x le_rfl).trans hF
  have hreal : L ^ (-γ) * ‖f x‖ ≤ B := by
    have hterm' := hterm
    rw [← ofReal_norm (f x), ← ENNReal.ofReal_mul hweight] at hterm'
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp hterm'
  have hLnonneg : 0 ≤ L := by linarith
  calc
    ‖f x‖ = 1 * ‖f x‖ := by ring
    _ = (L ^ γ * L ^ (-γ)) * ‖f x‖ := by rw [hcancel]
    _ = L ^ γ * (L ^ (-γ) * ‖f x‖) := by ring
    _ ≤ L ^ γ * B := mul_le_mul_of_nonneg_left hreal (Real.rpow_nonneg hLnonneg _)
    _ = B * L ^ γ := by ring

theorem goodEvent_mono {p δ A₀ T R₁ R₂ : ℝ} (hp : 3 ≤ p) (hR₁ : 0 ≤ R₁)
    (hT : 1 ≤ T) (hR : R₁ ≤ R₂) {uL uM : C(ℝ × ℝ, ℂ)}
    (h : goodEvent p δ A₀ T R₁ uL uM) :
    goodEvent p δ A₀ T R₂ uL uM := by
  rcases h with ⟨hL, hM⟩
  have hzeroT : (0 : ℝ) ∈ Set.Icc (-T) T := by
    constructor <;> linarith
  have harg0 : 1 < T + R₁ + jp 0 := by
    have hjp := good_jp_one_le (0 : ℝ)
    nlinarith
  have hA₀ : 0 ≤ A₀ := by
    have hlog : 0 < Real.log (T + R₁ + jp 0) :=
      Real.log_pos harg0
    have hexp : 0 < Real.log (T + R₁ + jp 0) ^ (2 / (p + 3)) :=
      Real.rpow_pos_of_pos hlog _
    have hbound := hL.1 0 hzeroT 0
    by_contra hneg
    have hAneg : A₀ < 0 := lt_of_not_ge hneg
    have hprod : A₀ * Real.log (T + R₁ + jp 0) ^ (2 / (p + 3)) < 0 :=
      mul_neg_of_neg_of_pos hAneg hexp
    linarith [norm_nonneg (uL (0, 0))]
  have hpow0 : 0 ≤ 2 / (p + 3) := by
    have hpden : 0 < p + 3 := by linarith
    positivity
  constructor
  · constructor
    · intro t ht x
      have harg₁ : 0 < T + R₁ + jp x := by
        have hjp := good_jp_one_le x
        nlinarith
      have harg₁ge : 1 ≤ T + R₁ + jp x := by
        have hjp := good_jp_one_le x
        nlinarith
      have harg₂ : T + R₁ + jp x ≤ T + R₂ + jp x := by
        linarith
      have hlog := Real.log_le_log harg₁ harg₂
      have hlognonneg : 0 ≤ Real.log (T + R₁ + jp x) :=
        Real.log_nonneg harg₁ge
      have hpow := Real.rpow_le_rpow hlognonneg hlog hpow0
      exact (hL.1 t ht x).trans (mul_le_mul_of_nonneg_left hpow hA₀)
    · intro N hN t ht x
      have harg₁ : 0 < T + R₁ + jp x := by
        have hjp := good_jp_one_le x
        nlinarith
      have harg₁ge : 1 ≤ T + R₁ + jp x := by
        have hjp := good_jp_one_le x
        nlinarith
      have harg₂ : T + R₁ + jp x ≤ T + R₂ + jp x := by
        linarith
      have hlog := Real.log_le_log harg₁ harg₂
      have hlognonneg : 0 ≤ Real.log (T + R₁ + jp x) :=
        Real.log_nonneg harg₁ge
      have hpow := Real.rpow_le_rpow hlognonneg hlog (by norm_num : 0 ≤ (1 / 2 : ℝ))
      exact (hL.2 N hN t ht x).trans
        (mul_le_mul_of_nonneg_left hpow hA₀)
  · constructor
    · intro t ht x
      have harg₁ : 0 < T + R₁ + jp x := by
        have hjp := good_jp_one_le x
        nlinarith
      have harg₁ge : 1 ≤ T + R₁ + jp x := by
        have hjp := good_jp_one_le x
        nlinarith
      have harg₂ : T + R₁ + jp x ≤ T + R₂ + jp x := by
        linarith
      have hlog := Real.log_le_log harg₁ harg₂
      have hlognonneg : 0 ≤ Real.log (T + R₁ + jp x) :=
        Real.log_nonneg harg₁ge
      have hpow := Real.rpow_le_rpow hlognonneg hlog hpow0
      exact (hM.1 t ht x).trans (mul_le_mul_of_nonneg_left hpow hA₀)
    · intro N hN t ht x
      have harg₁ : 0 < T + R₁ + jp x := by
        have hjp := good_jp_one_le x
        nlinarith
      have harg₁ge : 1 ≤ T + R₁ + jp x := by
        have hjp := good_jp_one_le x
        nlinarith
      have harg₂ : T + R₁ + jp x ≤ T + R₂ + jp x := by
        linarith
      have hlog := Real.log_le_log harg₁ harg₂
      have hlognonneg : 0 ≤ Real.log (T + R₁ + jp x) :=
        Real.log_nonneg harg₁ge
      have hpow := Real.rpow_le_rpow hlognonneg hlog (by norm_num : 0 ≤ (1 / 2 : ℝ))
      exact (hM.2 N hN t ht x).trans
        (mul_le_mul_of_nonneg_left hpow hA₀)

theorem good_holder_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ u : C(ℝ × ℝ, ℂ), IsGoodSolution p δ A₀ T R u →
        ∀ t ∈ Set.Icc (-T) T, ∀ x₀ : ℝ,
          holderNorm (1 / 2 - δ) (Set.Icc (x₀ - 1) (x₀ + 1))
              (fun x ↦ u (t, x)) ≤
            ENNReal.ofReal (C * Real.log (T + R + jp x₀) ^ (1 / 2 : ℝ)) := by
  let a := (1 / 2 : ℝ) - δ
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hκ : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hγ : 0 ≤ 2 / (p + 3) := by
    have hpden : 0 < p + 3 := by linarith
    positivity
  have hγα : 2 / (p + 3) ≤ (1 / 2 : ℝ) := by
    apply (div_le_iff₀ (by linarith : 0 < p + 3)).2
    nlinarith
  obtain ⟨C₀, hC₀, hbridge⟩ :=
    holderNorm_le_of_highPass_decay a (1 / 2 : ℝ) ha0 ha1 hκ
  refine ⟨max 1 (C₀ * A₀), le_max_left _ _, ?_⟩
  intro T hT R hR u hu t ht x₀
  let S := T + R
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hslice := good_slice_continuous u t
  have hpoint : ∀ x, ‖u (t, x)‖ ≤ A₀ * Real.log (S + jp x) ^ (1 / 2 : ℝ) := by
    intro x
    have hlog := good_log_ge_one S x hS
    have hpow := Real.rpow_le_rpow_of_exponent_le hlog hγα
    have hgood := hu.1 t ht x
    dsimp [S]
    exact hgood.trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  have hhigh :
      ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
        N ^ a * ‖u (t, x) - lowPass N (fun y ↦ u (t, y)) x‖ ≤
          A₀ * Real.log (S + jp x) ^ (1 / 2 : ℝ) := by
    intro N hN x
    have hgood := hu.2 N hN t ht x
    simpa [a, S] using hgood
  have hA₀nonneg : 0 ≤ A₀ := by linarith
  have hout := hbridge S hS A₀ hA₀nonneg (fun x ↦ u (t, x)) hslice hpoint hhigh x₀
  have hlognonneg : 0 ≤ Real.log (S + jp x₀) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (by linarith [good_log_ge_one S x₀ hS]) _
  have hC : C₀ * A₀ ≤ max 1 (C₀ * A₀) := le_max_right _ _
  calc
    holderNorm a (Set.Icc (x₀ - 1) (x₀ + 1)) (fun x ↦ u (t, x)) ≤
        ENNReal.ofReal (C₀ * A₀ * Real.log (S + jp x₀) ^ (1 / 2 : ℝ)) := by
          simpa [mul_assoc] using hout
    _ ≤ ENNReal.ofReal
        (max 1 (C₀ * A₀) * Real.log (T + R + jp x₀) ^ (1 / 2 : ℝ)) := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right hC
          simpa [S] using hlognonneg

theorem good_lowPass_diff_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ uL uM : C(ℝ × ℝ, ℂ), goodEvent p δ A₀ T R uL uM →
        ∀ t ∈ Set.Icc (-T) T, ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
          ‖lowPass N (fun y ↦ uL (t, y) - uM (t, y)) x‖ ≤
            C * Real.log (T + R + jp x) ^ (2 / (p + 3)) := by
  let γ := 2 / (p + 3)
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    have hpden : 0 < p + 3 := by linarith
    positivity
  obtain ⟨C₀, hC₀, hweighted⟩ := weightedSup_log_lowPass_le γ hγ
  refine ⟨max 1 (2 * C₀ * A₀), le_max_left _ _, ?_⟩
  intro T hT R hR uL uM hgood t ht N hN x
  let S := T + R
  let f := fun y : ℝ ↦ uL (t, y) - uM (t, y)
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hpoint : ∀ y, ‖f y‖ ≤ (2 * A₀) * Real.log (S + jp y) ^ γ := by
    intro y
    have hL := hgood.1.1 t ht y
    have hM := hgood.2.1 t ht y
    have hsub : ‖f y‖ ≤ ‖uL (t, y)‖ + ‖uM (t, y)‖ := norm_sub_le _ _
    have hsum := add_le_add hL hM
    dsimp [f, S]
    nlinarith [hsub, hsum]
  have hsource := weightedSup_log_le_of_pointwise γ S (2 * A₀) hS f hpoint
  have hlp := hweighted S hS N hN f
    ((good_slice_continuous uL t).aestronglyMeasurable.sub
      (good_slice_continuous uM t).aestronglyMeasurable)
  have hout : weightedSup (fun y ↦ Real.log (S + jp y) ^ (-γ))
      (lowPass N f) ≤ ENNReal.ofReal (C₀ * (2 * A₀)) := by
    calc
      weightedSup (fun y ↦ Real.log (S + jp y) ^ (-γ)) (lowPass N f) ≤
          ENNReal.ofReal C₀ *
            weightedSup (fun y ↦ Real.log (S + jp y) ^ (-γ)) f := hlp
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (2 * A₀) :=
        mul_le_mul_of_nonneg_left hsource zero_le
      _ = ENNReal.ofReal (C₀ * (2 * A₀)) := by
        rw [ENNReal.ofReal_mul hC₀.le]
  have hbound :=
    norm_le_of_weightedSup_log γ S (C₀ * (2 * A₀)) hS (by positivity)
      (lowPass N f) hout x
  have hcoef : C₀ * (2 * A₀) ≤ max 1 (2 * C₀ * A₀) := by
    calc
      C₀ * (2 * A₀) = 2 * C₀ * A₀ := by ring
      _ ≤ max 1 (2 * C₀ * A₀) := le_max_right _ _
  have hlognonneg : 0 ≤ Real.log (S + jp x) ^ γ :=
    Real.rpow_nonneg (by linarith [good_log_ge_one S x hS]) _
  calc
    ‖lowPass N f x‖ ≤ C₀ * (2 * A₀) * Real.log (S + jp x) ^ γ := by
      simpa [S, γ] using hbound
    _ ≤ max 1 (2 * C₀ * A₀) * Real.log (S + jp x) ^ γ :=
      mul_le_mul_of_nonneg_right hcoef hlognonneg
    _ = max 1 (2 * C₀ * A₀) * Real.log (T + R + jp x) ^ (2 / (p + 3)) := by
      simp [S, γ]

private theorem good_coefficient_holder_bound (p : ℝ) (hp : 3 ≤ p) (δ : ℝ)
    (hδ0 : 0 < δ) (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ uL uM : C(ℝ × ℝ, ℂ), goodEvent p δ A₀ T R uL uM →
        ∀ Q : ℂ → ℂ → ℂ, (Q = nlsQplus p ∨ Q = nlsQminus p) →
          ∀ t ∈ Set.Icc (-T) T, ∀ x₀ : ℝ,
            holderNorm (1 / 2 - δ) (Set.Icc (x₀ - 1) (x₀ + 1))
                (fun x ↦ Q (uL (t, x)) (uM (t, x))) ≤
              ENNReal.ofReal (C * Real.log (T + R + jp x₀) ^ ((p - 1) / 2)) := by
  let a := (1 / 2 : ℝ) - δ
  let κ := (1 / 2 : ℝ)
  let q := p - 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hq : 0 ≤ q := by dsimp [q]; linarith
  obtain ⟨Cₕ, hCₕ, hholder⟩ := good_holder_le p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cᵩ, hCᵩ, hcomp⟩ :=
    holderNorm_nlsQ_comp_le p hp a ha0.le ha1
  refine ⟨Cᵩ * (2 * Cₕ) ^ (p - 1), ?_, ?_⟩
  · have hCₕpos : 0 < Cₕ := lt_of_lt_of_le zero_lt_one hCₕ
    positivity
  · intro T hT R hR uL uM hgood Q hQ t ht x₀
    let I := Set.Icc (x₀ - 1) (x₀ + 1)
    let S := T + R
    let L := Real.log (S + jp x₀)
    let G := Cₕ * L ^ κ
    let f := fun x : ℝ ↦ uL (t, x)
    let g := fun x : ℝ ↦ uM (t, x)
    have hS : 10 ≤ S := by dsimp [S]; linarith
    have hL : 1 ≤ L := by dsimp [L, S]; exact good_log_ge_one _ _ hS
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hG : 0 ≤ G := by dsimp [G, κ]; positivity
    have hholderF : holderNorm a I f ≤ ENNReal.ofReal G := by
      simpa [a, I, f, G, κ, L, S] using hholder T hT R hR uL hgood.1 t ht x₀
    have hholderG : holderNorm a I g ≤ ENNReal.ofReal G := by
      simpa [a, I, g, G, κ, L, S] using hholder T hT R hR uM hgood.2 t ht x₀
    have hzeroF : holderNorm 0 I f ≤ ENNReal.ofReal G :=
      (holderNorm_mono_exponent (by norm_num) ha0.le I f).trans hholderF
    have hzeroG : holderNorm 0 I g ≤ ENNReal.ofReal G :=
      (holderNorm_mono_exponent (by norm_num) ha0.le I g).trans hholderG
    have hdouble : ENNReal.ofReal G + ENNReal.ofReal G = ENNReal.ofReal (2 * G) := by
      rw [← ENNReal.ofReal_add hG hG]
      congr 1
      ring
    have hsum0 : holderNorm 0 I f + holderNorm 0 I g ≤ ENNReal.ofReal (2 * G) :=
      (add_le_add hzeroF hzeroG).trans (le_of_eq hdouble)
    have hsumα : holderNorm a I f + holderNorm a I g ≤ ENNReal.ofReal (2 * G) :=
      (add_le_add hholderF hholderG).trans (le_of_eq hdouble)
    have hraw := hcomp Q hQ I f g
    have hraw' : holderNorm a I (fun x ↦ Q (f x) (g x)) ≤
        ENNReal.ofReal Cᵩ * (ENNReal.ofReal (2 * G)) ^ q * ENNReal.ofReal (2 * G) := by
      have hpow := ENNReal.rpow_le_rpow hsum0 hq
      have hsmall := mul_le_mul_of_nonneg_left hpow
        (zero_le : 0 ≤ ENNReal.ofReal Cᵩ)
      calc
        holderNorm a I (fun x ↦ Q (f x) (g x)) ≤
            ENNReal.ofReal Cᵩ * (holderNorm 0 I f + holderNorm 0 I g) ^ q *
              (holderNorm a I f + holderNorm a I g) := hraw
        _ = (ENNReal.ofReal Cᵩ *
              (holderNorm 0 I f + holderNorm 0 I g) ^ q) *
                (holderNorm a I f + holderNorm a I g) := by ring
        _ ≤ (ENNReal.ofReal Cᵩ *
              (ENNReal.ofReal (2 * G)) ^ q) *
                (holderNorm a I f + holderNorm a I g) :=
          mul_le_mul_of_nonneg_right hsmall
            (zero_le : 0 ≤ holderNorm a I f + holderNorm a I g)
        _ ≤ (ENNReal.ofReal Cᵩ * (ENNReal.ofReal (2 * G)) ^ q) *
              ENNReal.ofReal (2 * G) :=
          mul_le_mul_of_nonneg_left hsumα
            (zero_le : 0 ≤ ENNReal.ofReal Cᵩ * (ENNReal.ofReal (2 * G)) ^ q)
        _ = ENNReal.ofReal Cᵩ * (ENNReal.ofReal (2 * G)) ^ q *
              ENNReal.ofReal (2 * G) := by ring
    have hreal : Cᵩ * (2 * G) ^ q * (2 * G) =
        Cᵩ * (2 * Cₕ) ^ (p - 1) * L ^ ((p - 1) / 2) := by
      have hbase : 2 * G = (2 * Cₕ) * L ^ κ := by
        dsimp [G]
        ring
      have h2C : 0 < 2 * Cₕ := by
        have hCₕpos : 0 < Cₕ := lt_of_lt_of_le zero_lt_one hCₕ
        positivity
      have hAprod : (2 * Cₕ) ^ q * (2 * Cₕ) = (2 * Cₕ) ^ (q + 1) := by
        calc
          (2 * Cₕ) ^ q * (2 * Cₕ) = (2 * Cₕ) ^ q * (2 * Cₕ) ^ (1 : ℝ) := by
            congr 1
            exact (Real.rpow_one _).symm
          _ = (2 * Cₕ) ^ (q + 1) := (Real.rpow_add h2C q 1).symm
      have hLprod : (L ^ κ) ^ q * L ^ κ = L ^ (κ * q + κ) := by
        rw [← Real.rpow_mul (by linarith [hL]) κ q,
          ← Real.rpow_add hLpos (κ * q) κ]
      calc
        Cᵩ * (2 * G) ^ q * (2 * G) =
            Cᵩ * ((2 * Cₕ) * L ^ κ) ^ q * ((2 * Cₕ) * L ^ κ) := by rw [hbase]
        _ = Cᵩ * ((2 * Cₕ) ^ q * (L ^ κ) ^ q) * ((2 * Cₕ) * L ^ κ) := by
          rw [Real.mul_rpow (le_of_lt h2C)
            (Real.rpow_nonneg (by linarith [hL]) _)]
        _ = Cᵩ * (2 * Cₕ) ^ (q + 1) * L ^ (κ * q + κ) := by
          calc
            Cᵩ * ((2 * Cₕ) ^ q * (L ^ κ) ^ q) * ((2 * Cₕ) * L ^ κ) =
                Cᵩ * ((2 * Cₕ) ^ q * (2 * Cₕ)) * ((L ^ κ) ^ q * L ^ κ) := by ring
            _ = Cᵩ * (2 * Cₕ) ^ (q + 1) * L ^ (κ * q + κ) := by
              rw [hAprod, hLprod]
        _ = Cᵩ * (2 * Cₕ) ^ (p - 1) * L ^ ((p - 1) / 2) := by
          have hExp1 : q + 1 = p - 1 := by dsimp [q]; ring
          have hExp2 : κ * q + κ = (p - 1) / 2 := by dsimp [q, κ]; ring
          rw [hExp1, hExp2]
    have hconverted : ENNReal.ofReal Cᵩ * (ENNReal.ofReal (2 * G)) ^ q *
        ENNReal.ofReal (2 * G) =
          ENNReal.ofReal (Cᵩ * (2 * G) ^ q * (2 * G)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hq]
      rw [← ENNReal.ofReal_mul hCᵩ.le]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Cᵩ * (2 * G) ^ q)]
    have htarget : ENNReal.ofReal (Cᵩ * (2 * G) ^ q * (2 * G)) ≤
        ENNReal.ofReal (Cᵩ * (2 * Cₕ) ^ (p - 1) * L ^ ((p - 1) / 2)) := by
      rw [hreal]
    have hfinal : holderNorm a I (fun x ↦ Q (f x) (g x)) ≤
        ENNReal.ofReal (Cᵩ * (2 * Cₕ) ^ (p - 1) * L ^ ((p - 1) / 2)) :=
      hraw'.trans (hconverted.le.trans htarget)
    simpa [a, I, f, g, L, S] using hfinal

theorem good_highPass_diff_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ uL uM : C(ℝ × ℝ, ℂ), goodEvent p δ A₀ T R uL uM →
        ∀ t ∈ Set.Icc (-T) T, ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
          N ^ (1 / 2 - δ) * ‖(uL (t, x) - uM (t, x)) -
              lowPass N (fun y ↦ uL (t, y) - uM (t, y)) x‖ ≤
            C * Real.log (T + R + jp x) ^ (1 / 2 : ℝ) := by
  let a := (1 / 2 : ℝ) - δ
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  obtain ⟨Cₕ, hCₕ, hholder⟩ := good_holder_le p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cᵥ, hCᵥ, hbridge⟩ :=
    norm_sub_lowPass_le_of_holder a (1 / 2 : ℝ) ha0 ha1 (by norm_num)
  refine ⟨max 1 (Cᵥ * (2 * Cₕ)), le_max_left _ _, ?_⟩
  intro T hT R hR uL uM hgood t ht N hN x
  let S := T + R
  let f := fun y : ℝ ↦ uL (t, y)
  let g := fun y : ℝ ↦ uM (t, y)
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hfun : f - g = fun y ↦ uL (t, y) - uM (t, y) := by
    funext y
    rfl
  have hlocal : ∀ x₀ : ℝ,
      holderNorm a (Set.Icc (x₀ - 1) (x₀ + 1)) (f - g) ≤
        ENNReal.ofReal (2 * Cₕ * Real.log (S + jp x₀) ^ (1 / 2 : ℝ)) := by
    intro x₀
    let I := Set.Icc (x₀ - 1) (x₀ + 1)
    let L := Real.log (S + jp x₀)
    have hL : 1 ≤ L := by dsimp [L]; exact good_log_ge_one S x₀ hS
    have hG : 0 ≤ Cₕ * L ^ (1 / 2 : ℝ) := by positivity
    have hholderF : holderNorm a I f ≤
        ENNReal.ofReal (Cₕ * L ^ (1 / 2 : ℝ)) := by
      simpa [a, I, f, L, S] using hholder T hT R hR uL hgood.1 t ht x₀
    have hholderG : holderNorm a I g ≤
        ENNReal.ofReal (Cₕ * L ^ (1 / 2 : ℝ)) := by
      simpa [a, I, g, L, S] using hholder T hT R hR uM hgood.2 t ht x₀
    have hneg : holderNorm a I (fun y ↦ -g y) = holderNorm a I g := by
      unfold holderNorm
      have hhead (y : ℝ) : ‖-g y‖ₑ = ‖g y‖ₑ := by simp
      have hsemi (y z : ℝ) : ‖(-g y) - (-g z)‖ₑ = ‖g y - g z‖ₑ := by
        calc
          ‖(-g y) - (-g z)‖ₑ = ‖-(g y - g z)‖ₑ := by congr 1; ring
          _ = ‖g y - g z‖ₑ := by rw [enorm_neg]
      simp_rw [hhead, hsemi]
    have hadd : f - g = fun y ↦ f y + -g y := by
      funext y
      dsimp [f, g]
      ring
    have hdouble : ENNReal.ofReal (Cₕ * L ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal (Cₕ * L ^ (1 / 2 : ℝ)) =
          ENNReal.ofReal (2 * Cₕ * L ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_add hG hG]
      congr 1
      ring
    calc
      holderNorm a I (f - g) = holderNorm a I (fun y ↦ f y + -g y) := by
        exact congrArg (holderNorm a I) hadd
      _ = holderNorm a I (f + fun y ↦ -g y) := by rfl
      _ ≤ holderNorm a I f + holderNorm a I (fun y ↦ -g y) :=
        holderNorm_add_le a I f (fun y ↦ -g y)
      _ = holderNorm a I f + holderNorm a I g := by rw [hneg]
      _ ≤ ENNReal.ofReal (Cₕ * L ^ (1 / 2 : ℝ)) +
            ENNReal.ofReal (Cₕ * L ^ (1 / 2 : ℝ)) :=
        add_le_add hholderF hholderG
      _ = ENNReal.ofReal (2 * Cₕ * L ^ (1 / 2 : ℝ)) := hdouble
  have hfdiff : Continuous (f - g) :=
    (good_slice_continuous uL t).sub (good_slice_continuous uM t)
  have hbound := hbridge S hS (2 * Cₕ) (by positivity) (f - g) hfdiff hlocal N hN x
  have hbound' := hbound
  rw [hfun] at hbound'
  have hcoef : Cᵥ * (2 * Cₕ) ≤ max 1 (Cᵥ * (2 * Cₕ)) := le_max_right _ _
  have hL : 1 ≤ Real.log (S + jp x) := good_log_ge_one S x hS
  have hlognonneg : 0 ≤ Real.log (S + jp x) ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (by linarith [hL]) _
  calc
    N ^ a * ‖(uL (t, x) - uM (t, x)) -
        lowPass N (fun y ↦ uL (t, y) - uM (t, y)) x‖ ≤
        Cᵥ * (2 * Cₕ) * Real.log (S + jp x) ^ (1 / 2 : ℝ) := by
          simpa [a, f, g, mul_assoc] using hbound'
    _ ≤ max 1 (Cᵥ * (2 * Cₕ)) * Real.log (S + jp x) ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_right hcoef hlognonneg
    _ = max 1 (Cᵥ * (2 * Cₕ)) * Real.log (T + R + jp x) ^ (1 / 2 : ℝ) := by
      simp [S]

theorem good_lowPass_Q_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ uL uM : C(ℝ × ℝ, ℂ), goodEvent p δ A₀ T R uL uM →
        ∀ Q : ℂ → ℂ → ℂ, (Q = nlsQplus p ∨ Q = nlsQminus p) →
          ∀ t ∈ Set.Icc (-T) T, ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
            ‖lowPass N (fun y ↦ Q (uL (t, y)) (uM (t, y))) x‖ ≤
              C * Real.log (T + R + jp x) ^ (2 * (p - 1) / (p + 3)) := by
  let γ := 2 / (p + 3)
  let κ := 2 * (p - 1) / (p + 3)
  let r := p - 1
  let A := 2 * A₀
  let K := max ((p + 1) / 2) ((p - 1) / 2)
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    have hpbase : 0 ≤ (p - 1) / 2 := by linarith
    have hpnum : 0 ≤ 2 * (p - 1) := by nlinarith
    exact div_nonneg hpnum (by linarith)
  have hγ : 0 ≤ γ := by
    dsimp [γ]
    have hpden : 0 < p + 3 := by linarith
    positivity
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hK : 0 ≤ K := by
    dsimp [K]
    apply le_trans (by linarith : (0 : ℝ) ≤ (p - 1) / 2)
    exact le_max_right _ _
  obtain ⟨C₀, hC₀, hweighted⟩ := weightedSup_log_lowPass_le κ hκ
  let B := K * A ^ r
  have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg hK (Real.rpow_nonneg hA _)
  refine ⟨max 1 (C₀ * B), le_max_left _ _, ?_⟩
  intro T hT R hR uL uM hgood Q hQ t ht N hN x
  let S := T + R
  let f := fun y : ℝ ↦ Q (uL (t, y)) (uM (t, y))
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hpoint : ∀ y, ‖f y‖ ≤ B * Real.log (S + jp y) ^ κ := by
    intro y
    let L := Real.log (S + jp y)
    have hL : 1 ≤ L := by dsimp [L]; exact good_log_ge_one S y hS
    have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
    have hnormL := hgood.1.1 t ht y
    have hnormM := hgood.2.1 t ht y
    have hnormsum : ‖uL (t, y)‖ + ‖uM (t, y)‖ ≤ A * L ^ γ := by
      dsimp [A, L, S, γ]
      nlinarith [hnormL, hnormM]
    have hpow : (A * L ^ γ) ^ r = A ^ r * L ^ κ := by
      calc
        (A * L ^ γ) ^ r = A ^ r * (L ^ γ) ^ r :=
          Real.mul_rpow hA (Real.rpow_nonneg (by linarith [hL]) _)
        _ = A ^ r * L ^ (γ * r) := by
          rw [← Real.rpow_mul (by linarith [hL]) γ r]
        _ = A ^ r * L ^ κ := by congr 2; dsimp [γ, r, κ]; ring
    have hqnorm : ‖Q (uL (t, y)) (uM (t, y))‖ ≤ K *
        (‖uL (t, y)‖ + ‖uM (t, y)‖) ^ r := by
      rcases hQ with hQ | hQ
      · rw [hQ]
        calc
          ‖nlsQplus p (uL (t, y)) (uM (t, y))‖ ≤
              (p + 1) / 2 * (‖uL (t, y)‖ + ‖uM (t, y)‖) ^ r := by
                simpa [r] using norm_nlsQplus_le p hp _ _
          _ ≤ K * (‖uL (t, y)‖ + ‖uM (t, y)‖) ^ r := by
            exact mul_le_mul_of_nonneg_right (le_max_left _ _)
              (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
      · rw [hQ]
        calc
          ‖nlsQminus p (uL (t, y)) (uM (t, y))‖ ≤
              (p - 1) / 2 * (‖uL (t, y)‖ + ‖uM (t, y)‖) ^ r := by
                simpa [r] using norm_nlsQminus_le p hp _ _
          _ ≤ K * (‖uL (t, y)‖ + ‖uM (t, y)‖) ^ r := by
            exact mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _)
    calc
      ‖f y‖ ≤ K * (‖uL (t, y)‖ + ‖uM (t, y)‖) ^ r := by simpa [f] using hqnorm
      _ ≤ K * (A * L ^ γ) ^ r := by
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (add_nonneg (norm_nonneg _) (norm_nonneg _)) hnormsum hr) hK
      _ = B * L ^ κ := by dsimp [B]; rw [hpow]; ring
      _ = B * Real.log (S + jp y) ^ κ := by rfl
  have hsource := weightedSup_log_le_of_pointwise κ S B hS f hpoint
  have hcont : Continuous f := by
    rcases hQ with hQ | hQ
    · subst Q
      have h := (continuous_nlsQplus p hp).comp
        ((good_slice_continuous uL t).prodMk (good_slice_continuous uM t))
      exact h
    · subst Q
      have h := (continuous_nlsQminus p hp).comp
        ((good_slice_continuous uL t).prodMk (good_slice_continuous uM t))
      exact h
  have hlow := hweighted S hS N hN f hcont.aestronglyMeasurable
  have hlow' : weightedSup (fun y ↦ Real.log (S + jp y) ^ (-κ)) (lowPass N f) ≤
      ENNReal.ofReal (C₀ * B) := by
    calc
      weightedSup (fun y ↦ Real.log (S + jp y) ^ (-κ)) (lowPass N f) ≤
          ENNReal.ofReal C₀ *
            weightedSup (fun y ↦ Real.log (S + jp y) ^ (-κ)) f := hlow
      _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal B :=
        mul_le_mul_of_nonneg_left hsource zero_le
      _ = ENNReal.ofReal (C₀ * B) := by rw [ENNReal.ofReal_mul hC₀.le]
  have hbound := norm_le_of_weightedSup_log κ S (C₀ * B) hS (mul_nonneg hC₀.le hB)
    (lowPass N f) hlow' x
  have hcoef : C₀ * B ≤ max 1 (C₀ * B) := le_max_right _ _
  have hlognonneg : 0 ≤ Real.log (S + jp x) ^ κ := by
    exact Real.rpow_nonneg (by linarith [good_log_ge_one S x hS]) _
  calc
    ‖lowPass N f x‖ ≤ C₀ * B * Real.log (S + jp x) ^ κ := hbound
    _ ≤ max 1 (C₀ * B) * Real.log (S + jp x) ^ κ :=
      mul_le_mul_of_nonneg_right hcoef hlognonneg
    _ = max 1 (C₀ * B) * Real.log (T + R + jp x) ^ (2 * (p - 1) / (p + 3)) := by
      simp [S, κ]

theorem good_highPass_Q_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ uL uM : C(ℝ × ℝ, ℂ), goodEvent p δ A₀ T R uL uM →
        ∀ Q : ℂ → ℂ → ℂ, (Q = nlsQplus p ∨ Q = nlsQminus p) →
          ∀ t ∈ Set.Icc (-T) T, ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
            N ^ (1 / 2 - δ) *
                ‖Q (uL (t, x)) (uM (t, x)) -
                  lowPass N (fun y ↦ Q (uL (t, y)) (uM (t, y))) x‖ ≤
              C * Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
  let a := (1 / 2 : ℝ) - δ
  let κ := (p - 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith
  obtain ⟨Cq, hCq, hholder⟩ := good_coefficient_holder_bound p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cv, hCv, hbridge⟩ :=
    norm_sub_lowPass_le_of_holder a κ ha0 ha1 hκ
  refine ⟨max 1 (Cv * Cq), le_max_left _ _, ?_⟩
  intro T hT R hR uL uM hgood Q hQ t ht N hN x
  let S := T + R
  let f := fun y : ℝ ↦ Q (uL (t, y)) (uM (t, y))
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hcont : Continuous f := by
    rcases hQ with hQ | hQ
    · subst Q
      have h := (continuous_nlsQplus p hp).comp
        ((good_slice_continuous uL t).prodMk (good_slice_continuous uM t))
      exact h
    · subst Q
      have h := (continuous_nlsQminus p hp).comp
        ((good_slice_continuous uL t).prodMk (good_slice_continuous uM t))
      exact h
  have hlocal : ∀ x₀ : ℝ,
      holderNorm a (Set.Icc (x₀ - 1) (x₀ + 1)) f ≤
        ENNReal.ofReal (Cq * Real.log (S + jp x₀) ^ κ) := by
    intro x₀
    simpa [a, f, S, κ] using hholder T hT R hR uL uM hgood Q hQ t ht x₀
  have hbound := hbridge S hS Cq (by linarith [hCq]) f hcont hlocal N hN x
  have hcoef : Cv * Cq ≤ max 1 (Cv * Cq) := le_max_right _ _
  have hlognonneg : 0 ≤ Real.log (S + jp x) ^ κ :=
    Real.rpow_nonneg (by linarith [good_log_ge_one S x hS]) _
  calc
    N ^ a * ‖f x - lowPass N f x‖ ≤ Cv * Cq * Real.log (S + jp x) ^ κ := by
      simpa [a, f] using hbound
    _ ≤ max 1 (Cv * Cq) * Real.log (S + jp x) ^ κ :=
      mul_le_mul_of_nonneg_right hcoef hlognonneg
    _ = max 1 (Cv * Cq) * Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
      simp [S, κ]

theorem good_lowPassD_Q_le (p : ℝ) (hp : 3 ≤ p) (δ : ℝ) (hδ0 : 0 < δ)
    (hδ : δ < 1 / 4) (A₀ : ℝ) (hA₀ : 1 ≤ A₀) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 1 ≤ T → ∀ R : ℝ, 10 ≤ R →
      ∀ uL uM : C(ℝ × ℝ, ℂ), goodEvent p δ A₀ T R uL uM →
        ∀ Q : ℂ → ℂ → ℂ, (Q = nlsQplus p ∨ Q = nlsQminus p) →
          ∀ t ∈ Set.Icc (-T) T, ∀ N : ℝ, 1 ≤ N → ∀ x : ℝ,
            N ^ (-(1 / 2 : ℝ) - δ) *
                ‖lowPassD 1 N (fun y ↦ Q (uL (t, y)) (uM (t, y))) x‖ ≤
              C * Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
  let a := (1 / 2 : ℝ) - δ
  let κ := (p - 1) / 2
  have ha0 : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith
  obtain ⟨Cq, hCq, hholder⟩ := good_coefficient_holder_bound p hp δ hδ0 hδ A₀ hA₀
  obtain ⟨Cd, hCd, hbridge⟩ :=
    norm_lowPassD_one_le_of_holder a κ ha0 ha1 hκ
  refine ⟨max 1 (Cd * Cq), le_max_left _ _, ?_⟩
  intro T hT R hR uL uM hgood Q hQ t ht N hN x
  let S := T + R
  let f := fun y : ℝ ↦ Q (uL (t, y)) (uM (t, y))
  have hS : 10 ≤ S := by dsimp [S]; linarith
  have hcont : Continuous f := by
    rcases hQ with hQ | hQ
    · subst Q
      have h := (continuous_nlsQplus p hp).comp
        ((good_slice_continuous uL t).prodMk (good_slice_continuous uM t))
      exact h
    · subst Q
      have h := (continuous_nlsQminus p hp).comp
        ((good_slice_continuous uL t).prodMk (good_slice_continuous uM t))
      exact h
  have hlocal : ∀ x₀ : ℝ,
      holderNorm a (Set.Icc (x₀ - 1) (x₀ + 1)) f ≤
        ENNReal.ofReal (Cq * Real.log (S + jp x₀) ^ κ) := by
    intro x₀
    simpa [a, f, S, κ] using hholder T hT R hR uL uM hgood Q hQ t ht x₀
  have hbound := hbridge S hS Cq (by linarith [hCq]) f hcont hlocal N hN x
  have hcoef : Cd * Cq ≤ max 1 (Cd * Cq) := le_max_right _ _
  have hlognonneg : 0 ≤ Real.log (S + jp x) ^ κ :=
    Real.rpow_nonneg (by linarith [good_log_ge_one S x hS]) _
  have hexponent : a - 1 = -(1 / 2 : ℝ) - δ := by
    dsimp [a]
    ring
  calc
    N ^ (-(1 / 2 : ℝ) - δ) * ‖lowPassD 1 N f x‖ ≤
        Cd * Cq * Real.log (S + jp x) ^ κ := by
      simpa [hexponent] using hbound
    _ ≤ max 1 (Cd * Cq) * Real.log (S + jp x) ^ κ :=
      mul_le_mul_of_nonneg_right hcoef hlognonneg
    _ = max 1 (Cd * Cq) * Real.log (T + R + jp x) ^ ((p - 1) / 2) := by
      simp [S, κ]

end InfiniteVolume

end
end
