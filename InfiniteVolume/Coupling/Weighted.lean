module

public import InfiniteVolume.Probability.Coupling
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-!
# The weighted norm `CE^θ` and the Wasserstein distance

Measurability, lower semicontinuity and the elementary inequalities of `ceNorm` (tex
(eq-def-CE), L946–949), the unit-interval estimate, and the infimum characterizations and the
triangle-type bound of `wassersteinCE` (tex (eq-def-Wasserstein), L1036–1039).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Coupling

/-- `‖f‖_{CE^θ} = sup_x e^{-θ|x|}|f(x)|` (tex (eq-def-CE), L946–949), `[0, ∞]`-valued and defined
for every function (the space `CE^θ` itself is not formalized; Deviation 13 in
`docs/ERRATA-AND-DEVIATIONS.md`). -/
def ceNorm {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f : ℝ → E) : ℝ≥0∞ :=
  ⨆ x, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))

/-- The Wasserstein distance of (eq-def-Wasserstein), L1036–1039: the infimum over couplings on
`C(ℝ, ℂ)²` of the expected `CE^θ`-distance (Deviation 13; `[0, ∞]`-valued). -/
def wassersteinCE (θ : ℝ) (μ ν : Measure C(ℝ, ℂ)) : ℝ≥0∞ :=
  ⨅ (γ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ))) (_ : IsCoupling μ ν γ), ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ

theorem measurable_ceNorm (θ : ℝ) : Measurable fun f : C(ℝ, ℂ) ↦ ceNorm θ ⇑f := by
  unfold ceNorm
  have hm : Measurable (⨆ x : ℝ, fun f : C(ℝ, ℂ) ↦
      ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) := by
    apply measurable_iSup_of_lowerSemicontinuous
    · intro x
      exact (ENNReal.continuous_mul_const (by simp)).comp
        ((continuous_eval_const x).enorm) |>.measurable
    · intro f
      have hr : Continuous fun y : ℝ ↦ ‖f y‖ * Real.exp (-θ * |y|) :=
        (continuous_norm.comp f.continuous).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
      have heq : (fun y : ℝ ↦ ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|))) =
          fun y ↦ ENNReal.ofReal (‖f y‖ * Real.exp (-θ * |y|)) := by
        funext y
        rw [← ofReal_norm (f y), ← ENNReal.ofReal_mul (norm_nonneg (f y))]
      have hc : Continuous fun y : ℝ ↦
          ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|)) := by
        rw [heq]
        exact ENNReal.continuous_ofReal.comp hr
      exact hc.lowerSemicontinuous
  have hfun : (fun f : C(ℝ, ℂ) ↦
      ⨆ x : ℝ, ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) =
        ⨆ x : ℝ, fun f : C(ℝ, ℂ) ↦
          ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) := by
    funext f
    simp only [iSup_apply]
  rw [hfun]
  exact hm

theorem measurable_ceNorm_sub (θ : ℝ) :
    Measurable fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦ ceNorm θ (⇑q.1 - ⇑q.2) := by
  unfold ceNorm
  have hm : Measurable (⨆ x : ℝ, fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦
      ‖q.1 x - q.2 x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) := by
    apply measurable_iSup_of_lowerSemicontinuous
    · intro x
      have heval₁ : Measurable fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦ q.1 x :=
        (continuous_eval_const x).measurable.comp measurable_fst
      have heval₂ : Measurable fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦ q.2 x :=
        (continuous_eval_const x).measurable.comp measurable_snd
      have hnorm : Measurable fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦ ‖q.1 x - q.2 x‖ₑ :=
        (continuous_enorm.measurable.comp (heval₁.sub heval₂))
      exact (ENNReal.continuous_mul_const (by simp)).measurable.comp hnorm
    · intro q
      have hdiff : Continuous fun x : ℝ ↦ q.1 x - q.2 x :=
        q.1.continuous.sub q.2.continuous
      have hr : Continuous fun x : ℝ ↦ ‖q.1 x - q.2 x‖ * Real.exp (-θ * |x|) :=
        (continuous_norm.comp hdiff).mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
      have heq : (fun x : ℝ ↦ ‖q.1 x - q.2 x‖ₑ *
          ENNReal.ofReal (Real.exp (-θ * |x|))) =
          fun x ↦ ENNReal.ofReal (‖q.1 x - q.2 x‖ * Real.exp (-θ * |x|)) := by
        funext x
        rw [← ofReal_norm (q.1 x - q.2 x),
          ← ENNReal.ofReal_mul (norm_nonneg (q.1 x - q.2 x))]
      have hc : Continuous fun x : ℝ ↦
          ‖q.1 x - q.2 x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) := by
        rw [heq]
        exact ENNReal.continuous_ofReal.comp hr
      exact hc.lowerSemicontinuous
  have hfun : (fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦
      ⨆ x : ℝ, ‖(⇑q.1 - ⇑q.2) x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) =
        ⨆ x : ℝ, fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦
          ‖q.1 x - q.2 x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) := by
    funext q
    simp only [iSup_apply]
    apply iSup_congr
    intro x
    rfl
  rw [hfun]
  exact hm

/-- The weighted norm controls the local sup norm: `sup_{[-R,R]}|f| ≤ e^{θR}‖f‖_{CE^θ}`. -/
theorem iSup_Icc_le_ceNorm {E : Type*} [NormedAddCommGroup E] (θ R : ℝ) (hθ : 0 ≤ θ)
    (f : ℝ → E) :
    ⨆ x ∈ Set.Icc (-R) R, ‖f x‖ₑ ≤
      ENNReal.ofReal (Real.exp (θ * R)) * ceNorm θ f := by
  apply iSup_le
  intro x
  apply iSup_le
  intro hx
  have hax : |x| ≤ R := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hw : 1 ≤ ENNReal.ofReal (Real.exp (θ * R)) *
      ENNReal.ofReal (Real.exp (-θ * |x|)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
      ← Real.exp_add]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.exp_zero]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hθ (sub_nonneg.mpr hax)]
  have hnorm : ‖f x‖ₑ ≤ ENNReal.ofReal (Real.exp (θ * R)) *
      (‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) := by
    calc
      ‖f x‖ₑ = 1 * ‖f x‖ₑ := by simp
      _ ≤ (ENNReal.ofReal (Real.exp (θ * R)) *
          ENNReal.ofReal (Real.exp (-θ * |x|))) * ‖f x‖ₑ := by gcongr
      _ = _ := by ac_rfl
  calc
    ‖f x‖ₑ ≤ ENNReal.ofReal (Real.exp (θ * R)) *
        (‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) := hnorm
    _ ≤ ENNReal.ofReal (Real.exp (θ * R)) * ceNorm θ f := by
      gcongr
      exact le_iSup (fun y ↦ ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|))) x

theorem ceNorm_le_iSup {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (hθ : 0 ≤ θ)
    (f : ℝ → E) :
    ceNorm θ f ≤ ⨆ x, ‖f x‖ₑ := by
  unfold ceNorm
  apply iSup_le
  intro x
  have hw : ENNReal.ofReal (Real.exp (-θ * |x|)) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hθ) (abs_nonneg x)
  exact (mul_le_of_le_one_right (by positivity) hw).trans (le_iSup (fun y ↦ ‖f y‖ₑ) x)

theorem ceNorm_add_le {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (f g : ℝ → E) :
    ceNorm θ (f + g) ≤ ceNorm θ f + ceNorm θ g := by
  unfold ceNorm
  apply iSup_le
  intro x
  calc
    ‖f x + g x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) ≤
        (‖f x‖ₑ + ‖g x‖ₑ) * ENNReal.ofReal (Real.exp (-θ * |x|)) := by
      exact mul_le_mul_of_nonneg_right (enorm_add_le (f x) (g x)) (by positivity)
    _ = ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) +
        ‖g x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) := by rw [add_mul]
    _ ≤ (⨆ y, ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|))) +
        ⨆ y, ‖g y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|)) := by
      exact add_le_add (le_iSup (fun y ↦ ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|))) x)
        (le_iSup (fun y ↦ ‖g y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|))) x)

/-- `‖|φ|²‖_{CE^{2θ}} = ‖φ‖_{CE^θ}²` (tex L1115). -/
theorem ceNorm_norm_sq (θ : ℝ) (f : ℝ → ℂ) :
    ceNorm (2 * θ) (fun x ↦ ‖f x‖ ^ 2) = ceNorm θ f ^ 2 := by
  unfold ceNorm
  rw [ENNReal.iSup_pow]
  apply iSup_congr
  intro x
  have hn : ‖‖f x‖ ^ 2‖ₑ = ‖f x‖ₑ ^ 2 := by
    rw [← ofReal_norm (‖f x‖ ^ 2), Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg (f x)),
      ofReal_norm]
  have hw : ENNReal.ofReal (Real.exp (-(2 * θ) * |x|)) =
      ENNReal.ofReal (Real.exp (-θ * |x|)) ^ 2 := by
    have he : Real.exp (-(2 * θ) * |x|) =
        Real.exp (-θ * |x|) * Real.exp (-θ * |x|) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he, ENNReal.ofReal_mul (Real.exp_nonneg _), pow_two]
  rw [hn, hw]
  rw [← mul_pow]

/-- Powers: `‖f^p‖_{CE^θ} = ‖f‖_{CE^{θ/p}}^p` for `f ≥ 0`, `p > 0` (the bound `A^pB`,
tex L1187). -/
theorem ceNorm_rpow (θ p : ℝ) (hp : 0 < p) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ceNorm θ (fun x ↦ f x ^ p) = ceNorm (θ / p) f ^ p := by
  unfold ceNorm
  rw [ENNReal.iSup_rpow_of_pos hp]
  apply iSup_congr
  intro x
  have hbase : ‖f x ^ p‖ₑ = ‖f x‖ₑ ^ p := by
    calc
      ‖f x ^ p‖ₑ = ENNReal.ofReal (f x ^ p) := by
        rw [← ofReal_norm, Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (hf x) p)]
      _ = ENNReal.ofReal (f x) ^ p :=
        (ENNReal.ofReal_rpow_of_nonneg (hf x) hp.le).symm
      _ = ‖f x‖ₑ ^ p := by
        rw [← ofReal_norm (f x), Real.norm_eq_abs, abs_of_nonneg (hf x)]
  have hweight : ENNReal.ofReal (Real.exp (-θ * |x|)) =
      ENNReal.ofReal (Real.exp (-(θ / p) * |x|)) ^ p := by
    have he : Real.exp (-θ * |x|) = (Real.exp (-(θ / p) * |x|)) ^ p := by
      rw [← Real.exp_mul]
      congr 1
      field_simp
    rw [he, ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg _) hp.le]
  rw [hbase, hweight, ENNReal.mul_rpow_of_nonneg _ _ hp.le]

/-- Measurability of the window suprema `ψ ↦ sup_K |ψ|` on `C(ℝ × ℝ, ℂ)`, `K` compact. -/
theorem measurable_iSup_enorm (K : Set (ℝ × ℝ)) (hK : IsCompact K) :
    Measurable fun ψ : C(ℝ × ℝ, ℂ) ↦ ⨆ q ∈ K, ‖ψ q‖ₑ := by
  have _ := hK
  have hm : Measurable (⨆ q : K, fun ψ : C(ℝ × ℝ, ℂ) ↦ ‖ψ q‖ₑ) := by
    apply measurable_iSup_of_lowerSemicontinuous
    · intro q
      exact (continuous_enorm.measurable.comp (continuous_eval_const q.1).measurable)
    · intro ψ
      exact (continuous_enorm.comp (ψ.continuous.comp continuous_subtype_val)).lowerSemicontinuous
  have hfun : (fun ψ : C(ℝ × ℝ, ℂ) ↦ ⨆ q ∈ K, ‖ψ q‖ₑ) =
      (⨆ q : K, fun ψ : C(ℝ × ℝ, ℂ) ↦ ‖ψ q‖ₑ) := by
    funext ψ
    simp only [iSup_apply, ← iSup_subtype'']
  rw [hfun]
  exact hm

/-- Measurability of `ψ ↦ sup_{t ∈ [0,T]} ‖ψ(t, ·)‖_{CE^θ}` on `C(ℝ × ℝ, ℂ)`. -/
theorem measurable_iSup_ceNorm_slice (θ T : ℝ) :
    Measurable fun ψ : C(ℝ × ℝ, ℂ) ↦ ⨆ t ∈ Set.Icc 0 T,
      ceNorm θ (fun x ↦ ψ (t, x)) := by
  have hslice (t : ℝ) : Measurable fun ψ : C(ℝ × ℝ, ℂ) ↦
      ceNorm θ (fun x ↦ ψ (t, x)) := by
    have hm : Measurable (⨆ x : ℝ, fun ψ : C(ℝ × ℝ, ℂ) ↦
        ‖ψ (t, x)‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) := by
      apply measurable_iSup_of_lowerSemicontinuous
      · intro x
        have heval : Measurable fun ψ : C(ℝ × ℝ, ℂ) ↦ ψ (t, x) :=
          (continuous_eval_const (t, x)).measurable
        exact (ENNReal.continuous_mul_const (by simp)).measurable.comp
          (continuous_enorm.measurable.comp heval)
      · intro ψ
        have hcont : Continuous fun x : ℝ ↦
            ‖ψ (t, x)‖ * Real.exp (-θ * |x|) := by
          have hψ : Continuous fun x : ℝ ↦ ψ (t, x) :=
            ψ.continuous.comp (continuous_const.prodMk continuous_id)
          exact (continuous_norm.comp hψ).mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_abs))
        have heq : (fun x : ℝ ↦ ‖ψ (t, x)‖ₑ *
            ENNReal.ofReal (Real.exp (-θ * |x|))) =
            fun x ↦ ENNReal.ofReal (‖ψ (t, x)‖ * Real.exp (-θ * |x|)) := by
          funext x
          rw [← ofReal_norm (ψ (t, x)), ← ENNReal.ofReal_mul (norm_nonneg (ψ (t, x)))]
        have hc : Continuous fun x : ℝ ↦ ‖ψ (t, x)‖ₑ *
            ENNReal.ofReal (Real.exp (-θ * |x|)) := by
          rw [heq]
          exact ENNReal.continuous_ofReal.comp hcont
        exact hc.lowerSemicontinuous
    have hfun : (fun ψ : C(ℝ × ℝ, ℂ) ↦ ceNorm θ (fun x ↦ ψ (t, x))) =
        (⨆ x : ℝ, fun ψ : C(ℝ × ℝ, ℂ) ↦
          ‖ψ (t, x)‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) := by
      funext ψ
      simp only [ceNorm, iSup_apply]
    rw [hfun]
    exact hm
  have hm : Measurable (⨆ t : Set.Icc 0 T, fun ψ : C(ℝ × ℝ, ℂ) ↦
      ceNorm θ (fun x ↦ ψ (t.1, x))) := by
    apply measurable_iSup_of_lowerSemicontinuous
    · intro t
      exact hslice t.1
    · intro ψ
      have hcont (x : ℝ) : Continuous fun t : Set.Icc 0 T ↦
          ‖ψ (t.1, x)‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) := by
        exact (ENNReal.continuous_mul_const (by simp)).comp
          (continuous_enorm.comp
            (ψ.continuous.comp (continuous_subtype_val.prodMk continuous_const)))
      apply lowerSemicontinuous_iSup
      intro x
      exact (hcont x).lowerSemicontinuous
  have hfun : (fun ψ : C(ℝ × ℝ, ℂ) ↦ ⨆ t ∈ Set.Icc 0 T,
      ceNorm θ (fun x ↦ ψ (t, x))) =
      (⨆ t : Set.Icc 0 T, fun ψ : C(ℝ × ℝ, ℂ) ↦
        ceNorm θ (fun x ↦ ψ (t.1, x))) := by
    funext ψ
    simp only [iSup_apply, ← iSup_subtype'']
  rw [hfun]
  exact hm

/-- Weighted products: `‖fg‖_{CE^{θ₁+θ₂}} ≤ ‖f‖_{CE^{θ₁}}‖g‖_{CE^{θ₂}}`
(tex L1187–1189). -/
theorem ceNorm_mul_le (θ₁ θ₂ : ℝ) (f g : ℝ → ℝ) :
    ceNorm (θ₁ + θ₂) (f * g) ≤ ceNorm θ₁ f * ceNorm θ₂ g := by
  unfold ceNorm
  apply iSup_le
  intro x
  let w₁ := ENNReal.ofReal (Real.exp (-θ₁ * |x|))
  let w₂ := ENNReal.ofReal (Real.exp (-θ₂ * |x|))
  have hw : ENNReal.ofReal (Real.exp (-(θ₁ + θ₂) * |x|)) = w₁ * w₂ := by
    dsimp [w₁, w₂]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 1
    ring_nf
  change ‖f x * g x‖ₑ * ENNReal.ofReal (Real.exp (-(θ₁ + θ₂) * |x|)) ≤ _
  rw [enorm_mul, hw]
  calc
    ‖f x‖ₑ * ‖g x‖ₑ * (w₁ * w₂) =
        (‖f x‖ₑ * w₁) * (‖g x‖ₑ * w₂) := by ac_rfl
    _ ≤
        (⨆ y, ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ₁ * |y|))) *
          ⨆ y, ‖g y‖ₑ * ENNReal.ofReal (Real.exp (-θ₂ * |y|)) := by
      apply mul_le_mul
      · exact le_iSup (fun y ↦ ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ₁ * |y|))) x
      · exact le_iSup (fun y ↦ ‖g y‖ₑ * ENNReal.ofReal (Real.exp (-θ₂ * |y|))) x
      · positivity
      · positivity

/-- Unit-interval decomposition: `‖f‖_{CE^θ} ≤ e^θ ∑_j e^{-θ|j|} sup_{[j,j+1]}|f|` (tex
L1056). -/
theorem ceNorm_le_tsum_unit {E : Type*} [NormedAddCommGroup E] (θ : ℝ) (hθ : 0 ≤ θ)
    (f : ℝ → E) :
    ceNorm θ f ≤ ENNReal.ofReal (Real.exp θ) *
      ∑' j : ℤ, ENNReal.ofReal (Real.exp (-θ * |(j : ℝ)|)) *
        ⨆ x ∈ Set.Icc (j : ℝ) (j + 1), ‖f x‖ₑ := by
  apply iSup_le
  intro x
  let j : ℤ := Int.floor x
  have hjle : (j : ℝ) ≤ x := by exact Int.floor_le x
  have hxle : x ≤ (j : ℝ) + 1 := by exact (Int.lt_floor_add_one x).le
  have hxj : x ∈ Set.Icc (j : ℝ) (j + 1) := ⟨hjle, hxle⟩
  have hdist : |x - (j : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hnormdist : |(|x| - |(j : ℝ)|)| ≤ 1 := by
    calc
      |(|x| - |(j : ℝ)|)| = ‖|x| - |(j : ℝ)|‖ := by rw [Real.norm_eq_abs]
      _ ≤ ‖x - (j : ℝ)‖ := norm_abs_sub_abs x (j : ℝ)
      _ = |x - (j : ℝ)| := Real.norm_eq_abs _
      _ ≤ 1 := hdist
  have hgap : |(j : ℝ)| - |x| ≤ 1 := by
    have hh := (abs_le.mp hnormdist).1
    linarith
  have hweight : ENNReal.ofReal (Real.exp (-θ * |x|)) ≤
      ENNReal.ofReal (Real.exp θ) * ENNReal.ofReal (Real.exp (-θ * |(j : ℝ)|)) := by
    calc
      ENNReal.ofReal (Real.exp (-θ * |x|)) ≤
          ENNReal.ofReal (Real.exp (θ + (-θ * |(j : ℝ)|))) := by
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hθ (show 0 ≤ 1 - |(j : ℝ)| + |x| by linarith)]
      _ = ENNReal.ofReal (Real.exp θ) *
          ENNReal.ofReal (Real.exp (-θ * |(j : ℝ)|)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  have hsup : ‖f x‖ₑ ≤ ⨆ y ∈ Set.Icc (j : ℝ) (j + 1), ‖f y‖ₑ := by
    exact le_iSup₂_of_le x hxj le_rfl
  calc
    ‖f x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) ≤
        ‖f x‖ₑ * (ENNReal.ofReal (Real.exp θ) *
          ENNReal.ofReal (Real.exp (-θ * |(j : ℝ)|))) :=
      mul_le_mul_of_nonneg_left hweight (by positivity)
    _ = ENNReal.ofReal (Real.exp θ) *
        (ENNReal.ofReal (Real.exp (-θ * |(j : ℝ)|)) * ‖f x‖ₑ) := by ac_rfl
    _ ≤ ENNReal.ofReal (Real.exp θ) *
        (ENNReal.ofReal (Real.exp (-θ * |(j : ℝ)|)) *
          ⨆ y ∈ Set.Icc (j : ℝ) (j + 1), ‖f y‖ₑ) := by
      gcongr
    _ ≤ ENNReal.ofReal (Real.exp θ) *
        ∑' k : ℤ, ENNReal.ofReal (Real.exp (-θ * |(k : ℝ)|)) *
          ⨆ y ∈ Set.Icc (k : ℝ) (k + 1), ‖f y‖ₑ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_tsum (fun k : ℤ ↦ ENNReal.ofReal (Real.exp (-θ * |(k : ℝ)|)) *
        ⨆ y ∈ Set.Icc (k : ℝ) (k + 1), ‖f y‖ₑ) j

/-- Lower semicontinuity of `ceNorm` under pointwise convergence. -/
theorem ceNorm_le_liminf {E : Type*} [NormedAddCommGroup E] (θ : ℝ)
    (f : ℕ → ℝ → E) (g : ℝ → E)
    (h : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    ceNorm θ g ≤ liminf (fun n ↦ ceNorm θ (f n)) atTop := by
  have hpoint (x : ℝ) : Tendsto
      (fun n ↦ ‖f n x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) atTop
      (𝓝 (‖g x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)))) := by
    have hnorm : Tendsto (fun n ↦ ‖f n x‖ₑ) atTop (𝓝 ‖g x‖ₑ) :=
      (continuous_enorm.tendsto (g x)).comp (h x)
    exact (ENNReal.continuous_mul_const (by simp)).tendsto _ |>.comp hnorm
  have hle : (⨆ x, liminf
      (fun n ↦ ‖f n x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) atTop) ≤
      liminf (fun n ↦ ⨆ x, ‖f n x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) atTop :=
    iSup_liminf_le_liminf_iSup
  unfold ceNorm
  calc
    (⨆ x, ‖g x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) =
        ⨆ x, liminf
          (fun n ↦ ‖f n x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) atTop := by
      congr 1
      funext x
      exact (hpoint x).liminf_eq.symm
    _ ≤ liminf (fun n ↦ ⨆ x,
        ‖f n x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|))) atTop := hle

theorem wassersteinCE_le_lintegral (θ : ℝ) (μ ν : Measure C(ℝ, ℂ))
    (γ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ))) (hγ : IsCoupling μ ν γ) :
    wassersteinCE θ μ ν ≤ ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ := by
  unfold wassersteinCE
  exact (iInf_le _ γ).trans (iInf_le _ hγ)

/-- Near-optimal couplings, by the infimum property (Mathlib `iInf_lt_iff`): below any
`r > W` there is a coupling of cost `< r`. -/
theorem exists_coupling_lt_of_wassersteinCE_lt (θ : ℝ) (μ ν : Measure C(ℝ, ℂ))
    (r : ℝ≥0∞) (h : wassersteinCE θ μ ν < r) :
    ∃ γ, IsCoupling μ ν γ ∧ ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ < r := by
  simpa only [wassersteinCE, iInf_lt_iff, exists_prop] using h

/-- The product coupling bounds `W` by the first moments. -/
theorem wassersteinCE_le_add (θ : ℝ) (μ ν : Measure C(ℝ, ℂ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    wassersteinCE θ μ ν ≤
      ∫⁻ φ, ceNorm θ ⇑φ ∂μ + ∫⁻ φ, ceNorm θ ⇑φ ∂ν := by
  have hcouple : IsCoupling μ ν (μ.prod ν) := isCoupling_prod μ ν
  have hfst : ∫⁻ q, ceNorm θ ⇑q.1 ∂μ.prod ν = ∫⁻ φ, ceNorm θ ⇑φ ∂μ := by
    rw [MeasureTheory.lintegral_prod (μ := μ) (ν := ν)
      (f := fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦ ceNorm θ ⇑q.1)
      ((measurable_ceNorm θ).comp measurable_fst).aemeasurable]
    simp
  have hsnd : ∫⁻ q, ceNorm θ ⇑q.2 ∂μ.prod ν = ∫⁻ φ, ceNorm θ ⇑φ ∂ν := by
    rw [MeasureTheory.lintegral_prod (μ := μ) (ν := ν)
      (f := fun q : C(ℝ, ℂ) × C(ℝ, ℂ) ↦ ceNorm θ ⇑q.2)
      ((measurable_ceNorm θ).comp measurable_snd).aemeasurable]
    simp
  calc
    wassersteinCE θ μ ν ≤ ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂μ.prod ν :=
      wassersteinCE_le_lintegral θ μ ν (μ.prod ν) hcouple
    _ ≤ ∫⁻ q, ceNorm θ ⇑q.1 + ceNorm θ ⇑q.2 ∂μ.prod ν := by
      apply lintegral_mono
      intro q
      have h := ceNorm_add_le θ (⇑q.1) (-⇑q.2)
      simpa [sub_eq_add_neg, ceNorm] using h
    _ = ∫⁻ q, ceNorm θ ⇑q.1 ∂μ.prod ν +
        ∫⁻ q, ceNorm θ ⇑q.2 ∂μ.prod ν := by
      exact lintegral_add_left'
        ((measurable_ceNorm θ).comp measurable_fst).aemeasurable _
    _ = ∫⁻ φ, ceNorm θ ⇑φ ∂μ + ∫⁻ φ, ceNorm θ ⇑φ ∂ν := by rw [hfst, hsnd]

end InfiniteVolume.Coupling
