module

public import InfiniteVolume.Coupling.Moments
public import InfiniteVolume.Stochastic.SyncCoupling
public import InfiniteVolume.Stochastic.InteriorNoise

import InfiniteVolume.Stochastic.HeatSemigroup
import InfiniteVolume.Stochastic.Duhamel
import InfiniteVolume.Stochastic.NoiseWindow
import InfiniteVolume.Gibbs.Characterization
import InfiniteVolume.Gibbs.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Exponential Wasserstein comparison of finite-volume Gibbs measures

Weighted energy estimates for synchronous Langevin dynamics, remainder moments,
and the contraction argument in the proof of Lemma 3.14 (`measure:lem-Wasserstein`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume.Coupling

open InfiniteVolume.Stochastic

/-- The absorption step in the proof of Lemma 3.14 (tex L1132–1137): a contraction estimate over
all couplings and `W < ∞` give `W ≤ 2b` (with near-optimal couplings from
`exists_coupling_lt_of_wassersteinCE_lt`). -/
theorem wassersteinCE_le_of_contraction (θ : ℝ) (μ ν : Measure C(ℝ, ℂ)) (a b : ℝ≥0∞)
    (ha : a ≤ 1 / 2) (hfin : wassersteinCE θ μ ν < ⊤)
    (h : ∀ γ, IsCoupling μ ν γ → wassersteinCE θ μ ν ≤ a * ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ + b) :
    wassersteinCE θ μ ν ≤ 2 * b := by
  classical
  obtain ⟨γ, hγ, _⟩ := exists_coupling_lt_of_wassersteinCE_lt θ μ ν ∞ hfin
  let Γ := {γ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ)) // IsCoupling μ ν γ}
  let : Nonempty Γ := ⟨⟨γ, hγ⟩⟩
  have hafin : a ≠ ∞ := ne_top_of_le_ne_top (by norm_num) ha
  have he : wassersteinCE θ μ ν = ⨅ γ : Γ, ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ.1 := by
    simp only [wassersteinCE, Γ, iInf_subtype]
  have hc : wassersteinCE θ μ ν ≤ a * wassersteinCE θ μ ν + b := by
    conv_rhs => rw [he, ENNReal.mul_iInf (fun hh _ => (hafin hh).elim), ENNReal.iInf_add]
    exact le_iInf fun γ => h γ.1 γ.2
  by_cases hb : b = ∞
  · rw [hb]
    simp only [ENNReal.mul_top (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
    exact le_top
  have hreal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hafin hfin.ne, hb⟩) hc
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top hafin hfin.ne) hb, ENNReal.toReal_mul] at hreal
  have har := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ∞) ha
  norm_num only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat] at har
  apply (ENNReal.toReal_le_toReal hfin.ne (ENNReal.mul_ne_top (by norm_num) hb)).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  nlinarith [ENNReal.toReal_nonneg (a := wassersteinCE θ μ ν)]

private theorem ceNorm_mono {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (θ : ℝ) (f : ℝ → E) (g : ℝ → F) (h : ∀ x, ‖f x‖ ≤ ‖g x‖) : ceNorm θ f ≤ ceNorm θ g := by
  apply iSup_mono
  intro x
  apply mul_le_mul' _ le_rfl
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (h x)

private theorem ceNorm_smul (θ : ℝ) (c : ℝ) (f : ℝ → ℝ) :
    ceNorm θ (c • f) = ‖c‖ₑ * ceNorm θ f := by
  unfold ceNorm
  rw [ENNReal.mul_iSup]
  apply iSup_congr
  intro x
  rw [Pi.smul_apply, smul_eq_mul, enorm_mul]
  ac_rfl

private theorem heatSG_decay (b t : ℝ) (ht : 0 ≤ t) (f : ℝ → ℝ) :
    heatSG b t f = Real.exp (-b * t) • heatSG 0 t f := by
  funext x
  by_cases htp : 0 < t
  · simp only [heatSG, htp, ↓reduceIte, neg_zero, zero_mul, Real.exp_zero, one_mul,
      Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    congr 1
    funext y
    ring
  · have he : t = 0 := le_antisymm (le_of_not_gt htp) ht
    simp only [he, heatSG, lt_self_iff_false, ↓reduceIte, mul_zero, Real.exp_zero,
      one_smul]

private theorem ceNorm_heatSG_two (θ t : ℝ) (hθ : 0 < θ) (ht : 0 ≤ t)
    (f : ℝ → ℝ) (hf : Continuous f) :
    ceNorm θ (heatSG 2 t f) ≤ ENNReal.ofReal (2 * Real.exp (-(2 - θ ^ 2) * t)) * ceNorm θ f := by
  rw [heatSG_decay 2 t ht, ceNorm_smul, Real.enorm_eq_ofReal (Real.exp_pos _).le]
  calc
    _ ≤ ENNReal.ofReal (Real.exp (-(2 : ℝ) * t)) *
        (ENNReal.ofReal (2 * Real.exp (θ ^ 2 * t)) * ceNorm θ f) := by
      gcongr
      exact ceNorm_heatSG_le θ t hθ ht f hf
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1
      congr 1
      rw [show Real.exp (-(2 : ℝ) * t) * (2 * Real.exp (θ ^ 2 * t)) =
        2 * (Real.exp (-(2 : ℝ) * t) * Real.exp (θ ^ 2 * t)) by ring, ← Real.exp_add]
      congr 2
      ring

private theorem exp_kernel_integral_le (a t : ℝ) (ha : 0 < a) :
    (∫ s in 0..t, Real.exp (-a * (t - s))) ≤ 1 / a := by
  have hd (s : ℝ) : HasDerivAt (fun s => Real.exp (-a * (t - s)) / a)
      (Real.exp (-a * (t - s))) s := by
    convert (((hasDerivAt_id s).const_sub t).const_mul (-a)).exp.div_const a using 1 <;>
      dsimp only [id_eq]; field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    ((by fun_prop : Continuous (fun s => Real.exp (-a * (t - s)))).intervalIntegrable 0 t)]
  simp only [sub_self, mul_zero, Real.exp_zero, sub_zero]
  exact sub_le_self _ (div_nonneg (Real.exp_pos _).le ha.le)

private theorem weighted_point_le {E : Type*} [NormedAddCommGroup E]
    (θ : ℝ) (f : ℝ → E) (B : ℝ≥0∞) (hB : B ≠ ∞) (hf : ceNorm θ f ≤ B) (x : ℝ) :
    ‖f x‖ * Real.exp (-θ * |x|) ≤ B.toReal := by
  have h := ENNReal.toReal_mono hB ((le_iSup
    (fun y => ‖f y‖ₑ * ENNReal.ofReal (Real.exp (-θ * |y|))) x).trans hf)
  simpa only [ENNReal.toReal_mul, toReal_enorm,
    ENNReal.toReal_ofReal (Real.exp_pos _).le] using h

private theorem ceNorm_duhamel_two (θ t : ℝ) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 2)
    (ht : 0 ≤ t) (G : ℝ → ℝ → ℝ) (hG : ∀ s ∈ Icc 0 t, Continuous (G s)) :
    ceNorm θ (duhamelD 2 G t) ≤
      (3 / 2 : ℝ≥0∞) * ⨆ s ∈ Icc 0 t, ceNorm θ (G s) := by
  let S := ⨆ s ∈ Icc 0 t, ceNorm θ (G s)
  by_cases hS : S = ∞
  · change _ ≤ (3 / 2 : ℝ≥0∞) * S
    rw [hS, ENNReal.mul_top (by norm_num : (3 / 2 : ℝ≥0∞) ≠ 0)]
    exact le_top
  let M := S.toReal
  let a := 2 - θ ^ 2
  have ha : 0 < a := by dsimp only [a]; nlinarith
  have ha' : 2 / a ≤ 3 / 2 := by
    apply (div_le_iff₀ ha).mpr
    dsimp only [a]
    nlinarith
  have hbound (s : ℝ) (hs : s ∈ Icc 0 t) (x : ℝ) :
      ‖heatSG 2 (t - s) (G s) x‖ ≤
        (2 * Real.exp (-a * (t - s)) * M) / Real.exp (-θ * |x|) := by
    have hc : ceNorm θ (heatSG 2 (t - s) (G s)) ≤
        ENNReal.ofReal (2 * Real.exp (-a * (t - s))) * S :=
      (ceNorm_heatSG_two θ (t - s) hθ (sub_nonneg.mpr hs.2) (G s) (hG s hs)).trans
        (mul_le_mul' le_rfl (le_iSup₂_of_le s hs le_rfl))
    have hw := weighted_point_le θ (heatSG 2 (t - s) (G s)) _
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS) hc x
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hw
    exact (le_div_iff₀ (Real.exp_pos _)).mpr hw
  have hn (x : ℝ) : ‖duhamelD 2 G t x‖ * Real.exp (-θ * |x|) ≤ (3 / 2) * M := by
    have hi : IntervalIntegrable
        (fun s => (2 * Real.exp (-a * (t - s)) * M) / Real.exp (-θ * |x|)) volume 0 t :=
      (by fun_prop : Continuous
        (fun s => (2 * Real.exp (-a * (t - s)) * M) / Real.exp (-θ * |x|) )).intervalIntegrable 0 t
    have hh := intervalIntegral.norm_integral_le_of_norm_le ht
      (Eventually.of_forall (fun s hs => hbound s ⟨hs.1.le, hs.2⟩ x)) hi
    change ‖duhamelD 2 G t x‖ ≤ _ at hh
    rw [intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_const_mul] at hh
    have hh' := (le_div_iff₀ (Real.exp_pos (-θ * |x|))).mp hh
    calc
      _ ≤ (2 * (∫ s in 0..t, Real.exp (-a * (t - s)))) * M := hh'
      _ ≤ (2 * (1 / a)) * M := by
        gcongr
        exact exp_kernel_integral_le a t ha
      _ ≤ (3 / 2) * M := by
        apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
        simpa only [mul_one_div] using ha'
  apply iSup_le
  intro x
  change ‖duhamelD 2 G t x‖ₑ * ENNReal.ofReal (Real.exp (-θ * |x|)) ≤ _
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  calc
    _ ≤ ENNReal.ofReal ((3 / 2) * M) := ENNReal.ofReal_le_ofReal (hn x)
    _ = (3 / 2 : ℝ≥0∞) * S := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hS]
      congr 1
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

private theorem heatSG_nonneg' (b t : ℝ) (f : ℝ → ℝ) (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ heatSG b t f x := by
  unfold heatSG
  split_ifs with ht
  · apply integral_nonneg
    intro y
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      ((gaussKer_spec t t ht ht).1 _).le) (hf y)
  · exact hf x

/-- The energy estimate in the proof of Lemma 3.14, by the mild-form route (Deviation 20): the
`CE^{2θ}` bound of L1107–1114, from Lemma S6.7 and `measure:lem-heat-CE` (deterministic, for
every forcing pair). -/
theorem energy_estimate (p θ K L : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (hK : 0 < K)
    (hL : 0 < L) (φK φL : C(ℝ, ℂ)) (hφK : φK ∈ perSet K) (hφL : φL ∈ perSet L)
    (zK zL : C(ℝ × ℝ, ℂ)) (hzK : zK ∈ linSpace K) (hzL : zL ∈ linSpace L) (t : ℝ) (ht : 0 ≤ t) :
    ceNorm (2 * θ) (fun x ↦
        ‖shePsi p φK zK (t, x) - shePsi p φL zL (t, x) - (zK (t, x) - zL (t, x))‖ ^ 2) ≤
      ENNReal.ofReal (2 * Real.exp (-(2 - 4 * θ ^ 2) * t)) *
          ceNorm (2 * θ) (fun x ↦ ‖φK x - φL x‖ ^ 2) +
        3 * ⨆ s ∈ Set.Icc 0 t, ceNorm (2 * θ) (fun x ↦
          (‖shePsi p φK zK (s, x)‖ + ‖shePsi p φL zL (s, x)‖) ^ p * ‖zK (s, x) - zL (s, x)‖) := by
  let G : ℝ → ℝ → ℝ := fun s x =>
    (‖shePsi p φK zK (s, x)‖ + ‖shePsi p φL zL (s, x)‖) ^ p * ‖zK (s, x) - zL (s, x)‖
  let f : ℝ → ℝ := fun x => ‖φK x - φL x‖ ^ 2
  have hG (s x : ℝ) : 0 ≤ G s x := by dsimp only [G]; positivity
  have hGc (s : ℝ) : Continuous (G s) := by
    exact ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp
      (((shePsi p φK zK).continuous.comp (continuous_const.prodMk continuous_id)).norm.add
        ((shePsi p φL zL).continuous.comp (continuous_const.prodMk continuous_id)).norm)).mul
      (((zK.continuous.sub zL.continuous).comp
        (continuous_const.prodMk continuous_id)).norm)
  have hDn (x : ℝ) : 0 ≤ duhamelD 2 G t x :=
    intervalIntegral.integral_nonneg ht (fun s _ => heatSG_nonneg' 2 (t - s) (G s) (hG s) x)
  have hS := sync_duhamel_ineq p K L hp hK hL φK φL hφK hφL zK zL hzK hzL t
  have hn : ceNorm (2 * θ) (fun x =>
      ‖shePsi p φK zK (t, x) - shePsi p φL zL (t, x) - (zK (t, x) - zL (t, x))‖ ^ 2) ≤
      ceNorm (2 * θ) (heatSG 2 t f + (2 : ℝ) • duhamelD 2 G t) := by
    apply ceNorm_mono
    intro x
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (heatSG_nonneg' 2 t f (fun _ => sq_nonneg _) x)
        (mul_nonneg (by norm_num) (hDn x)))]
    exact hS x ht
  calc
    _ ≤ ceNorm (2 * θ) (heatSG 2 t f) + ceNorm (2 * θ) ((2 : ℝ) • duhamelD 2 G t) :=
      hn.trans (ceNorm_add_le _ _ _)
    _ ≤ ENNReal.ofReal (2 * Real.exp (-(2 - (2 * θ) ^ 2) * t)) * ceNorm (2 * θ) f +
        2 * ((3 / 2 : ℝ≥0∞) * ⨆ s ∈ Icc 0 t, ceNorm (2 * θ) (G s)) := by
      rw [ceNorm_smul, show ‖(2 : ℝ)‖ₑ = (2 : ℝ≥0∞) by
        rw [Real.enorm_eq_ofReal (by norm_num)]; norm_num]
      exact add_le_add (ceNorm_heatSG_two _ t (by positivity) ht f (by fun_prop))
        (mul_le_mul' le_rfl (ceNorm_duhamel_two _ t (by positivity) (by linarith) ht G
          (fun s _ => hGc s)))
    _ = _ := by
      rw [← mul_assoc, show (2 : ℝ≥0∞) * (3 / 2) = 3 by
        exact ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
      rw [show (2 * θ) ^ 2 = 4 * θ ^ 2 by ring]

private theorem sqrt_decay (θ t : ℝ) :
    ENNReal.ofReal (2 * Real.exp (-(2 - 4 * θ ^ 2) * t)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(1 - 2 * θ ^ 2) * t)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.sqrt_eq_rpow, ← Real.exp_mul]
  rw [show (-(2 - 4 * θ ^ 2) * t) * (1 / 2) = -(1 - 2 * θ ^ 2) * t by ring]

/-- The difference bound (3.48) in the proof of Lemma 3.14 (tex L1115–1122). -/
theorem difference_bound (p θ K L : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) (hK : 0 < K)
    (hL : 0 < L) (φK φL : C(ℝ, ℂ)) (hφK : φK ∈ perSet K) (hφL : φL ∈ perSet L)
    (zK zL : C(ℝ × ℝ, ℂ)) (hzK : zK ∈ linSpace K) (hzL : zL ∈ linSpace L) (t : ℝ) (ht : 0 ≤ t) :
    ceNorm θ (fun x ↦ shePsi p φK zK (t, x) - shePsi p φL zL (t, x)) ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(1 - 2 * θ ^ 2) * t)) * ceNorm θ (⇑φK - ⇑φL) +
        ceNorm θ (fun x ↦ zK (t, x) - zL (t, x)) +
        2 * (⨆ s ∈ Set.Icc 0 t, ceNorm (2 * θ) (fun x ↦
          (‖shePsi p φK zK (s, x)‖ + ‖shePsi p φL zL (s, x)‖) ^ p * ‖zK (s, x) - zL (s, x)‖)) ^
            (1 / 2 : ℝ) := by
  let r : ℝ → ℂ := fun x =>
    shePsi p φK zK (t, x) - shePsi p φL zL (t, x) - (zK (t, x) - zL (t, x))
  let Z : ℝ → ℂ := fun x => zK (t, x) - zL (t, x)
  let S := ⨆ s ∈ Set.Icc 0 t, ceNorm (2 * θ) (fun x =>
    (‖shePsi p φK zK (s, x)‖ + ‖shePsi p φL zL (s, x)‖) ^ p * ‖zK (s, x) - zL (s, x)‖)
  have he := energy_estimate p θ K L hp hθ hθ' hK hL φK φL hφK hφL zK zL hzK hzL t ht
  rw [ceNorm_norm_sq, ceNorm_norm_sq] at he
  have hr : ceNorm θ r ≤
      ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(1 - 2 * θ ^ 2) * t)) * ceNorm θ (⇑φK - ⇑φL) +
        2 * S ^ (1 / 2 : ℝ) := by
    have hh := ENNReal.rpow_le_rpow he (by norm_num : 0 ≤ (1 / 2 : ℝ))
    rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one] at hh
    refine hh.trans
      ((ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)).trans ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), sqrt_decay,
      ← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      ENNReal.rpow_one,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
    apply add_le_add le_rfl
    apply mul_le_mul' _ le_rfl
    rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num)]
    change ENNReal.ofReal ((3 : ℝ) ^ (1 / 2 : ℝ)) ≤ (2 : ℝ≥0∞)
    rw [← Real.sqrt_eq_rpow, ← ENNReal.ofReal_ofNat]
    apply ENNReal.ofReal_le_ofReal
    exact (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have heq : (fun x => shePsi p φK zK (t, x) - shePsi p φL zL (t, x)) = r + Z := by
    funext x
    exact (sub_add_cancel _ _).symm
  rw [heq]
  calc
    _ ≤ ceNorm θ r + ceNorm θ Z := ceNorm_add_le θ r Z
    _ ≤ _ := by
      have hh := add_le_add hr (le_refl (ceNorm θ Z))
      dsimp only [Z, S] at hh
      convert hh using 1
      ac_rfl

private theorem ceNorm_norm (θ : ℝ) (f : ℝ → ℂ) :
    ceNorm θ (fun x => ‖f x‖) = ceNorm θ f := by
  unfold ceNorm
  congr 1
  funext x
  rw [enorm_norm]

private theorem product_sup_bound (p θ T : ℝ) (hp : 0 < p)
    (u v Z : ℝ → ℝ → ℂ) :
    (⨆ s ∈ Icc 0 T, ceNorm (2 * θ) (fun x =>
      (‖u s x‖ + ‖v s x‖) ^ p * ‖Z s x‖)) ≤
      ((⨆ s ∈ Icc 0 T, ceNorm (θ / p) (u s)) +
        ⨆ s ∈ Icc 0 T, ceNorm (θ / p) (v s)) ^ p *
          ⨆ s ∈ Icc 0 T, ceNorm θ (Z s) := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  calc
    _ ≤ ceNorm θ (fun x => (‖u s x‖ + ‖v s x‖) ^ p) * ceNorm θ (fun x => ‖Z s x‖) := by
      simpa only [two_mul, Pi.mul_def] using
        ceNorm_mul_le θ θ (fun x => (‖u s x‖ + ‖v s x‖) ^ p) (fun x => ‖Z s x‖)
    _ = ceNorm (θ / p) (fun x => ‖u s x‖ + ‖v s x‖) ^ p * ceNorm θ (Z s) := by
      rw [ceNorm_rpow θ p hp _ (fun x => add_nonneg (norm_nonneg _) (norm_nonneg _)),
        ceNorm_norm]
    _ ≤ (ceNorm (θ / p) (u s) + ceNorm (θ / p) (v s)) ^ p * ceNorm θ (Z s) := by
      apply mul_le_mul' _ le_rfl
      apply ENNReal.rpow_le_rpow _ hp.le
      simpa only [Pi.add_def, ceNorm_norm] using
        ceNorm_add_le (θ / p) (fun x => ‖u s x‖) (fun x => ‖v s x‖)
    _ ≤ _ := by
      apply mul_le_mul'
      · apply ENNReal.rpow_le_rpow _ hp.le
        exact add_le_add (le_iSup₂_of_le s hs le_rfl) (le_iSup₂_of_le s hs le_rfl)
      · exact le_iSup₂_of_le s hs le_rfl

private theorem measurable_linearObject_ambient (M : ℝ) (hM : 0 < M) :
    Measurable (linearObject M stdNoise) :=
  (isIsonormalPair_stdNoise.measurable_linearObject M hM).1.mono
    (isIsonormalPair_stdNoise.windowSigma_le _) le_rfl

private theorem measurable_sample {Y : Type*} [MeasurableSpace Y] (p M : ℝ)
    (hp : 1 < p) (hM : 0 < M) (f : Y → C(ℝ, ℂ)) (hf : Measurable f) :
    Measurable (fun q : NoiseSpace × Y =>
      shePsiExt p M (f q.2) (linearObject M stdNoise q.1)) :=
  (measurable_shePsiExt p M hp hM).comp
    ((hf.comp measurable_snd).prodMk ((measurable_linearObject_ambient M hM).comp measurable_fst))

private theorem measurable_linear_difference (K L : ℝ) (hK : 0 < K) (hL : 0 < L) :
    Measurable (fun ω => linearObject K stdNoise ω - linearObject L stdNoise ω) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro q
  exact ((ContinuousMap.measurable_eval q).comp (measurable_linearObject_ambient K hK)).sub
    ((ContinuousMap.measurable_eval q).comp (measurable_linearObject_ambient L hL))

private theorem sqrt_ofReal_exp (C c L : ℝ) (hC : 0 ≤ C) :
    ENNReal.ofReal (C * Real.exp (-c * L)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (Real.sqrt C * Real.exp (-(c / 2) * L)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC (Real.exp_pos _).le) (by norm_num),
    Real.mul_rpow hC (Real.exp_pos _).le, ← Real.sqrt_eq_rpow, ← Real.exp_mul]
  rw [show (-c * L) * (1 / 2) = -(c / 2) * L by ring]

private theorem exponential_remainder {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p D C c L : ℝ) (hD : 0 ≤ D) (hC : 0 < C) (hc : 0 < c) (hL : 0 ≤ L)
    (A B : Ω → ℝ≥0∞) (hA : Measurable A) (hB : Measurable B)
    (hAm : ∫⁻ q, A q ^ p ∂P ≤ ENNReal.ofReal D)
    (hBm : ∫⁻ q, B q ∂P ≤ ENNReal.ofReal (C * Real.exp (-c * L))) :
    (∫⁻ q, B q + (A q ^ p * B q) ^ (1 / 2 : ℝ) ∂P) ≤
      ENNReal.ofReal ((C + Real.sqrt D * Real.sqrt C + 1) * Real.exp (-(c / 2) * L)) := by
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    ((hA.pow_const p).pow_const (1 / 2 : ℝ)).aemeasurable
    (hB.pow_const (1 / 2 : ℝ)).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    show p * (1 / 2) * 2 = p by ring, ENNReal.rpow_one] at hhold
  calc
    _ = (∫⁻ q, B q ∂P) + ∫⁻ q, (A q ^ p) ^ (1 / 2 : ℝ) * B q ^ (1 / 2 : ℝ) ∂P := by
      simp_rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      exact lintegral_add_left hB _
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * L)) +
        ENNReal.ofReal D ^ (1 / 2 : ℝ) *
          ENNReal.ofReal (C * Real.exp (-c * L)) ^ (1 / 2 : ℝ) := by
      simpa only [← ENNReal.rpow_mul] using add_le_add hBm (hhold.trans (mul_le_mul'
        (ENNReal.rpow_le_rpow hAm (by norm_num)) (ENNReal.rpow_le_rpow hBm (by norm_num))))
    _ = ENNReal.ofReal (C * Real.exp (-c * L) +
        Real.sqrt D * (Real.sqrt C * Real.exp (-(c / 2) * L))) := by
      rw [sqrt_ofReal_exp C c L hC.le, ENNReal.ofReal_rpow_of_nonneg hD (by norm_num),
        ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have he : Real.exp (-c * L) ≤ Real.exp (-(c / 2) * L) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      nlinarith [Real.exp_pos (-(c / 2) * L), mul_le_mul_of_nonneg_left he hC.le]

/-- The remainder estimate (3.49) in the proof of Lemma 3.14 (tex L1138–1195):
`𝔼[B + (A^pB)^{1/2}] ≤ Ce^{-cL}` on the synchronous coupling, uniformly in `K ≥ L ≥ 1` and in the
initial coupling. -/
theorem remainder_estimate (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ K L : ℝ, 1 ≤ L → L ≤ K →
      ∀ γ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ)), IsCoupling (gibbs p K) (gibbs p L) γ →
        ∫⁻ q, ((⨆ t ∈ Set.Icc (0 : ℝ) 4, ceNorm θ (fun x ↦
            linearObject K stdNoise q.1 (t, x) - linearObject L stdNoise q.1 (t, x))) +
          (⨆ s ∈ Set.Icc (0 : ℝ) 4, ceNorm (2 * θ) (fun x ↦
            (‖shePsiExt p K q.2.1 (linearObject K stdNoise q.1) (s, x)‖ +
              ‖shePsiExt p L q.2.2 (linearObject L stdNoise q.1) (s, x)‖) ^ p *
            ‖linearObject K stdNoise q.1 (s, x) - linearObject L stdNoise q.1 (s, x)‖)) ^
              (1 / 2 : ℝ)) ∂(noiseP.prod γ) ≤
          ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨C₀, hC₀⟩ := moment_A p θ hp hθ
  obtain ⟨C, c, hC, hc, hB⟩ := weighted_noise_B θ hθ
  let D := (2 : ℝ) ^ (p - 1) * (max 1 C₀ + max 1 C₀)
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨C + Real.sqrt D * Real.sqrt C + 1, c / 2, by positivity, by positivity, ?_⟩
  intro K L hL hLK γ hγ
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hKp : 0 < K := hLp.trans_le hLK
  let : IsProbabilityMeasure (gibbs p K) :=
    (InfiniteVolume.Gibbs.gibbs_characterization p K hp hKp).1
  let : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let P := noiseP.prod γ
  let U (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :=
    shePsiExt p K q.2.1 (linearObject K stdNoise q.1)
  let V (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :=
    shePsiExt p L q.2.2 (linearObject L stdNoise q.1)
  let Z (ω : NoiseSpace) := linearObject K stdNoise ω - linearObject L stdNoise ω
  let A₁ (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :=
    ⨆ t ∈ Icc (0 : ℝ) 4, ceNorm (θ / p) (fun x => U q (t, x))
  let A₂ (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :=
    ⨆ t ∈ Icc (0 : ℝ) 4, ceNorm (θ / p) (fun x => V q (t, x))
  let A := A₁ + A₂
  let B₀ (ω : NoiseSpace) := ⨆ t ∈ Icc (0 : ℝ) 4, ceNorm θ (fun x => Z ω (t, x))
  let B (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) := B₀ q.1
  have hU : Measurable U := measurable_sample p K hp hKp Prod.fst measurable_fst
  have hV : Measurable V := measurable_sample p L hp hLp Prod.snd measurable_snd
  have hA₁ : Measurable A₁ := (measurable_iSup_ceNorm_slice (θ / p) 4).comp hU
  have hA₂ : Measurable A₂ := (measurable_iSup_ceNorm_slice (θ / p) 4).comp hV
  have hAm : Measurable A := hA₁.add hA₂
  have hB₀ : Measurable B₀ := (measurable_iSup_ceNorm_slice θ 4).comp
    (measurable_linear_difference K L hKp hLp)
  have hBm : Measurable B := hB₀.comp measurable_fst
  have hm₁ : ∫⁻ q, A₁ q ^ p ∂P ≤ ENNReal.ofReal (max 1 C₀) := by
    have hm := map_sync_fst p K hp hKp γ
    rw [hγ.1] at hm
    have hi := lintegral_map (μ := P) ((measurable_iSup_ceNorm_slice (θ / p) 4).pow_const p)
      hU
    rw [hm] at hi
    exact hi.ge.trans ((hC₀ K (hL.trans hLK)).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have hm₂ : ∫⁻ q, A₂ q ^ p ∂P ≤ ENNReal.ofReal (max 1 C₀) := by
    have hm := map_sync_snd p L hp hLp γ
    rw [hγ.2] at hm
    have hi := lintegral_map (μ := P) ((measurable_iSup_ceNorm_slice (θ / p) 4).pow_const p)
      hV
    rw [hm] at hi
    exact hi.ge.trans ((hC₀ L hL).trans
      (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  have hAmoment : ∫⁻ q, A q ^ p ∂P ≤ ENNReal.ofReal D := by
    calc
      _ ≤ ∫⁻ q, (2 : ℝ≥0∞) ^ (p - 1) * (A₁ q ^ p + A₂ q ^ p) ∂P :=
        lintegral_mono (fun q => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hp.le)
      _ = (2 : ℝ≥0∞) ^ (p - 1) * ((∫⁻ q, A₁ q ^ p ∂P) + ∫⁻ q, A₂ q ^ p ∂P) := by
        rw [lintegral_const_mul (f := fun q => A₁ q ^ p + A₂ q ^ p) _
          ((hA₁.pow_const p).add (hA₂.pow_const p)),
          lintegral_add_left (hA₁.pow_const p)]
      _ ≤ (2 : ℝ≥0∞) ^ (p - 1) *
          (ENNReal.ofReal (max 1 C₀) + ENNReal.ofReal (max 1 C₀)) :=
        mul_le_mul' le_rfl (add_le_add hm₁ hm₂)
      _ = ENNReal.ofReal D := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by linarith),
          ← ENNReal.ofReal_mul (by positivity)]
  have hBmoment : ∫⁻ q, B q ∂P ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
    have hi := lintegral_map hB₀ measurable_fst (μ := P)
    rw [Measure.map_fst_prod, measure_univ, one_smul] at hi
    exact hi.ge.trans (hB K L hL hLK)
  have hpoint (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :
      (⨆ s ∈ Icc (0 : ℝ) 4, ceNorm (2 * θ) (fun x =>
        (‖U q (s, x)‖ + ‖V q (s, x)‖) ^ p * ‖Z q.1 (s, x)‖)) ^ (1 / 2 : ℝ) ≤
          (A q ^ p * B q) ^ (1 / 2 : ℝ) := by
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact product_sup_bound p θ 4 (by linarith)
      (fun s x => U q (s, x)) (fun s x => V q (s, x)) (fun s x => Z q.1 (s, x))
  exact (lintegral_mono (fun q => add_le_add le_rfl (hpoint q))).trans
    (exponential_remainder P p D C c L hD.le hC hc hLp.le A B hAm hBm hAmoment hBmoment)

/-- The estimate for one pair of volumes in the proof of Lemma 3.14 (tex L1123–1131): for every
coupling `γ`,
`W(μ_K, μ_L) ≤ √2e^{-4(1-2θ²)} ∫‖φ_K - φ_L‖_{CE^θ} dγ + Ce^{-cL}`. -/
theorem pairwise_estimate (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ K L : ℝ, 1 ≤ L → L ≤ K →
      ∀ γ : Measure (C(ℝ, ℂ) × C(ℝ, ℂ)), IsCoupling (gibbs p K) (gibbs p L) γ →
        wassersteinCE θ (gibbs p K) (gibbs p L) ≤
          ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(1 - 2 * θ ^ 2) * 4)) *
              ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ +
            ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨C, c, hC, hc, hrem⟩ := remainder_estimate p θ hp hθ hθ'
  refine ⟨2 * C, c, by positivity, hc, ?_⟩
  intro K L hL hLK γ hγ
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hKp : 0 < K := hLp.trans_le hLK
  let : IsProbabilityMeasure (gibbs p K) :=
    (InfiniteVolume.Gibbs.gibbs_characterization p K hp hKp).1
  let : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let : IsProbabilityMeasure noiseP := isIsonormalPair_stdNoise.isProbabilityMeasure
  let P := noiseP.prod γ
  let U (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :=
    shePsiExt p K q.2.1 (linearObject K stdNoise q.1)
  let V (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :=
    shePsiExt p L q.2.2 (linearObject L stdNoise q.1)
  let B (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :=
    ⨆ t ∈ Icc (0 : ℝ) 4, ceNorm θ (fun x =>
      linearObject K stdNoise q.1 (t, x) - linearObject L stdNoise q.1 (t, x))
  let S (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) :=
    ⨆ s ∈ Icc (0 : ℝ) 4, ceNorm (2 * θ) (fun x =>
      (‖U q (s, x)‖ + ‖V q (s, x)‖) ^ p *
        ‖linearObject K stdNoise q.1 (s, x) - linearObject L stdNoise q.1 (s, x)‖)
  let a := ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(1 - 2 * θ ^ 2) * 4))
  let I (q : NoiseSpace × (C(ℝ, ℂ) × C(ℝ, ℂ))) := ceNorm θ (⇑q.2.1 - ⇑q.2.2)
  have hU : Measurable U := measurable_sample p K hp hKp Prod.fst measurable_fst
  have hV : Measurable V := measurable_sample p L hp hLp Prod.snd measurable_snd
  have hslice : Measurable (timeSlice (4 : ℝ)) :=
    (ContinuousMap.continuous_precomp ⟨fun x : ℝ => ((4 : ℝ), x), by fun_prop⟩).measurable
  have hpair : Measurable (fun q => (timeSlice 4 (U q), timeSlice 4 (V q))) :=
    (hslice.comp hU).prodMk (hslice.comp hV)
  have hcost := wassersteinCE_le_lintegral θ (gibbs p K) (gibbs p L) _
    (isCoupling_sync_of_invariant p K L 4 hp hKp hLp
      (fun t ht => gibbs_invariant_she p K t hp hKp ht)
      (fun t ht => gibbs_invariant_she p L t hp hLp ht) (by norm_num) γ hγ)
  rw [lintegral_map (measurable_ceNorm_sub θ) hpair] at hcost
  have hperK : ∀ᵐ q ∂γ, q.1 ∈ perSet K :=
    (show QuasiMeasurePreserving Prod.fst γ (gibbs p K) from
      ⟨measurable_fst, by rw [hγ.1]⟩).ae
        (InfiniteVolume.ae_periodic_gibbs p K hp hKp)
  have hperL : ∀ᵐ q ∂γ, q.2 ∈ perSet L :=
    (show QuasiMeasurePreserving Prod.snd γ (gibbs p L) from
      ⟨measurable_snd, by rw [hγ.2]⟩).ae
        (InfiniteVolume.ae_periodic_gibbs p L hp hLp)
  have hpoint : ∀ᵐ q ∂P,
      ceNorm θ (fun x => U q (4, x) - V q (4, x)) ≤
        a * I q + 2 * (B q + S q ^ (1 / 2 : ℝ)) := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := noiseP) (ν := γ)).ae hperK,
      (Measure.quasiMeasurePreserving_snd (μ := noiseP) (ν := γ)).ae hperL] with q hqK hqL
    have hzK := linearObject_mem_linSpace K stdNoise q.1
    have hzL := linearObject_mem_linSpace L stdNoise q.1
    have he := difference_bound p θ K L hp hθ hθ' hKp hLp q.2.1 q.2.2 hqK hqL
      (linearObject K stdNoise q.1) (linearObject L stdNoise q.1) hzK hzL 4 (by norm_num)
    have hUK : U q = shePsi p q.2.1 (linearObject K stdNoise q.1) := by
      simp only [U, shePsiExt, hqK, hzK, and_self, ↓reduceIte]
    have hVL : V q = shePsi p q.2.2 (linearObject L stdNoise q.1) := by
      simp only [V, shePsiExt, hqL, hzL, and_self, ↓reduceIte]
    rw [hUK, hVL]
    refine he.trans ?_
    have hB : ceNorm θ (fun x => linearObject K stdNoise q.1 (4, x) -
        linearObject L stdNoise q.1 (4, x)) ≤ B q := le_iSup₂_of_le 4 (by norm_num) le_rfl
    change a * I q + _ + _ ≤ a * I q + _
    rw [add_assoc, mul_add]
    apply add_le_add le_rfl
    apply add_le_add
    · exact hB.trans (le_mul_of_one_le_left bot_le (by norm_num : (1 : ℝ≥0∞) ≤ 2))
    · dsimp only [S]
      rw [hUK, hVL]
  have hI : Measurable I := (measurable_ceNorm_sub θ).comp measurable_snd
  have hImap : ∫⁻ q, I q ∂P = ∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ := by
    have hi := lintegral_map (μ := P) (measurable_ceNorm_sub θ) measurable_snd
    rw [Measure.map_snd_prod, measure_univ, one_smul] at hi
    exact hi.symm
  calc
    _ ≤ ∫⁻ q, a * I q + 2 * (B q + S q ^ (1 / 2 : ℝ)) ∂P :=
      hcost.trans (lintegral_mono_ae hpoint)
    _ = a * (∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ) +
        2 * ∫⁻ q, B q + S q ^ (1 / 2 : ℝ) ∂P := by
      rw [lintegral_add_left (f := fun q => a * I q) (measurable_const.mul hI),
        lintegral_const_mul _ hI,
        lintegral_const_mul' _ _ (by norm_num), hImap]
    _ ≤ a * (∫⁻ q, ceNorm θ (⇑q.1 - ⇑q.2) ∂γ) +
        2 * ENNReal.ofReal (C * Real.exp (-c * L)) :=
      add_le_add le_rfl (mul_le_mul' le_rfl (hrem K L hL hLK γ hγ))
    _ = _ := by
      congr 1
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      ring

/-- `measure:lem-Wasserstein`, (eq-Wasserstein) (tex L1042–1051), for all real `1 ≤ L ≤ K`
(the dyadic case is a specialization). -/
theorem wasserstein_le (p θ : ℝ) (hp : 1 < p) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4) :
    ∃ C c : ℝ, 1 ≤ C ∧ 0 < c ∧ ∀ K L : ℝ, 1 ≤ L → L ≤ K →
      wassersteinCE θ (gibbs p K) (gibbs p L) ≤ ENNReal.ofReal (C * Real.exp (-c * L)) := by
  obtain ⟨C, c, hC, hc, hpair⟩ := pairwise_estimate p θ hp hθ hθ'
  obtain ⟨D, hD⟩ := uniform_first_moments p θ hp hθ
  refine ⟨max 1 (2 * C), c, le_max_left _ _, hc, ?_⟩
  intro K L hL hLK
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hKp : 0 < K := hLp.trans_le hLK
  let : IsProbabilityMeasure (gibbs p K) :=
    (InfiniteVolume.Gibbs.gibbs_characterization p K hp hKp).1
  let : IsProbabilityMeasure (gibbs p L) :=
    (InfiniteVolume.Gibbs.gibbs_characterization p L hp hLp).1
  have hfin : wassersteinCE θ (gibbs p K) (gibbs p L) < ∞ :=
    ((wassersteinCE_le_add θ (gibbs p K) (gibbs p L)).trans
      (add_le_add (hD K (hL.trans hLK)) (hD L hL))).trans_lt
        (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hsqrt : Real.sqrt 2 ≤ 2 := (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
  have heθ : -(1 - 2 * θ ^ 2) * 4 ≤ -(7 / 2 : ℝ) := by nlinarith
  have he : Real.exp (-(7 / 2 : ℝ)) ≤ 1 / 4 := by
    have he₁ := Real.add_one_le_exp (7 / 2 : ℝ)
    have he₂ : Real.exp (-(7 / 2 : ℝ)) * Real.exp (7 / 2 : ℝ) = 1 := by
      rw [← Real.exp_add]
      norm_num
    nlinarith [Real.exp_pos (-(7 / 2 : ℝ))]
  have ha : ENNReal.ofReal (Real.sqrt 2 * Real.exp (-(1 - 2 * θ ^ 2) * 4)) ≤ 1 / 2 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_div_of_pos (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hbound := mul_le_mul hsqrt ((Real.exp_le_exp.mpr heθ).trans he)
      (Real.exp_pos _).le (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at hbound ⊢
    exact hbound
  have hw := wassersteinCE_le_of_contraction θ (gibbs p K) (gibbs p L) _
    (ENNReal.ofReal (C * Real.exp (-c * L))) ha hfin (hpair K L hL hLK)
  refine hw.trans ?_
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have hm := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * C)) (Real.exp_pos (-c * L)).le
  nlinarith

end InfiniteVolume.Coupling
