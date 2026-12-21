module

public import InfiniteVolume.Frozen.Defs.GibbsPotential
public import InfiniteVolume.Frozen.Defs.Gff
public import InfiniteVolume.Frozen.Defs.Gibbs
import InfiniteVolume.Measure.FieldComparison
import InfiniteVolume.Probability.GaussianMoments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The tilted interaction

The interaction `V_L - β ∫_{x₀-1}^{x₀+1} |φ|^{p+1}` of the tilted measure `ν_L` (source
(3.2)–(3.4)) on a window centred at `x₀`, and Proposition 3.1 by the Brascamp–Lieb route
(Deviation 14 in `docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public section


namespace InfiniteVolume

open MeasureTheory ProbabilityTheory Topology
open scoped ENNReal

/-- The tilted interaction `V_L - β ∫_{x₀-1}^{x₀+1} |φ|^{p+1}` of `ν_L` (source (3.2)–(3.4)). -/
noncomputable def windowPotential (p L β x₀ : ℝ) (φ : C(ℝ, ℂ)) : ℝ :=
  gibbsPotential p L φ - β * ∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)

private lemma continuous_intervalPower (p a b : ℝ) (hp : 1 < p) :
    Continuous (fun φ : C(ℝ, ℂ) ↦ ∫ x in a..b, ‖φ x‖ ^ (p + 1)) := by
  have h_eval : Continuous (fun z : C(ℝ, ℂ) × ℝ ↦ z.1 z.2) := continuous_eval
  have h_integrand : Continuous (fun z : C(ℝ, ℂ) × ℝ ↦ ‖z.1 z.2‖ ^ (p + 1)) := by
    exact h_eval.norm.rpow continuous_const (by
      intro z
      right
      linarith)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    h_integrand a b

private lemma convexOn_intervalPower (p a b : ℝ) (hp : 1 < p) (hab : a ≤ b) :
    ConvexOn ℝ Set.univ (fun φ : C(ℝ, ℂ) ↦ ∫ x in a..b, ‖φ x‖ ^ (p + 1)) := by
  have hconvexPow := convexOn_rpow (show 1 ≤ p + 1 by linarith)
  refine ⟨convex_univ, ?_⟩
  intro φ _ ψ _ u v hu hv huv
  have hpoint (x : ℝ) :
      ‖(u • φ + v • ψ) x‖ ^ (p + 1) ≤
        u * ‖φ x‖ ^ (p + 1) + v * ‖ψ x‖ ^ (p + 1) := by
    have hnorm : ‖(u • φ + v • ψ) x‖ ≤ u * ‖φ x‖ + v * ‖ψ x‖ := by
      calc
        ‖(u • φ + v • ψ) x‖ ≤ ‖u • φ x‖ + ‖v • ψ x‖ := norm_add_le _ _
        _ = u * ‖φ x‖ + v * ‖ψ x‖ := by
          simp [Real.norm_eq_abs, abs_of_nonneg hu, abs_of_nonneg hv]
    have hjensen := hconvexPow.2 (show ‖φ x‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _)
      (show ‖ψ x‖ ∈ Set.Ici (0 : ℝ) from norm_nonneg _) hu hv huv
    calc
      ‖(u • φ + v • ψ) x‖ ^ (p + 1) ≤ (u * ‖φ x‖ + v * ‖ψ x‖) ^ (p + 1) :=
        Real.rpow_le_rpow (norm_nonneg _) hnorm (by linarith)
      _ ≤ u * ‖φ x‖ ^ (p + 1) + v * ‖ψ x‖ ^ (p + 1) := by
        simpa [smul_eq_mul] using hjensen
  have hφc : Continuous (fun x : ℝ ↦ ‖φ x‖ ^ (p + 1)) :=
    (continuous_norm.comp φ.continuous).rpow_const (fun _ ↦ Or.inr (by linarith))
  have hφi : IntervalIntegrable (fun x : ℝ ↦ ‖φ x‖ ^ (p + 1)) volume a b :=
    hφc.intervalIntegrable a b
  have hψc : Continuous (fun x : ℝ ↦ ‖ψ x‖ ^ (p + 1)) :=
    (continuous_norm.comp ψ.continuous).rpow_const (fun _ ↦ Or.inr (by linarith))
  have hψi : IntervalIntegrable (fun x : ℝ ↦ ‖ψ x‖ ^ (p + 1)) volume a b :=
    hψc.intervalIntegrable a b
  have hsum : IntervalIntegrable (fun x : ℝ ↦ ‖(u • φ + v • ψ) x‖ ^ (p + 1)) volume a b := by
    exact ((continuous_norm.comp (u • φ + v • ψ).continuous).rpow_const
      (fun _ ↦ Or.inr (by linarith))).intervalIntegrable a b
  have hright : IntervalIntegrable
      (fun x : ℝ ↦ u * ‖φ x‖ ^ (p + 1) + v * ‖ψ x‖ ^ (p + 1)) volume a b := by
    exact (hφi.const_mul u).add (hψi.const_mul v)
  calc
    ∫ x in a..b, ‖(u • φ + v • ψ) x‖ ^ (p + 1) ≤
        ∫ x in a..b, u * ‖φ x‖ ^ (p + 1) + v * ‖ψ x‖ ^ (p + 1) :=
      intervalIntegral.integral_mono_on (a := a) (b := b) hab hsum hright
        (fun x _ ↦ hpoint x)
    _ = u * (∫ x in a..b, ‖φ x‖ ^ (p + 1)) +
        v * (∫ x in a..b, ‖ψ x‖ ^ (p + 1)) := by
      rw [intervalIntegral.integral_add (hφi.const_mul u) (hψi.const_mul v)]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ = u • (∫ x in a..b, ‖φ x‖ ^ (p + 1)) +
        v • (∫ x in a..b, ‖ψ x‖ ^ (p + 1)) := by simp [smul_eq_mul]

/-- The tilted interaction is continuous on `C(ℝ, ℂ)`. -/
theorem continuous_windowPotential (p L β x₀ : ℝ) (hp : 1 < p) :
    Continuous (windowPotential p L β x₀) := by
  unfold windowPotential
  exact (continuous_gibbsPotential p L hp).sub
    ((continuous_const.mul (continuous_intervalPower p (x₀ - 1) (x₀ + 1) hp)))

/-- The tilted interaction is even. -/
theorem windowPotential_neg (p L β x₀ : ℝ) (φ : C(ℝ, ℂ)) :
    windowPotential p L β x₀ (-φ) = windowPotential p L β x₀ φ := by
  simp [windowPotential, gibbsPotential, norm_neg]

private theorem windowPotential_eq_split (p L β x₀ : ℝ) (hp : 1 < p)
    (φ : C(ℝ, ℂ)) (hφ : Function.Periodic (⇑φ) (2 * Real.pi * L)) :
    windowPotential p L β x₀ φ =
      1 / (p + 1) * (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖φ x‖ ^ (p + 1)) +
      (1 / (p + 1) - β) * (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) +
      1 / (p + 1) * (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖φ x‖ ^ (p + 1)) := by
  let f : ℝ → ℝ := fun x ↦ ‖φ x‖ ^ (p + 1)
  have hfcont : Continuous f := by
    exact (continuous_norm.comp φ.continuous).rpow_const (fun _ ↦ Or.inr (by linarith [hp]))
  have hfper : Function.Periodic f (2 * Real.pi * L) := by
    intro x
    dsimp [f]
    rw [hφ x]
  have hshiftEnd : x₀ - Real.pi * L + 2 * Real.pi * L = x₀ + Real.pi * L := by ring
  have hshift : (∫ x in (x₀ - Real.pi * L)..(x₀ + Real.pi * L), f x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi * L), f x := by
    have h := hfper.intervalIntegral_add_eq (x₀ - Real.pi * L) 0
    simpa only [hshiftEnd, zero_add] using h
  have hint : ∀ a b : ℝ, IntervalIntegrable f volume a b := fun a b ↦ hfcont.intervalIntegrable a b
  have hsplit : (∫ x in (x₀ - Real.pi * L)..(x₀ + Real.pi * L), f x) =
      (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), f x) +
        (∫ x in (x₀ - 1)..(x₀ + 1), f x) +
        ∫ x in (x₀ + 1)..(x₀ + Real.pi * L), f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _),
      intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)]
  rw [windowPotential, gibbsPotential]
  rw [← hshift, hsplit]
  dsimp only [f]
  ring

/-- For `0 ≤ β ≤ 1/(p+1)` and `L ≥ 10` the tilted interaction is convex on `2πL`-periodic
functions (the window fits in one period); Brascamp–Lieb route (Deviation 14). -/
theorem convexOn_windowPotential (p L β x₀ : ℝ) (hp : 1 < p) (hL : 10 ≤ L)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / (p + 1)) :
    ConvexOn ℝ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)}
      (windowPotential p L β x₀) := by
  let T : ℝ := 2 * Real.pi * L
  have hperiodic : Convex ℝ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) T} := by
    intro φ hφ ψ hψ u v hu hv huv
    change Function.Periodic (⇑φ) T at hφ
    change Function.Periodic (⇑ψ) T at hψ
    change Function.Periodic (⇑(u • φ + v • ψ)) T
    intro x
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply]
    rw [hφ x, hψ x]
  have hcoeff : 0 ≤ 1 / (p + 1) := hβ0.trans hβ
  have hcoeff' : 0 ≤ 1 / (p + 1) - β := by linarith
  have hpiL : 1 ≤ Real.pi * L := by nlinarith [Real.pi_gt_three, hL]
  have hleft := convexOn_intervalPower p (x₀ - Real.pi * L) (x₀ - 1) hp (by linarith)
  have hwindow := convexOn_intervalPower p (x₀ - 1) (x₀ + 1) hp (by linarith)
  have hright := convexOn_intervalPower p (x₀ + 1) (x₀ + Real.pi * L) hp (by linarith)
  refine ⟨?_, ?_⟩
  · simpa [T] using hperiodic
  · intro φ hφ ψ hψ u v hu hv huv
    change Function.Periodic (⇑φ) (2 * Real.pi * L) at hφ
    change Function.Periodic (⇑ψ) (2 * Real.pi * L) at hψ
    have hφT : Function.Periodic (⇑φ) T := by simpa [T] using hφ
    have hψT : Function.Periodic (⇑ψ) T := by simpa [T] using hψ
    have hcomboPeriodic : Function.Periodic (⇑(u • φ + v • ψ)) T :=
      hperiodic hφT hψT (a := u) (b := v) hu hv huv
    have hcomboPeriodic' : Function.Periodic (⇑(u • φ + v • ψ)) (2 * Real.pi * L) := by
      simpa [T] using hcomboPeriodic
    have hcombo := windowPotential_eq_split p L β x₀ hp (u • φ + v • ψ) hcomboPeriodic'
    have hφsplit := windowPotential_eq_split p L β x₀ hp φ hφ
    have hψsplit := windowPotential_eq_split p L β x₀ hp ψ hψ
    rcases hleft with ⟨_, hleftConvex⟩
    rcases hwindow with ⟨_, hwindowConvex⟩
    rcases hright with ⟨_, hrightConvex⟩
    have hleft' : (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖(u • φ + v • ψ) x‖ ^ (p + 1)) ≤
        u * (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖φ x‖ ^ (p + 1)) +
          v * (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖ψ x‖ ^ (p + 1)) := by
      simpa only [smul_eq_mul] using
        (@hleftConvex φ (by simp) ψ (by simp) u v hu hv huv)
    have hwindow' : (∫ x in (x₀ - 1)..(x₀ + 1), ‖(u • φ + v • ψ) x‖ ^ (p + 1)) ≤
        u * (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) +
          v * (∫ x in (x₀ - 1)..(x₀ + 1), ‖ψ x‖ ^ (p + 1)) := by
      simpa only [smul_eq_mul] using
        (@hwindowConvex φ (by simp) ψ (by simp) u v hu hv huv)
    have hright' : (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖(u • φ + v • ψ) x‖ ^ (p + 1)) ≤
        u * (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖φ x‖ ^ (p + 1)) +
          v * (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖ψ x‖ ^ (p + 1)) := by
      simpa only [smul_eq_mul] using
        (@hrightConvex φ (by simp) ψ (by simp) u v hu hv huv)
    rw [hcombo]
    calc
      1 / (p + 1) * (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖(u • φ + v • ψ) x‖ ^ (p + 1)) +
          (1 / (p + 1) - β) * (∫ x in (x₀ - 1)..(x₀ + 1), ‖(u • φ + v • ψ) x‖ ^ (p + 1)) +
          1 / (p + 1) * (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖(u • φ + v • ψ) x‖ ^ (p + 1))
          ≤ 1 / (p + 1) * (u * (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖φ x‖ ^ (p + 1)) +
            v * (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖ψ x‖ ^ (p + 1))) +
            (1 / (p + 1) - β) * (u * (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) +
              v * (∫ x in (x₀ - 1)..(x₀ + 1), ‖ψ x‖ ^ (p + 1))) +
            1 / (p + 1) * (u * (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖φ x‖ ^ (p + 1)) +
              v * (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖ψ x‖ ^ (p + 1))) := by
        apply add_le_add
        · apply add_le_add
          · exact mul_le_mul_of_nonneg_left hleft' hcoeff
          · exact mul_le_mul_of_nonneg_left hwindow' hcoeff'
        · exact mul_le_mul_of_nonneg_left hright' hcoeff
      _ = u * (1 / (p + 1) * (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖φ x‖ ^ (p + 1)) +
            (1 / (p + 1) - β) * (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) +
            1 / (p + 1) * (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖φ x‖ ^ (p + 1))) +
          v * (1 / (p + 1) * (∫ x in (x₀ - Real.pi * L)..(x₀ - 1), ‖ψ x‖ ^ (p + 1)) +
            (1 / (p + 1) - β) * (∫ x in (x₀ - 1)..(x₀ + 1), ‖ψ x‖ ^ (p + 1)) +
            1 / (p + 1) * (∫ x in (x₀ + 1)..(x₀ + Real.pi * L), ‖ψ x‖ ^ (p + 1))) := by ring
      _ = u * windowPotential p L β x₀ φ + v * windowPotential p L β x₀ ψ := by
        rw [← hφsplit, ← hψsplit]

private noncomputable def windowPowerPsi (p r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (max r 0 ^ (p + 1))

private lemma continuous_windowPowerPsi (p : ℝ) (hp : 1 < p) :
    Continuous (windowPowerPsi p) := by
  unfold windowPowerPsi
  exact ENNReal.continuous_ofReal.comp
    ((continuous_id.max continuous_const).rpow continuous_const
      (fun _ ↦ Or.inr (by linarith [hp])))

private lemma monotoneOn_windowPowerPsi (p : ℝ) (hp : 1 < p) :
    MonotoneOn (windowPowerPsi p) (Set.Ici 0) := by
  intro r hr s hs hrs
  unfold windowPowerPsi
  rw [max_eq_left hr, max_eq_left hs]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr hrs (by linarith))

private theorem windowGaussianMoment_lt_top (p : ℝ) (hp : 1 < p) :
    (∫⁻ s, windowPowerPsi p (Real.sqrt 2 * |s|) ∂gaussianReal 0 1) < ⊤ := by
  let q : ℝ := p + 1
  have hq : 0 ≤ q := by dsimp [q]; linarith
  let c : ℝ := Real.sqrt 2 ^ q
  let J : ℝ≥0∞ := ∫⁻ s, ENNReal.ofReal (|s| ^ q) ∂gaussianReal 0 1
  have hJ : J < ⊤ := by
    dsimp [J]
    exact lintegral_rpow_abs_gaussianReal_lt_top hq
  have hEq (s : ℝ) : windowPowerPsi p (Real.sqrt 2 * |s|) =
      ENNReal.ofReal c * ENNReal.ofReal (|s| ^ q) := by
    dsimp [windowPowerPsi, c, q]
    rw [max_eq_left (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)),
      Real.mul_rpow (Real.sqrt_nonneg _) (abs_nonneg _)]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ Real.sqrt 2 ^ (p + 1))]
  calc
    ∫⁻ s, windowPowerPsi p (Real.sqrt 2 * |s|) ∂gaussianReal 0 1 =
        ∫⁻ s, ENNReal.ofReal c * ENNReal.ofReal (|s| ^ q) ∂gaussianReal 0 1 := by
      apply lintegral_congr
      exact hEq
    _ = ENNReal.ofReal c * J := by
      rw [lintegral_const_mul _ (by fun_prop)]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hJ

private theorem ofReal_intervalPower_eq_lintegral (p x₀ : ℝ) (hp : 1 < p)
    (φ : C(ℝ, ℂ)) :
    ENNReal.ofReal (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) =
      ∫⁻ x in Set.Ioc (x₀ - 1) (x₀ + 1), ENNReal.ofReal (‖φ x‖ ^ (p + 1)) ∂volume := by
  have hcont : Continuous (fun x : ℝ ↦ ‖φ x‖ ^ (p + 1)) :=
    (continuous_norm.comp φ.continuous).rpow_const (fun _ ↦ Or.inr (by linarith))
  have hab : x₀ - 1 ≤ x₀ + 1 := by linarith
  have hfi : IntervalIntegrable (fun x : ℝ ↦ ‖φ x‖ ^ (p + 1)) volume (x₀ - 1) (x₀ + 1) :=
    hcont.intervalIntegrable _ _
  rw [intervalIntegral.integral_of_le hab]
  exact ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hfi)
    (ae_of_all _ fun _ ↦ by positivity)

/-- Brascamp–Lieb route (Deviation 14): `E_ν F ≤ M_p` for `F = ∫_{x₀-1}^{x₀+1} |φ|^{p+1}`, in
unnormalized form. -/
theorem lintegral_window_mul_exp_le (p : ℝ) (hp : 1 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ β : ℝ, 0 ≤ β → β ≤ 1 / (p + 1) → ∀ L : ℝ, 10 ≤ L → ∀ x₀ : ℝ,
      ∫⁻ φ, ENNReal.ofReal (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) *
          ENNReal.ofReal (Real.exp (-windowPotential p L β x₀ φ)) ∂gff L ≤
        ENNReal.ofReal M *
          ∫⁻ φ, ENNReal.ofReal (Real.exp (-windowPotential p L β x₀ φ)) ∂gff L := by
  let Ψ : ℝ → ℝ≥0∞ := windowPowerPsi p
  let G : ℝ≥0∞ := ∫⁻ s, Ψ (Real.sqrt 2 * |s|) ∂gaussianReal 0 1
  have hGtop : G < ⊤ := by
    dsimp [G, Ψ]
    exact windowGaussianMoment_lt_top p hp
  let M : ℝ := 4 * G.toReal + 1
  have hMpos : 0 < M := by
    dsimp [M]
    positivity
  have hGtoReal : ENNReal.ofReal G.toReal = G := ENNReal.ofReal_toReal (ne_of_lt hGtop)
  have hMbound : 4 * G ≤ ENNReal.ofReal M := by
    calc
      4 * G = ENNReal.ofReal (4 * G.toReal) := by
        rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (4 : ℝ)), hGtoReal]
        norm_num
      _ ≤ ENNReal.ofReal M := ENNReal.ofReal_le_ofReal (by dsimp [M]; linarith)
  refine ⟨M, hMpos, ?_⟩
  intro β hβ0 hβ L hL x₀
  have hLpos : 0 < L := by linarith
  let := isProbabilityMeasure_gff L hLpos
  let W : C(ℝ, ℂ) → ℝ := windowPotential p L β x₀
  have hWc : Continuous W := continuous_windowPotential p L β x₀ hp
  have hWconv : ConvexOn ℝ {φ : C(ℝ, ℂ) | Function.Periodic (⇑φ) (2 * Real.pi * L)} W :=
    convexOn_windowPotential p L β x₀ hp hL hβ0 hβ
  have hWe : ∀ φ, W (-φ) = W φ := fun φ ↦ windowPotential_neg p L β x₀ φ
  let w : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦ ENNReal.ofReal (Real.exp (-W φ))
  let Z : ℝ≥0∞ := ∫⁻ φ, w φ ∂gff L
  have hwc : Continuous w := ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp hWc.neg)
  have hΨc : Continuous Ψ := continuous_windowPowerPsi p hp
  have hΨmono : MonotoneOn Ψ (Set.Ici 0) := monotoneOn_windowPowerPsi p hp
  have hpoint (x : ℝ) :
      ∫⁻ φ, Ψ ‖φ x‖ * w φ ∂gff L ≤ 2 * Z * G := by
    have hcomp := lintegral_gff_comparison L hLpos W hWc hWconv hWe
      (fun φ : C(ℝ, ℂ) ↦ φ x) (continuous_eval_const x).continuousOn (gffCoeff L x)
      (fun M g ↦ by simpa using gffPartialSum_apply_eq_sum L g M x) 1
      (fun M ↦ sum_norm_gffCoeff_sq_le L (by linarith) x M) Ψ hΨc hΨmono
    simpa [W, w, Z, G] using hcomp
  let I : Set ℝ := Set.Ioc (x₀ - 1) (x₀ + 1)
  let H : C(ℝ, ℂ) → ℝ → ℝ≥0∞ := fun φ x ↦ Ψ ‖φ x‖ * w φ
  have hHmeas : Measurable (Function.uncurry H) := by
    change Measurable (fun z : C(ℝ, ℂ) × ℝ ↦ Ψ ‖z.1 z.2‖ * w z.1)
    fun_prop
  have hI : volume I = 2 := by
    dsimp [I]
    rw [Real.volume_Ioc]
    have hlen : (x₀ + 1) - (x₀ - 1) = (2 : ℝ) := by ring
    rw [hlen]
    norm_num
  have hinner (φ : C(ℝ, ℂ)) :
      ENNReal.ofReal (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) * w φ =
        ∫⁻ x in I, H φ x ∂volume := by
    rw [ofReal_intervalPower_eq_lintegral p x₀ hp φ]
    calc
      (∫⁻ x in I, ENNReal.ofReal (‖φ x‖ ^ (p + 1)) ∂volume) * w φ =
          w φ * ∫⁻ x in I, ENNReal.ofReal (‖φ x‖ ^ (p + 1)) ∂volume := mul_comm _ _
      _ = ∫⁻ x in I, w φ * ENNReal.ofReal (‖φ x‖ ^ (p + 1)) ∂volume := by
        symm
        exact lintegral_const_mul (w φ) (by fun_prop)
      _ = ∫⁻ x in I, H φ x ∂volume := by
        apply lintegral_congr
        intro x
        dsimp [H, Ψ, windowPowerPsi]
        rw [max_eq_left (norm_nonneg (φ x))]
        exact mul_comm _ _
  calc
    ∫⁻ φ, ENNReal.ofReal (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) *
        ENNReal.ofReal (Real.exp (-windowPotential p L β x₀ φ)) ∂gff L =
        ∫⁻ φ, ∫⁻ x in I, H φ x ∂volume ∂gff L := by
      apply lintegral_congr
      intro φ
      exact hinner φ
    _ = ∫⁻ x in I, ∫⁻ φ, H φ x ∂gff L ∂volume :=
      lintegral_lintegral_swap hHmeas.aemeasurable
    _ ≤ ∫⁻ x in I, 2 * Z * G ∂volume := by
      apply lintegral_mono
      intro x
      exact hpoint x
    _ = 4 * Z * G := by
      rw [setLIntegral_const, hI]
      ring
    _ ≤ ENNReal.ofReal M * Z := by
      calc
        4 * Z * G = (4 * G) * Z := by ac_rfl
        _ ≤ ENNReal.ofReal M * Z := by gcongr

/-- `measure:prop-moments` (lines 497–502) by the Brascamp–Lieb route (Deviation 14), for every
window `[x₀ - 1, x₀ + 1]` (the source states `x₀ = 0`; the window form is the source's (3.16),
line 716). -/
theorem lintegral_exp_window_gibbs_le (p : ℝ) (hp : 1 < p) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ : β < 1 / (p + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 10 ≤ L → ∀ x₀ : ℝ,
      ∫⁻ φ, ENNReal.ofReal
          (Real.exp (β * ∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)))
          ∂gibbs p L ≤ ENNReal.ofReal C := by
  obtain ⟨M, hMpos, hM⟩ := lintegral_window_mul_exp_le p hp
  let C : ℝ := 2 * Real.exp (2 * β * M)
  have hCpos : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨C, hCpos, ?_⟩
  intro L hL x₀
  have hLpos : 0 < L := by linarith
  let := isProbabilityMeasure_gff L hLpos
  obtain ⟨hprob, Z₀, hZ₀pos, _, _, hden⟩ := gibbs_characterization p L hp hLpos
  let := hprob
  let F : C(ℝ, ℂ) → ℝ := fun φ ↦ ∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)
  let W : C(ℝ, ℂ) → ℝ := windowPotential p L β x₀
  let wW : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦ ENNReal.ofReal (Real.exp (-W φ))
  let wV : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦
    ENNReal.ofReal (Real.exp (-gibbsPotential p L φ))
  let eβ : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦ ENNReal.ofReal (Real.exp (β * F φ))
  let U : ℝ≥0∞ := ∫⁻ φ, wW φ ∂gff L
  let V : ℝ≥0∞ := ∫⁻ φ, wV φ ∂gff L
  let a : ℝ≥0∞ := ENNReal.ofReal Z₀⁻¹
  let S : Set C(ℝ, ℂ) := {φ | F φ ≤ 2 * M}
  let c : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * M))
  have hFcont : Continuous F := continuous_intervalPower p (x₀ - 1) (x₀ + 1) hp
  have hWcont : Continuous W := continuous_windowPotential p L β x₀ hp
  have hwWcont : Continuous wW := ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp hWcont.neg)
  have hwVcont : Continuous wV := ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_gibbsPotential p L hp).neg)
  have heβcont : Continuous eβ := ENNReal.continuous_ofReal.comp
    (Real.continuous_exp.comp (continuous_const.mul hFcont))
  have hUle : U ≤ 1 := by
    have hWconv := convexOn_windowPotential p L β x₀ hp hL hβ0 hβ.le
    have hWe : ∀ φ, W (-φ) = W φ := fun φ ↦ windowPotential_neg p L β x₀ φ
    have hWnonneg (φ : C(ℝ, ℂ))
        (hφ : Function.Periodic (⇑φ) (2 * Real.pi * L)) : 0 ≤ W φ := by
      rcases hWconv with ⟨_, hWconvFun⟩
      have hneg : Function.Periodic (⇑(-φ)) (2 * Real.pi * L) := by
        intro x
        simp [hφ x]
      have hmid : (1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • (-φ) = 0 := by
        ext x
        simp
      have hconv := @hWconvFun φ hφ (-φ) hneg (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num)
      have hWzero : W 0 = 0 := by
        simp [W, windowPotential, gibbsPotential, Real.zero_rpow, (by linarith : p + 1 ≠ 0)]
      calc
        0 = W 0 := by rw [hWzero]
        _ = W ((1 / 2 : ℝ) • φ + (1 / 2 : ℝ) • (-φ)) := by rw [hmid]
        _ ≤ (1 / 2 : ℝ) • W φ + (1 / 2 : ℝ) • W (-φ) := hconv
        _ = W φ := by rw [hWe φ]; ring
    have hWae : ∀ᵐ φ ∂gff L, 0 ≤ W φ := by
      filter_upwards [ae_periodic_gff L hLpos] with φ hφ
      exact hWnonneg φ hφ
    have hwWle : wW ≤ᵐ[gff L] 1 := by
      filter_upwards [hWae] with φ hφ
      calc
        wW φ = ENNReal.ofReal (Real.exp (-W φ)) := rfl
        _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal <| by
          exact (Real.exp_le_one_iff).2 (by linarith)
        _ = 1 := by norm_num
    calc
      U ≤ ∫⁻ φ, (1 : ℝ≥0∞) ∂gff L := lintegral_mono_ae hwWle
      _ = 1 := by simp
  have hUtop : U < ⊤ := lt_of_le_of_lt hUle (by norm_num)
  have hFnonneg (φ : C(ℝ, ℂ)) : 0 ≤ F φ := by
    apply intervalIntegral.integral_nonneg_of_forall (by linarith : x₀ - 1 ≤ x₀ + 1)
    intro x
    positivity
  have hS : MeasurableSet S := by
    dsimp [S]
    exact measurableSet_le hFcont.measurable measurable_const
  have hfirst :
      ∫⁻ φ, ENNReal.ofReal (F φ) * wW φ ∂gff L ≤ ENNReal.ofReal M * U := by
    simpa [F, W, wW, U] using hM β hβ0 hβ.le L hL x₀
  have htilt (φ : C(ℝ, ℂ)) : eβ φ * wV φ = wW φ := by
    calc
      eβ φ * wV φ = ENNReal.ofReal
          (Real.exp (β * F φ) * Real.exp (-gibbsPotential p L φ)) := by
            dsimp [eβ, wV]
            rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]
      _ = ENNReal.ofReal (Real.exp (β * F φ + -gibbsPotential p L φ)) := by
            rw [← Real.exp_add]
      _ = wW φ := by
            have harg : β * F φ + -gibbsPotential p L φ = -windowPotential p L β x₀ φ := by
              simp [F, windowPotential]
              ring
            simp [wW, W, harg]
  have hdens (φ : C(ℝ, ℂ)) :
      ENNReal.ofReal (Z₀⁻¹ * Real.exp (-gibbsPotential p L φ)) = a * wV φ := by
    dsimp [a, wV]
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hZ₀pos.le)]
  have hdensityCont : Continuous (fun φ : C(ℝ, ℂ) ↦
      ENNReal.ofReal (Z₀⁻¹ * Real.exp (-gibbsPotential p L φ))) := by
    exact ENNReal.continuous_ofReal.comp
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_gibbsPotential p L hp).neg))
  have hnorm : a * V = 1 := by
    calc
      a * V = ∫⁻ φ, a * wV φ ∂gff L := by
        dsimp [V]
        rw [lintegral_const_mul a hwVcont.measurable]
      _ = gibbs p L Set.univ := by
        rw [hden, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
        simp_rw [hdens]
      _ = 1 := measure_univ
  have hmoment :
      ∫⁻ φ, eβ φ ∂gibbs p L = a * U := by
    calc
      ∫⁻ φ, eβ φ ∂gibbs p L =
          ∫⁻ φ, ENNReal.ofReal (Z₀⁻¹ * Real.exp (-gibbsPotential p L φ)) * eβ φ ∂gff L := by
            rw [hden, lintegral_withDensity_eq_lintegral_mul₀]
            · rfl
            · exact hdensityCont.measurable.aemeasurable
            · exact heβcont.measurable.aemeasurable
      _ = ∫⁻ φ, a * (eβ φ * wV φ) ∂gff L := by
            apply lintegral_congr
            intro φ
            rw [hdens]
            ac_rfl
      _ = a * U := by
            calc
              _ = a * ∫⁻ φ, eβ φ * wV φ ∂gff L :=
                lintegral_const_mul a (by fun_prop)
              _ = a * U := by
                congr 1
                apply lintegral_congr
                exact htilt
  have hratio (φ : C(ℝ, ℂ)) :
      ENNReal.ofReal (F φ / (2 * M)) = c * ENNReal.ofReal (F φ) := by
    dsimp [c]
    rw [show F φ / (2 * M) = (1 / (2 * M)) * F φ by ring,
      ENNReal.ofReal_mul (by positivity)]
  let lowW : C(ℝ, ℂ) → ℝ≥0∞ := S.indicator wW
  have hsplitPoint (φ : C(ℝ, ℂ)) :
      wW φ ≤ lowW φ +
        ENNReal.ofReal (F φ / (2 * M)) * wW φ := by
    by_cases hφ : F φ ≤ 2 * M
    · have hmem : φ ∈ S := by simpa [S] using hφ
      have hlow_eq : lowW φ = wW φ := by simp [lowW, hmem]
      rw [hlow_eq]
      exact le_add_of_nonneg_right (by positivity)
    · have hratio' : 1 ≤ F φ / (2 * M) :=
        (le_div_iff₀ (by positivity : 0 < 2 * M)).2 (by
          have hlt : 2 * M < F φ := lt_of_not_ge hφ
          nlinarith)
      have hfactor : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F φ / (2 * M)) := by
        simpa using ENNReal.ofReal_le_ofReal hratio'
      have hnot : φ ∉ S := by simpa [S] using hφ
      have hzero : lowW φ = 0 := by simp [lowW, hnot]
      rw [hzero, zero_add]
      calc
        wW φ = 1 * wW φ := by simp
        _ ≤ ENNReal.ofReal (F φ / (2 * M)) * wW φ := by gcongr
  have hscaledMoment :
      ∫⁻ φ, ENNReal.ofReal (F φ / (2 * M)) * wW φ ∂gff L =
        c * ∫⁻ φ, ENNReal.ofReal (F φ) * wW φ ∂gff L := by
    calc
      _ = ∫⁻ φ, c * (ENNReal.ofReal (F φ) * wW φ) ∂gff L := by
        apply lintegral_congr
        intro φ
        rw [hratio φ]
        ac_rfl
      _ = _ := lintegral_const_mul c (by fun_prop)
  let hlow : ℝ≥0∞ := ∫⁻ φ, lowW φ ∂gff L
  have hsplitInt : U ≤ hlow + c * ∫⁻ φ, ENNReal.ofReal (F φ) * wW φ ∂gff L := by
    calc
      U = ∫⁻ φ, wW φ ∂gff L := rfl
      _ ≤ ∫⁻ φ, lowW φ +
            ENNReal.ofReal (F φ / (2 * M)) * wW φ ∂gff L := lintegral_mono hsplitPoint
      _ = hlow + ∫⁻ φ, ENNReal.ofReal (F φ / (2 * M)) * wW φ ∂gff L := by
            rw [lintegral_add_left (hwWcont.measurable.indicator hS)]
      _ = _ := by rw [hscaledMoment]
  have hhalfcoef : c * ENNReal.ofReal M = ENNReal.ofReal (1 / 2 : ℝ) := by
    dsimp [c]
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (1 / (2 * M) : ℝ))]
    congr 1
    field_simp
  have hhalf : U ≤ hlow + ENNReal.ofReal (1 / 2 : ℝ) * U := by
    calc
      U ≤ hlow + c * ∫⁻ φ, ENNReal.ofReal (F φ) * wW φ ∂gff L := hsplitInt
      _ ≤ hlow + c * (ENNReal.ofReal M * U) := by
        gcongr
      _ = hlow + ENNReal.ofReal (1 / 2 : ℝ) * U := by
        rw [← mul_assoc, hhalfcoef]
  have hhalfsum : ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    norm_num
  have hdouble : U + U ≤ (hlow + hlow) + U := by
    calc
      U + U ≤ (hlow + ENNReal.ofReal (1 / 2 : ℝ) * U) +
          (hlow + ENNReal.ofReal (1 / 2 : ℝ) * U) := add_le_add hhalf hhalf
      _ = (hlow + hlow) + U := by
        calc
          _ = hlow + hlow +
              (ENNReal.ofReal (1 / 2 : ℝ) * U + ENNReal.ofReal (1 / 2 : ℝ) * U) := by ac_rfl
          _ = hlow + hlow +
              ((ENNReal.ofReal (1 / 2 : ℝ) + ENNReal.ofReal (1 / 2 : ℝ)) * U) := by
                rw [← add_mul]
          _ = _ := by rw [hhalfsum, one_mul]
  have hUlow : U ≤ hlow + hlow :=
    (ENNReal.add_le_add_iff_right (ne_of_lt hUtop)).mp hdouble
  have hlowV : hlow ≤ ENNReal.ofReal (Real.exp (2 * β * M)) * V := by
    have hpointLow (φ : C(ℝ, ℂ)) :
        lowW φ ≤ ENNReal.ofReal (Real.exp (2 * β * M)) * wV φ := by
      by_cases hφ : φ ∈ S
      · have hlowφ : F φ ≤ 2 * M := hφ
        have hexp : Real.exp (β * F φ) ≤ Real.exp (2 * β * M) := by
          apply Real.exp_le_exp.mpr
          calc
            β * F φ ≤ β * (2 * M) := mul_le_mul_of_nonneg_left hlowφ hβ0
            _ = 2 * β * M := by ring
        have hwle : wW φ ≤ ENNReal.ofReal (Real.exp (2 * β * M)) * wV φ := by
          calc
            wW φ = eβ φ * wV φ := (htilt φ).symm
            _ ≤ ENNReal.ofReal (Real.exp (2 * β * M)) * wV φ := by
              dsimp [eβ]
              gcongr
        simpa [lowW, S, hφ] using hwle
      · simp [lowW, S, hφ]
    calc
      hlow ≤ ∫⁻ φ, ENNReal.ofReal (Real.exp (2 * β * M)) * wV φ ∂gff L :=
        lintegral_mono hpointLow
      _ = ENNReal.ofReal (Real.exp (2 * β * M)) * V :=
        lintegral_const_mul _ (by fun_prop)
  have hCenn :
      ENNReal.ofReal (Real.exp (2 * β * M)) + ENNReal.ofReal (Real.exp (2 * β * M)) =
        ENNReal.ofReal C := by
    rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]
    congr 1
    dsimp [C]
    ring
  have hUbound : U ≤ ENNReal.ofReal C * V := by
    calc
      U ≤ hlow + hlow := hUlow
      _ ≤ (ENNReal.ofReal (Real.exp (2 * β * M)) * V) +
          (ENNReal.ofReal (Real.exp (2 * β * M)) * V) := add_le_add hlowV hlowV
      _ = ENNReal.ofReal C * V := by
        rw [← add_mul, hCenn]
  have hmomentBound : a * U ≤ ENNReal.ofReal C := by
    calc
      a * U ≤ a * (ENNReal.ofReal C * V) := by gcongr
      _ = ENNReal.ofReal C * (a * V) := by ac_rfl
      _ = ENNReal.ofReal C := by rw [hnorm]; simp
  calc
    ∫⁻ φ, ENNReal.ofReal (Real.exp (β * F φ)) ∂gibbs p L = a * U := hmoment
    _ ≤ ENNReal.ofReal C := hmomentBound

/-- The tail on one window in the proof of Lemma 3.5 ((3.17), lines 718–721). -/
theorem gibbs_window_tail (p : ℝ) (hp : 1 < p) :
    ∃ β C : ℝ, 0 < β ∧ 0 < C ∧ ∀ L : ℝ, 10 ≤ L → ∀ x₀ t : ℝ, 0 ≤ t →
      gibbs p L {φ | β ^ (-1 / (p + 1)) * t ^ (1 / (p + 1)) ≤
          (∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ (p + 1)) ^ (1 / (p + 1))} ≤
        ENNReal.ofReal (C * Real.exp (-t)) := by
  let q : ℝ := p + 1
  let β : ℝ := 1 / (2 * q)
  have hqpos : 0 < q := by dsimp [q]; linarith
  have hqne : q ≠ 0 := ne_of_gt hqpos
  have hβpos : 0 < β := by dsimp [β]; positivity
  have hβ0 : 0 ≤ β := le_of_lt hβpos
  have hβsub : β < 1 / q := by
    dsimp [β]
    field_simp [ne_of_gt hqpos]
    norm_num
  obtain ⟨C, hCpos, hC⟩ := lintegral_exp_window_gibbs_le p hp β hβ0 hβsub
  refine ⟨β, C, hβpos, hCpos, ?_⟩
  intro L hL x₀ t ht
  let F : C(ℝ, ℂ) → ℝ := fun φ ↦
    ∫ x in (x₀ - 1)..(x₀ + 1), ‖φ x‖ ^ q
  let A : ℝ := β ^ (-1 / q) * t ^ (1 / q)
  let ε : ℝ≥0∞ := ENNReal.ofReal (Real.exp t)
  let X : C(ℝ, ℂ) → ℝ≥0∞ := fun φ ↦ ENNReal.ofReal (Real.exp (β * F φ))
  have hFcont : Continuous F := by
    exact continuous_intervalPower p (x₀ - 1) (x₀ + 1) hp
  have hXcont : Continuous X := by
    exact ENNReal.continuous_ofReal.comp
      (Real.continuous_exp.comp (continuous_const.mul hFcont))
  have hFnonneg (φ : C(ℝ, ℂ)) : 0 ≤ F φ := by
    apply intervalIntegral.integral_nonneg_of_forall (by linarith : x₀ - 1 ≤ x₀ + 1)
    intro x
    positivity
  have hApow : A = β ^ (-1 / q) * t ^ (1 / q) := rfl
  have hA_nonneg : 0 ≤ A := by
    rw [hApow]
    exact mul_nonneg (Real.rpow_nonneg hβ0 _) (Real.rpow_nonneg ht _)
  have hA_pow : A ^ q = t / β := by
    rw [hApow, Real.mul_rpow (Real.rpow_nonneg hβ0 _) (Real.rpow_nonneg ht _)]
    rw [← Real.rpow_mul hβ0 (-1 / q) q, ← Real.rpow_mul ht (1 / q) q]
    have hleft : (-1 / q) * q = -1 := by
      field_simp [ne_of_gt hqpos]
    have hright : (1 / q) * q = 1 := by
      field_simp [ne_of_gt hqpos]
    rw [hleft, hright, Real.rpow_neg_one, Real.rpow_one]
    ring
  have hthreshold (φ : C(ℝ, ℂ))
      (hφ : A ≤ F φ ^ (1 / q)) : t ≤ β * F φ := by
    have hφ' : A ≤ F φ ^ q⁻¹ := by simpa [one_div] using hφ
    have hpowers : A ^ q ≤ F φ :=
      (Real.le_rpow_inv_iff_of_pos hA_nonneg (hFnonneg φ) hqpos).mp hφ'
    rw [hA_pow] at hpowers
    calc
      t = β * (t / β) := by field_simp [ne_of_gt hβpos]
      _ ≤ β * F φ := mul_le_mul_of_nonneg_left hpowers hβ0
  have hεpos : 0 < ε := by
    dsimp [ε]
    rw [ENNReal.ofReal_pos]
    exact Real.exp_pos t
  have hεne : ε ≠ 0 := ne_of_gt hεpos
  have hεtop : ε ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmarkovSet :
      {φ : C(ℝ, ℂ) | A ≤ F φ ^ (1 / q)} ⊆ {φ | ε ≤ X φ} := by
    intro φ hφ
    change ENNReal.ofReal (Real.exp t) ≤
      ENNReal.ofReal (Real.exp (β * F φ))
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (hthreshold φ hφ))
  have hmoment : ∫⁻ φ, X φ ∂gibbs p L ≤ ENNReal.ofReal C := by
    simpa [X, F, q] using hC L hL x₀
  calc
    gibbs p L {φ | A ≤ F φ ^ (1 / q)} ≤ gibbs p L {φ | ε ≤ X φ} :=
      measure_mono hmarkovSet
    _ ≤ (∫⁻ φ, X φ ∂gibbs p L) / ε :=
      meas_ge_le_lintegral_div hXcont.measurable.aemeasurable hεne hεtop
    _ ≤ ENNReal.ofReal C / ε := ENNReal.div_le_div_right hmoment ε
    _ = ENNReal.ofReal (C * Real.exp (-t)) := by
      rw [show ε = ENNReal.ofReal (Real.exp t) by rfl,
        ← ENNReal.ofReal_div_of_pos (Real.exp_pos t)]
      congr 1
      rw [Real.exp_neg]
      field_simp

end InfiniteVolume
