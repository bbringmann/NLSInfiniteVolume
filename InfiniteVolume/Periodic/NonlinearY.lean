module

public import InfiniteVolume.Periodic.Sobolev
public import InfiniteVolume.NLS.Nonlinearity
public import InfiniteVolume.Periodic.SpaceY

import InfiniteVolume.Periodic.NonlinearEstimates
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Nonlinear estimates in the periodic space `Y`

Finite Fourier sums give almost-everywhere strong measurability of the nonlinear term.
The pointwise Sobolev estimates and time Hölder inequalities give its integral bounds.
Dyadic projections converge in the same integral norm by dominated convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- `θ = 1 - (p-1)/8` (§1.1). -/
noncomputable def theta (p : ℝ) : ℝ := 1 - (p - 1) / 8

/-- `Q F(f)` as an element of `H^σ`, `Q` the Fourier projection onto the modes `Λ` (`Λ = univ`:
`Q = Id`; `Λ = S_N`: `Q = P_N`). Junk value `0` when `QF(f) ∉ H^σ` (a null set of times in every
use, Lemma 4.4(a)). -/
noncomputable def nonlinH (p L : ℝ) (Λ : Set ℤ) (f : ℝ → ℂ) : Hsig :=
  ofCoeff L (Λ.indicator fun k ↦ coeff L k fun x ↦ nlsNonlin p (f x))

end InfiniteVolume.Periodic

end

public section

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace InfiniteVolume.Periodic

private theorem weighted_hcoeff_aux (L : ℝ) (v : Hsig) (k : ℤ) :
    ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * hcoeff L v k = v k := by
  have hj : 0 < jp ((k : ℝ) / L) := by unfold jp; positivity
  unfold hcoeff
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add hj, add_neg_cancel,
    Real.rpow_zero, Complex.ofReal_one, one_mul]

private theorem ofCoeff_eq_aux (L : ℝ) (c : ℤ → ℂ) (v : Hsig)
    (hc : ∀ k, hcoeff L v k = c k) : ofCoeff L c = v := by
  have he : (fun k : ℤ ↦ ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * c k) = v := by
    funext k
    rw [← hc k, weighted_hcoeff_aux]
  have hm : Memℓp (fun k : ℤ ↦ ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * c k) 2 := by
    rw [he]
    exact lp.memℓp v
  unfold ofCoeff
  rw [dite_eq_left hm]
  exact Subtype.ext he

private theorem weighted_enorm_sq_aux (L : ℝ) (k : ℤ) (c : ℂ) :
    ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖c‖ₑ ^ 2 =
      ‖((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * c‖ₑ ^ 2 := by
  have hj : 0 < jp ((k : ℝ) / L) := by unfold jp; positivity
  rw [← ofReal_norm, ← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hj _),
    ENNReal.ofReal_mul (Real.rpow_nonneg hj.le _), mul_pow,
    ← ENNReal.ofReal_pow (Real.rpow_nonneg hj.le _),
    ← Real.rpow_mul_natCast hj.le]
  norm_num only [Nat.cast_ofNat]
  rw [mul_comm sigma (2 : ℝ)]

private theorem sobolevNorm_eq_enorm_aux (L : ℝ) (f : ℝ → ℂ) (v : Hsig)
    (hc : ∀ k, coeff L k f = hcoeff L v k) : sobolevNorm L sigma f = ‖v‖ₑ := by
  have hs : Summable (fun k : ℤ ↦ ‖v k‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.memℓp v).summable (by norm_num)
  have hn : ‖v‖ ^ 2 = ∑' k : ℤ, ‖v k‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  unfold sobolevNorm
  simp_rw [hc, weighted_enorm_sq_aux, weighted_hcoeff_aux, ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ sq_nonneg ‖v k‖) hs, ← hn,
    ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

private noncomputable def maskH_aux (Λ : Set ℤ) : Hsig →L[ℂ] Hsig :=
  diagMul (Λ.indicator (fun _ ↦ 1)) (by
    intro k
    classical
    by_cases hk : k ∈ Λ
    · rw [Set.indicator_of_mem hk, norm_one]
    · rw [Set.indicator_of_notMem hk, norm_zero]; norm_num)

private theorem hcoeff_maskH_aux (L : ℝ) (Λ : Set ℤ) (v : Hsig) (k : ℤ) :
    hcoeff L (maskH_aux Λ v) k = Λ.indicator (hcoeff L v) k := by
  classical
  change _ * (Λ.indicator (fun _ ↦ (1 : ℂ)) k * v k) = _
  by_cases hk : k ∈ Λ
  · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, one_mul]
    rfl
  · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk, zero_mul, mul_zero]

private theorem norm_maskH_aux (Λ : Set ℤ) (v : Hsig) : ‖maskH_aux Λ v‖ ≤ ‖v‖ := by
  classical
  apply lp.norm_mono (by norm_num)
  intro k
  change ‖Λ.indicator (fun _ ↦ (1 : ℂ)) k * v k‖ ≤ ‖v k‖
  by_cases hk : k ∈ Λ
  · rw [Set.indicator_of_mem hk, one_mul]
  · rw [Set.indicator_of_notMem hk, zero_mul, norm_zero]; exact norm_nonneg _

private theorem nonlinH_of_finite_aux {p L : ℝ} (Λ : Set ℤ) (f : ℝ → ℂ)
    (hf : sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x)) < ⊤) :
    (∀ k, hcoeff L (nonlinH p L Λ f) k =
      Λ.indicator (fun j ↦ coeff L j fun x ↦ nlsNonlin p (f x)) k) ∧
    ‖nonlinH p L Λ f‖ₑ ≤ sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x)) := by
  let v := toHsig L (fun x ↦ nlsNonlin p (f x))
  have hv := toHsig_spec L (fun x ↦ nlsNonlin p (f x)) hf
  have he : nonlinH p L Λ f = maskH_aux Λ v := by
    apply ofCoeff_eq_aux
    intro k
    rw [hcoeff_maskH_aux]
    exact congrArg (fun c : ℤ → ℂ ↦ Λ.indicator c k) (funext hv.1)
  rw [he]
  refine ⟨?_, ?_⟩
  · intro k
    rw [hcoeff_maskH_aux]
    exact congrArg (fun c : ℤ → ℂ ↦ Λ.indicator c k) (funext hv.1)
  · rw [← hv.2, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_maskH_aux Λ v)

private theorem supNorm_bounded_aux (f : ℝ →ᵇ ℂ) : supNorm f = ‖f‖ₑ :=
  f.enorm_eq_iSup_enorm.symm

private theorem continuous_coeff_nonlin_aux {p : ℝ} (hp : 3 ≤ p) (L : ℝ) (k : ℤ) :
    Continuous (fun f : ℝ →ᵇ ℂ ↦ coeff L k fun x ↦ nlsNonlin p (f x)) := by
  let F : C(ℂ, ℂ) := ⟨nlsNonlin p, continuous_nlsNonlin p (by linarith)⟩
  have hc : Continuous (fun f : ℝ →ᵇ ℂ ↦ F.comp f.toContinuousMap) :=
    ContinuousMap.continuous_of_continuous_uncurry _ (F.continuous.comp continuous_eval)
  exact (continuous_coeff L k).comp hc

private theorem nonlinear_finite_ae_aux {p L a b : ℝ} (hp : 3 ≤ p) (hL : 0 < L)
    {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ} (hrep : IsYRep L (Set.Icc a b) u w) :
    ∀ᵐ s ∂(volume.restrict (Set.Icc a b)),
      sobolevNorm L sigma (fun x ↦ nlsNonlin p (w s x)) < ⊤ := by
  obtain ⟨C, _, hC⟩ := sobolevNorm_nlsNonlin_le p hp
  filter_upwards [hrep.2.2.2.2] with s hs
  have he := sobolevNorm_eq_enorm_aux L (w s) (u s) hs
  have hb := (hC L hL (w s) (w s).continuous (hrep.2.1 s)).2
  rw [he, supNorm_bounded_aux] at hb
  apply hb.trans_lt
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) (by finiteness))) (by finiteness)

/-- Nonlinear terms are measurable in `Hsig`, with the expected coefficients almost everywhere. -/
theorem IsYRep.aestronglyMeasurable_nonlinH {p L a b : ℝ} (hp : 3 ≤ p) (hL : 0 < L)
    (Λ : Set ℤ) {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ} (hrep : IsYRep L (Set.Icc a b) u w) :
    AEStronglyMeasurable (fun s ↦ nonlinH p L Λ (w s)) (volume.restrict (Set.Icc a b)) ∧
      ∀ᵐ s ∂(volume.restrict (Set.Icc a b)), ∀ k,
        hcoeff L (nonlinH p L Λ (w s)) k =
          Λ.indicator (fun j ↦ coeff L j fun x ↦ nlsNonlin p (w s x)) k := by
  classical
  let μ := volume.restrict (Set.Icc a b)
  let c := fun s k ↦ Λ.indicator (fun j ↦ coeff L j fun x ↦ nlsNonlin p (w s x)) k
  have hc (k : ℤ) : AEStronglyMeasurable (fun s ↦ c s k) μ := by
    by_cases hk : k ∈ Λ
    · simpa only [c, Set.indicator_of_mem hk] using
        (continuous_coeff_nonlin_aux hp L k).comp_aestronglyMeasurable hrep.2.2.1
    · simp only [c, Set.indicator_of_notMem hk]
      exact aestronglyMeasurable_const
  let v := fun (S : Finset ℤ) s ↦ ∑ k ∈ S,
    (c s k * ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ)) • (lp.single 2 k 1 : Hsig)
  have hv (S : Finset ℤ) : AEStronglyMeasurable (v S) μ := by
    have hh : AEStronglyMeasurable (∑ k ∈ S, fun s ↦
        (c s k * ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ)) • (lp.single 2 k 1 : Hsig)) μ := by
      apply Finset.aestronglyMeasurable_sum
      intro k hk
      exact ((hc k).mul_const _).smul_const _
    convert hh using 1
    funext s
    simp only [v, Finset.sum_apply]
  have hfinite := nonlinear_finite_ae_aux hp hL hrep
  have hcoeff : ∀ᵐ s ∂μ, ∀ k, hcoeff L (nonlinH p L Λ (w s)) k = c s k := by
    filter_upwards [hfinite] with s hs
    exact (nonlinH_of_finite_aux Λ (w s) hs).1
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hv ?_, hcoeff⟩
  filter_upwards [hcoeff] with s hs
  have hv' (S : Finset ℤ) : v S s = ∑ k ∈ S, lp.single 2 k ((nonlinH p L Λ (w s)) k) := by
    apply Finset.sum_congr rfl
    intro k hk
    rw [← hs k, mul_comm, weighted_hcoeff_aux, ← lp.single_smul, smul_eq_mul, mul_one]
  simp_rw [hv']
  exact lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) (nonlinH p L Λ (w s))

private theorem lintegral_power_time_aux {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {f : α → E}
    (hf : AEStronglyMeasurable f μ) {r : ℝ} (hr : 0 ≤ r) (hr8 : r ≤ 8) :
    ∫⁻ s, ‖f s‖ₑ ^ r ∂μ ≤ μ Set.univ ^ (1 - r / 8) * eLpNorm f 8 μ ^ r := by
  have hh := ENNReal.lintegral_mul_norm_pow_le
    (hf.enorm.pow_const (8 : ℝ)) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    (div_nonneg hr (by norm_num)) (by linarith : 0 ≤ 1 - r / 8)
    (by ring : r / 8 + (1 - r / 8) = 1)
  have h8 := eLpNorm_nnreal_pow_eq_lintegral (p := (8 : NNReal)) (by norm_num) hf
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at h8
  have he : (8 : ℝ) * (r / 8) = r := by ring
  simp only [ENNReal.one_rpow, mul_one, ← ENNReal.rpow_mul, he, lintegral_const,
    one_mul] at hh
  rw [← h8, ← ENNReal.rpow_mul, he, mul_comm] at hh
  exact hh

private theorem yNorm_finite_aux {L a b : ℝ} {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (h : IsYRep L (Set.Icc a b) u w) : yNorm (Set.Icc a b) u w < ⊤ := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h.1
  have hs : (⨆ t ∈ Set.Icc a b, ‖u t‖ₑ) ≤ ENNReal.ofReal B := by
    apply iSup_le
    intro t
    apply iSup_le
    intro ht
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hB t ht)
  exact ENNReal.add_lt_top.mpr ⟨hs.trans_lt ENNReal.ofReal_lt_top, h.2.2.2.1⟩

private theorem point_le_yNorm_aux {a b : ℝ} (u : ℝ → Hsig) (w : ℝ → ℝ →ᵇ ℂ)
    {t : ℝ} (ht : t ∈ Set.Icc a b) : ‖u t‖ₑ ≤ yNorm (Set.Icc a b) u w := by
  apply le_add_right
  exact le_iSup_of_le t (le_iSup_of_le ht le_rfl)

/-- The nonlinear term is integrable, with the interval-length and `Y`-norm factors of Lemma 4.4. -/
theorem lintegral_nonlinH_le (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ (a b : ℝ), a ≤ b → ∀ (Λ : Set ℤ) (u : ℝ → Hsig)
      (w : ℝ → ℝ →ᵇ ℂ), IsYRep L (Set.Icc a b) u w →
        IntegrableOn (fun s ↦ nonlinH p L Λ (w s)) (Set.Icc a b) ∧
        ∫⁻ s in Set.Icc a b, ‖nonlinH p L Λ (w s)‖ₑ ≤
          ENNReal.ofReal C * ENNReal.ofReal ((b - a) ^ theta p) *
            yNorm (Set.Icc a b) u w ^ p := by
  obtain ⟨C, hC, hb⟩ := sobolevNorm_nlsNonlin_le p hp3
  refine ⟨C, hC, ?_⟩
  intro L hL a b hab Λ u w hrep
  let μ := volume.restrict (Set.Icc a b)
  let Y := yNorm (Set.Icc a b) u w
  have hθ : 0 ≤ theta p := by unfold theta; linarith
  have hbound : (∫⁻ s, ‖nonlinH p L Λ (w s)‖ₑ ∂μ) ≤
      ENNReal.ofReal C * ENNReal.ofReal ((b - a) ^ theta p) * Y ^ p := by
    have hm : ∀ᵐ s ∂μ, ‖nonlinH p L Λ (w s)‖ₑ ≤
        ENNReal.ofReal C * ‖w s‖ₑ ^ (p - 1) * Y := by
      filter_upwards [nonlinear_finite_ae_aux hp3 hL hrep, hrep.2.2.2.2,
        ae_restrict_mem measurableSet_Icc] with s hsf hs hsi
      have hn := (nonlinH_of_finite_aux Λ (w s) hsf).2.trans
        (hb L hL (w s) (w s).continuous (hrep.2.1 s)).2
      rw [supNorm_bounded_aux, sobolevNorm_eq_enorm_aux L (w s) (u s) hs] at hn
      exact hn.trans (mul_le_mul' le_rfl (point_le_yNorm_aux u w hsi))
    have ht := lintegral_power_time_aux hrep.2.2.1 (by linarith : 0 ≤ p - 1)
      (by linarith : p - 1 ≤ 8)
    have hlen : μ Set.univ ^ (1 - (p - 1) / 8) =
        ENNReal.ofReal ((b - a) ^ theta p) := by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      exact ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) hθ
    rw [hlen] at ht
    calc
      _ ≤ ∫⁻ s, ENNReal.ofReal C * ‖w s‖ₑ ^ (p - 1) * Y ∂μ := lintegral_mono_ae hm
      _ = ENNReal.ofReal C * (∫⁻ s, ‖w s‖ₑ ^ (p - 1) ∂μ) * Y := by
        rw [lintegral_mul_const' _ _ (yNorm_finite_aux hrep).ne,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ((b - a) ^ theta p) * Y ^ (p - 1)) * Y := by
        gcongr
        exact ht.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow
          (show eLpNorm w 8 μ ≤ Y from le_add_left le_rfl) (by linarith)))
      _ = _ := by
        have he : Y ^ (p - 1) * Y = Y ^ p := by
          simpa only [sub_add_cancel, ENNReal.rpow_one] using
            (ENNReal.rpow_add_of_nonneg (x := Y) (p - 1) 1
              (by linarith) (by norm_num)).symm
        rw [mul_assoc, mul_assoc, he, ← mul_assoc]
  refine ⟨?_, hbound⟩
  refine ⟨(hrep.aestronglyMeasurable_nonlinH hp3 hL Λ).1,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  exact hbound.trans_lt (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
    (ENNReal.rpow_lt_top_of_nonneg (by linarith) (yNorm_finite_aux hrep).ne))

private theorem coeff_sub_aux (L : ℝ) (k : ℤ) (f g : ℝ → ℂ) (hf : Continuous f)
    (hg : Continuous g) : coeff L k (f - g) = coeff L k f - coeff L k g := by
  have he : f - g = f + (-1 : ℂ) • g := by
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul,
      sub_eq_add_neg]
  rw [he, coeff_add L k f ((-1 : ℂ) • g) hf (hg.const_smul (-1)), coeff_const_smul]
  ring

private theorem hcoeff_sub_aux (L : ℝ) (u v : Hsig) (k : ℤ) :
    hcoeff L (u - v) k = hcoeff L u k - hcoeff L v k := by
  change _ * (u k - v k) = _ * u k - _ * v k
  ring

private theorem nonlinH_sub_le_sobolev_aux {p L : ℝ} (Λ : Set ℤ) (f g : ℝ →ᵇ ℂ)
    (hp : 3 ≤ p)
    (hf : sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x)) < ⊤)
    (hg : sobolevNorm L sigma (fun x ↦ nlsNonlin p (g x)) < ⊤)
    (hfg : sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x) - nlsNonlin p (g x)) < ⊤) :
    ‖nonlinH p L Λ f - nonlinH p L Λ g‖ₑ ≤
      sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x) - nlsNonlin p (g x)) := by
  classical
  let v := toHsig L (fun x ↦ nlsNonlin p (f x) - nlsNonlin p (g x))
  have hv := toHsig_spec L _ hfg
  have hnf := (nonlinH_of_finite_aux Λ f hf).1
  have hng := (nonlinH_of_finite_aux Λ g hg).1
  have he : nonlinH p L Λ f - nonlinH p L Λ g = maskH_aux Λ v := by
    apply hsig_ext L
    intro k
    rw [hcoeff_sub_aux, hcoeff_maskH_aux, hnf k, hng k]
    by_cases hk : k ∈ Λ
    · rw [Set.indicator_of_mem hk, Set.indicator_of_mem hk, Set.indicator_of_mem hk,
        hv.1 k]
      exact (coeff_sub_aux L k (fun x ↦ nlsNonlin p (f x)) (fun x ↦ nlsNonlin p (g x))
        ((continuous_nlsNonlin p (by linarith)).comp f.continuous)
        ((continuous_nlsNonlin p (by linarith)).comp g.continuous)).symm
    · rw [Set.indicator_of_notMem hk, Set.indicator_of_notMem hk,
        Set.indicator_of_notMem hk, sub_self]
  rw [he, ← hv.2, ← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (norm_maskH_aux Λ v)

private theorem enorm_sum_norm_aux (f g : ℝ →ᵇ ℂ) :
    ‖(‖f‖ + ‖g‖ : ℝ)‖ₑ = ‖f‖ₑ + ‖g‖ₑ := by
  rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]

private theorem pointwise_sub_bound_aux {p L : ℝ} (hp3 : 3 ≤ p) (hL : 0 < L)
    {C : ℝ} (hC : ∀ L : ℝ, 0 < L → ∀ f g : ℝ → ℂ, Continuous f → Continuous g →
      Function.Periodic f (2 * Real.pi * L) → Function.Periodic g (2 * Real.pi * L) →
        sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x) - nlsNonlin p (g x)) ≤
          ENNReal.ofReal C * ((supNorm f + supNorm g) ^ (p - 1) * sobolevNorm L sigma (f - g) +
            (supNorm f + supNorm g) ^ (p - 2) *
              (sobolevNorm L sigma f + sobolevNorm L sigma g) * supNorm (f - g)))
    (Λ : Set ℤ) (u v : Hsig) (f g : ℝ →ᵇ ℂ)
    (hfper : Function.Periodic f (2 * Real.pi * L))
    (hgper : Function.Periodic g (2 * Real.pi * L))
    (hfc : ∀ k, coeff L k f = hcoeff L u k) (hgc : ∀ k, coeff L k g = hcoeff L v k)
    (hf : sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x)) < ⊤)
    (hg : sobolevNorm L sigma (fun x ↦ nlsNonlin p (g x)) < ⊤) :
    ‖nonlinH p L Λ f - nonlinH p L Λ g‖ₑ ≤ ENNReal.ofReal C *
      ((‖f‖ₑ + ‖g‖ₑ) ^ (p - 1) * ‖u - v‖ₑ +
        (‖f‖ₑ + ‖g‖ₑ) ^ (p - 2) * (‖u‖ₑ + ‖v‖ₑ) * ‖f - g‖ₑ) := by
  have hsub : ∀ k, coeff L k ((f : ℝ → ℂ) - g) = hcoeff L (u - v) k := by
    intro k
    rw [coeff_sub_aux L k f g f.continuous g.continuous, hfc, hgc, hcoeff_sub_aux]
  have hb := hC L hL f g f.continuous g.continuous hfper hgper
  rw [sobolevNorm_eq_enorm_aux L f u hfc, sobolevNorm_eq_enorm_aux L g v hgc,
    sobolevNorm_eq_enorm_aux L _ (u - v) hsub, supNorm_bounded_aux,
    supNorm_bounded_aux] at hb
  change _ ≤ ENNReal.ofReal C * ((‖f‖ₑ + ‖g‖ₑ) ^ (p - 1) * ‖u - v‖ₑ +
    (‖f‖ₑ + ‖g‖ₑ) ^ (p - 2) * (‖u‖ₑ + ‖v‖ₑ) * supNorm (f - g : ℝ →ᵇ ℂ)) at hb
  rw [supNorm_bounded_aux] at hb
  have hfg : sobolevNorm L sigma (fun x ↦ nlsNonlin p (f x) - nlsNonlin p (g x)) < ⊤ :=
    hb.trans_lt (by
      have hm : ‖f‖ₑ + ‖g‖ₑ < ⊤ := ENNReal.add_lt_top.mpr ⟨enorm_lt_top, enorm_lt_top⟩
      have h1 := ENNReal.rpow_lt_top_of_nonneg (by linarith : 0 ≤ p - 1) hm.ne
      have h2 := ENNReal.rpow_lt_top_of_nonneg (by linarith : 0 ≤ p - 2) hm.ne
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
        ⟨ENNReal.mul_lt_top h1 enorm_lt_top, ENNReal.mul_lt_top
          (ENNReal.mul_lt_top h2 (ENNReal.add_lt_top.mpr ⟨enorm_lt_top, enorm_lt_top⟩))
          enorm_lt_top⟩))
  exact (nonlinH_sub_le_sobolev_aux Λ f g hp3 hf hg hfg).trans hb

private theorem lintegral_mixed_time_aux {α E F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedAddCommGroup F] {μ : Measure α} {f : α → E} {g : α → F}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    {r : ℝ} (hr : 0 ≤ r) (hr8 : r + 1 ≤ 8) :
    ∫⁻ s, ‖f s‖ₑ ^ r * ‖g s‖ₑ ∂μ ≤
      μ Set.univ ^ (1 - (r + 1) / 8) * eLpNorm f 8 μ ^ r * eLpNorm g 8 μ := by
  let h : Fin 3 → α → ℝ≥0∞ := ![fun s ↦ ‖f s‖ₑ ^ (8 : ℝ),
    fun s ↦ ‖g s‖ₑ ^ (8 : ℝ), fun _ ↦ 1]
  let q : Fin 3 → ℝ := ![r / 8, 1 / 8, 1 - (r + 1) / 8]
  have hh := ENNReal.lintegral_prod_norm_pow_le (Finset.univ : Finset (Fin 3))
    (f := h) (p := q) (by
      intro i hi
      fin_cases i
      · exact hf.enorm.pow_const _
      · exact hg.enorm.pow_const _
      · exact aemeasurable_const)
    (by simp only [Fin.sum_univ_three, q, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
    (by
      intro i hi
      fin_cases i
      · exact div_nonneg hr (by norm_num)
      · norm_num [q]
      · change 0 ≤ 1 - (r + 1) / 8
        linarith)
  have hf8 := eLpNorm_nnreal_pow_eq_lintegral (p := (8 : NNReal)) (by norm_num) hf
  have hg8 := eLpNorm_nnreal_pow_eq_lintegral (p := (8 : NNReal)) (by norm_num) hg
  norm_num only [NNReal.coe_ofNat, ENNReal.coe_ofNat] at hf8 hg8
  have he : (8 : ℝ) * (r / 8) = r := by ring
  have he' : (8 : ℝ) * (1 / 8) = 1 := by norm_num
  simp only [Fin.prod_univ_three, h, q, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ENNReal.one_rpow,
    mul_one, ← ENNReal.rpow_mul, he, he', ENNReal.rpow_one, lintegral_const, one_mul] at hh
  rw [← hf8, ← hg8, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, he, he',
    ENNReal.rpow_one] at hh
  exact hh.trans_eq (by ac_rfl)

/-- The nonlinear difference estimate in `L¹` of time with values in `Hsig`. -/
theorem lintegral_nonlinH_sub_le (p : ℝ) (hp3 : 3 ≤ p) (hp5 : p ≤ 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℝ, 0 < L → ∀ (a b : ℝ), a ≤ b → ∀ (Λ : Set ℤ) (u v : ℝ → Hsig)
      (w w' : ℝ → ℝ →ᵇ ℂ), IsYRep L (Set.Icc a b) u w → IsYRep L (Set.Icc a b) v w' →
        ∫⁻ s in Set.Icc a b, ‖nonlinH p L Λ (w s) - nonlinH p L Λ (w' s)‖ₑ ≤
          ENNReal.ofReal C * ENNReal.ofReal ((b - a) ^ theta p) *
            (yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v w') ^ (p - 1) *
              yNorm (Set.Icc a b) (u - v) (w - w') := by
  obtain ⟨C, hC, hpoint⟩ := sobolevNorm_nlsNonlin_sub_le p hp3
  refine ⟨2 * C, by positivity, ?_⟩
  intro L hL a b hab Λ u v w z hu hv
  let μ := volume.restrict (Set.Icc a b)
  let M : ℝ → ℝ := fun s ↦ ‖w s‖ + ‖z s‖
  let Y := yNorm (Set.Icc a b) u w + yNorm (Set.Icc a b) v z
  let D := yNorm (Set.Icc a b) (u - v) (w - z)
  let T := ENNReal.ofReal ((b - a) ^ theta p)
  have hM : AEStronglyMeasurable M μ := hu.2.2.1.norm.add hv.2.2.1.norm
  have hW : AEStronglyMeasurable (w - z) μ := hu.2.2.1.sub hv.2.2.1
  have hY : Y < ⊤ := ENNReal.add_lt_top.mpr ⟨yNorm_finite_aux hu, yNorm_finite_aux hv⟩
  have hD : D < ⊤ := yNorm_finite_aux (hu.sub hv)
  have hMr (s : ℝ) : ‖M s‖ₑ = ‖w s‖ₑ + ‖z s‖ₑ := enorm_sum_norm_aux (w s) (z s)
  have hnorm : eLpNorm M 8 μ ≤ Y := by
    have hh := eLpNorm_add_le (μ := μ) (p := 8) (f := fun s ↦ ‖w s‖)
      (g := fun s ↦ ‖z s‖) (by norm_num)
    rw [eLpNorm_norm w hu.2.2.1, eLpNorm_norm z hv.2.2.1] at hh
    exact hh.trans (add_le_add (le_add_left le_rfl) (le_add_left le_rfl))
  have hlen : μ Set.univ ^ (1 - (p - 1) / 8) = T := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_rpow_of_nonneg (sub_nonneg.mpr hab) (by linarith)
  have hp := lintegral_power_time_aux hM (by linarith : 0 ≤ p - 1) (by linarith : p - 1 ≤ 8)
  rw [hlen] at hp
  have hp' : (∫⁻ s, ‖M s‖ₑ ^ (p - 1) ∂μ) ≤ T * Y ^ (p - 1) := by
    exact hp.trans (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hnorm (by linarith)))
  have hmix := lintegral_mixed_time_aux hM hW (by linarith : 0 ≤ p - 2)
    (by linarith : p - 2 + 1 ≤ 8)
  rw [show p - 2 + 1 = p - 1 by ring, hlen] at hmix
  have hmix' : (∫⁻ s, ‖M s‖ₑ ^ (p - 2) * ‖(w - z) s‖ₑ ∂μ) ≤ T * Y ^ (p - 2) * D := by
    exact hmix.trans (mul_le_mul' (mul_le_mul' le_rfl
      (ENNReal.rpow_le_rpow hnorm (by linarith))) (le_add_left le_rfl))
  have hbound : ∀ᵐ s ∂μ, ‖nonlinH p L Λ (w s) - nonlinH p L Λ (z s)‖ₑ ≤
      ENNReal.ofReal C * (‖M s‖ₑ ^ (p - 1) * D + ‖M s‖ₑ ^ (p - 2) * Y * ‖(w - z) s‖ₑ) := by
    filter_upwards [hu.2.2.2.2, hv.2.2.2.2, nonlinear_finite_ae_aux hp3 hL hu,
      nonlinear_finite_ae_aux hp3 hL hv, ae_restrict_mem measurableSet_Icc]
      with s huc hvc huf hvf hs
    have hb := pointwise_sub_bound_aux hp3 hL hpoint Λ (u s) (v s) (w s) (z s)
      (hu.2.1 s) (hv.2.1 s) huc hvc huf hvf
    rw [← hMr] at hb
    have hd : ‖u s - v s‖ₑ ≤ D := point_le_yNorm_aux (u - v) (w - z) hs
    have hy : ‖u s‖ₑ + ‖v s‖ₑ ≤ Y :=
      add_le_add (point_le_yNorm_aux u w hs) (point_le_yNorm_aux v z hs)
    exact hb.trans (mul_le_mul' le_rfl (add_le_add (mul_le_mul' le_rfl hd)
      (mul_le_mul' (mul_le_mul' le_rfl hy) le_rfl)))
  have hfact : (∫⁻ s, ENNReal.ofReal C *
      (‖M s‖ₑ ^ (p - 1) * D + ‖M s‖ₑ ^ (p - 2) * Y * ‖(w - z) s‖ₑ) ∂μ) =
      ENNReal.ofReal C * ((∫⁻ s, ‖M s‖ₑ ^ (p - 1) ∂μ) * D +
        Y * ∫⁻ s, ‖M s‖ₑ ^ (p - 2) * ‖(w - z) s‖ₑ ∂μ) := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_add_left' ((hM.enorm.pow_const _).mul_const _) _,
      lintegral_mul_const' _ _ hD.ne]
    congr 2
    rw [← lintegral_const_mul' _ _ hY.ne]
    apply lintegral_congr
    intro s
    ring
  calc
    _ ≤ ∫⁻ s, ENNReal.ofReal C *
        (‖M s‖ₑ ^ (p - 1) * D + ‖M s‖ₑ ^ (p - 2) * Y * ‖(w - z) s‖ₑ) ∂μ :=
      lintegral_mono_ae hbound
    _ = _ := hfact
    _ ≤ ENNReal.ofReal C * ((T * Y ^ (p - 1)) * D + Y * (T * Y ^ (p - 2) * D)) :=
      mul_le_mul' le_rfl (add_le_add (mul_le_mul' hp' le_rfl) (mul_le_mul' le_rfl hmix'))
    _ = ENNReal.ofReal (2 * C) * T * Y ^ (p - 1) * D := by
      have he : Y ^ (p - 2) * Y = Y ^ (p - 1) := by
        simpa only [show p - 2 + 1 = p - 1 by ring, ENNReal.rpow_one] using
          (ENNReal.rpow_add_of_nonneg (x := Y) (p - 2) 1 (by linarith) (by norm_num)).symm
      rw [show Y * (T * Y ^ (p - 2) * D) = T * (Y ^ (p - 2) * Y) * D by ring, he,
        ← two_mul, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num only [ENNReal.ofReal_ofNat]
      ring

/-- Dyadic high-frequency nonlinear remainders tend to zero in `L¹` of time. -/
theorem tendsto_lintegral_nonlinH_sub_proj {p L a b : ℝ} (hp3 : 3 ≤ p) (hp5 : p ≤ 5)
    (hL : 0 < L) (hab : a ≤ b) {u : ℝ → Hsig} {w : ℝ → ℝ →ᵇ ℂ}
    (hrep : IsYRep L (Set.Icc a b) u w) :
    Tendsto (fun m : ℕ ↦ ∫⁻ s in Set.Icc a b,
      ‖nonlinH p L Set.univ (w s) - nonlinH p L ↑(modes L (2 ^ m)) (w s)‖ₑ) atTop (𝓝 0) := by
  classical
  let μ := volume.restrict (Set.Icc a b)
  let G := fun s ↦ nonlinH p L Set.univ (w s)
  let GN := fun (m : ℕ) s ↦ nonlinH p L ↑(modes L (2 ^ m)) (w s)
  have hG := hrep.aestronglyMeasurable_nonlinH hp3 hL Set.univ
  have hGN (m : ℕ) := hrep.aestronglyMeasurable_nonlinH hp3 hL ↑(modes L (2 ^ m))
  have he (m : ℕ) : ∀ᵐ s ∂μ, GN m s = hproj L (2 ^ m) (G s) := by
    filter_upwards [hG.2, (hGN m).2] with s hs hn
    apply hsig_ext L
    intro k
    rw [hn k, hcoeff_hproj, hs k]
    simp only [Set.indicator_apply, Finset.mem_coe, Set.mem_univ, ite_true]
  obtain ⟨C, _, hC⟩ := lintegral_nonlinH_le p hp3 hp5
  have hGi : Integrable G μ := (hC L hL a b hab Set.univ u w hrep).1
  have hbound (m : ℕ) : ∀ᵐ s ∂μ, ‖G s - GN m s‖ₑ ≤ 2 * ‖G s‖ₑ := by
    filter_upwards [he m] with s hs
    rw [hs]
    have hn := norm_hproj_le L (2 ^ m) (G s)
    have he' : ‖hproj L (2 ^ m) (G s)‖ₑ ≤ ‖G s‖ₑ := by
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hn
    exact enorm_sub_le.trans ((add_le_add le_rfl he').trans_eq (two_mul _).symm)
  have hfin : (∫⁻ s, 2 * ‖G s‖ₑ ∂μ) ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ (by norm_num)]
    exact ENNReal.mul_ne_top (by norm_num) (hasFiniteIntegral_iff_enorm.mp hGi.2).ne
  have hlim : ∀ᵐ s ∂μ, Tendsto (fun m ↦ ‖G s - GN m s‖ₑ) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr he] with s hs
    simp_rw [hs]
    simpa only [sub_self, enorm_zero] using
      ((tendsto_const_nhds (x := G s)).sub (tendsto_hproj L hL (G s))).enorm
  have ht := tendsto_lintegral_of_dominated_convergence' (fun s ↦ 2 * ‖G s‖ₑ)
    (fun m ↦ (hG.1.sub (hGN m).1).enorm) hbound hfin hlim
  simpa only [lintegral_zero, Pi.sub_apply] using ht

end InfiniteVolume.Periodic

end
