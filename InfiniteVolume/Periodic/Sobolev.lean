module

public import InfiniteVolume.Periodic.Fourier
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Sobolev

The space `H^σ(𝕋_L)` and the free propagator: Lemma 2.2 of `docs/notes/periodic-flow-strichartz.md`,
and two facts that the note uses without proof (in Lemmas 3.6 and 5.8; Deviation 22 in
`docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction ContDiff

namespace InfiniteVolume.Periodic

/-- The fixed regularity index `σ = 7/16 ∈ (3/8, 1/2)` (§0.2). -/
noncomputable def sigma : ℝ := 7 / 16

/-- The carrier of `H^σ(𝕋_L)`: `ℓ²(ℤ)`; `f` represents the function with Fourier coefficients
`⟨k/L⟩^{-σ} f_k` (`hcoeff`), so that `‖f‖ = ‖·‖_{H^σ}` (§15.1). -/
abbrev Hsig : Type := lp (fun _ : ℤ ↦ ℂ) 2

/-- The Fourier coefficient `\hat f(k/L)` of `f ∈ H^σ`. -/
noncomputable def hcoeff (L : ℝ) (f : Hsig) (k : ℤ) : ℂ :=
  ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * f k

/-- A diagonal multiplier with symbol bounded by `1`, a contraction of `H^σ`. -/
noncomputable def diagMul (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) : Hsig →L[ℂ] Hsig :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ m k * f k, (lp.memℓp f).mono' fun k ↦ by
        rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm k)⟩
      map_add' := fun f g ↦ by ext k; simp [mul_add]; rfl
      map_smul' := fun c f ↦ by ext k; simp; ring }
    1 fun f ↦ by
      rw [one_mul]
      refine lp.norm_mono (by norm_num) fun k ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      change ‖m k * f k‖ ≤ ‖f k‖
      rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm k)

/-- `S(t) = e^{it∂ₓ²}`: `\widehat{S(t)f}(n) = e^{-itn²} \hat f(n)` (§1.1). -/
noncomputable def prop (L t : ℝ) : Hsig →L[ℂ] Hsig :=
  diagMul (fun k ↦ Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I))
    fun k ↦ by rw [Complex.norm_exp_ofReal_mul_I]

/-- `P_N` on `H^σ`. -/
noncomputable def hproj (L N : ℝ) : Hsig →L[ℂ] Hsig :=
  diagMul (fun k ↦ if k ∈ modes L N then 1 else 0) fun k ↦ by split_ifs <;> simp

/-- `Δ_j` on `H^σ`. -/
noncomputable def hblock (L : ℝ) (j : ℕ) : Hsig →L[ℂ] Hsig :=
  diagMul (fun k ↦ if k ∈ blockModes L j then 1 else 0) fun k ↦ by split_ifs <;> simp

/-- The element of `H^σ` with Fourier coefficients `c` (junk value `0` if `c ∉ H^σ`). -/
noncomputable def ofCoeff (L : ℝ) (c : ℤ → ℂ) : Hsig := by
  classical
  exact if h : Memℓp (fun k : ℤ ↦ ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * c k) 2 then
    ⟨_, h⟩ else 0

/-- The `H^σ` class of a periodic function with `𝒩_σ(f) < ∞` (§8 convention; junk `0`
otherwise). -/
noncomputable def toHsig (L : ℝ) (f : ℝ → ℂ) : Hsig := ofCoeff L fun k ↦ coeff L k f

private lemma jp_pos_local (x : ℝ) : 0 < jp x := by
  dsimp [jp]
  exact Real.sqrt_pos.2 (by positivity)

private lemma jp_rpow_neg_mul (x p : ℝ) : jp x ^ (-p) * jp x ^ p = 1 := by
  rw [← Real.rpow_add (jp_pos_local x)]
  simp only [neg_add_cancel, Real.rpow_zero]

theorem hcoeff_ofCoeff (L : ℝ) (c : ℤ → ℂ)
    (hc : Memℓp (fun k : ℤ ↦ ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * c k) 2) (k : ℤ) :
    hcoeff L (ofCoeff L c) k = c k := by
  classical
  have hx : ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) *
      ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, jp_rpow_neg_mul]
    simp only [Complex.ofReal_one]
  simp only [hcoeff, ofCoeff, dite_eq_left hc]
  change (((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) *
      (((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * c k)) = c k
  rw [← mul_assoc, hx, one_mul]

theorem hsig_ext (L : ℝ) (f g : Hsig) (h : ∀ k, hcoeff L f k = hcoeff L g k) : f = g := by
  apply lp.ext
  funext k
  have hmul := h k
  change (((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * f k) =
    (((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) * g k) at hmul
  have hne : ((jp ((k : ℝ) / L) ^ (-sigma) : ℝ) : ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.rpow_pos_of_pos
      (jp_pos_local _) _))
  exact mul_left_cancel₀ hne hmul

private lemma hcoeff_weighted_norm_sq (L : ℝ) (f : Hsig) (k : ℤ) :
    jp ((k : ℝ) / L) ^ (2 * sigma) * ‖hcoeff L f k‖ ^ 2 = ‖f k‖ ^ 2 := by
  have hw : 0 < jp ((k : ℝ) / L) := jp_pos_local _
  have hnorm : ‖hcoeff L f k‖ = jp ((k : ℝ) / L) ^ (-sigma) * ‖f k‖ := by
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (Real.rpow_pos_of_pos hw _)]
  have hpow : (jp ((k : ℝ) / L) ^ sigma) ^ (2 : ℕ) =
      jp ((k : ℝ) / L) ^ (2 * sigma) := by
    calc
      (jp ((k : ℝ) / L) ^ sigma) ^ (2 : ℕ) =
          (jp ((k : ℝ) / L) ^ sigma) ^ (2 : ℝ) :=
        (Real.rpow_natCast (jp ((k : ℝ) / L) ^ sigma) 2).symm
      _ = jp ((k : ℝ) / L) ^ (sigma * 2) :=
        (Real.rpow_mul hw.le sigma (2 : ℝ)).symm
      _ = jp ((k : ℝ) / L) ^ (2 * sigma) := by rw [mul_comm]
  rw [hnorm, mul_pow, Real.rpow_neg hw.le, inv_pow, hpow]
  field_simp

private lemma lp_norm_sq_eq_tsum (f : Hsig) : ‖f‖ ^ 2 = ∑' k : ℤ, ‖f k‖ ^ 2 := by
  calc
    ‖f‖ ^ 2 = ‖f‖ ^ (2 : ℝ) := (Real.rpow_natCast ‖f‖ 2).symm
    _ = ∑' k : ℤ, ‖f k‖ ^ (2 : ℝ) :=
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    _ = ∑' k : ℤ, ‖f k‖ ^ 2 := by
      apply tsum_congr
      intro k
      exact Real.rpow_natCast _ _

theorem norm_sq_eq_tsum (L : ℝ) (f : Hsig) :
    ‖f‖ ^ 2 = ∑' k : ℤ, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖hcoeff L f k‖ ^ 2 := by
  calc
    ‖f‖ ^ 2 = ‖f‖ ^ (2 : ℝ) := (Real.rpow_natCast ‖f‖ 2).symm
    _ = ∑' k : ℤ, ‖f k‖ ^ (2 : ℝ) :=
      lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f
    _ = ∑' k : ℤ, ‖f k‖ ^ 2 := by
      apply tsum_congr
      intro k
      exact Real.rpow_natCast _ _
    _ = ∑' k : ℤ, jp ((k : ℝ) / L) ^ (2 * sigma) * ‖hcoeff L f k‖ ^ 2 := by
      apply tsum_congr
      intro k
      exact (hcoeff_weighted_norm_sq L f k).symm

theorem norm_hcoeff_le (L : ℝ) (f : Hsig) (k : ℤ) : ‖hcoeff L f k‖ ≤ ‖f‖ := by
  have hw : 0 < jp ((k : ℝ) / L) := jp_pos_local _
  have hnorm : ‖hcoeff L f k‖ = jp ((k : ℝ) / L) ^ (-sigma) * ‖f k‖ := by
    rw [hcoeff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos (Real.rpow_pos_of_pos hw _)]
  have hp : jp ((k : ℝ) / L) ^ (-sigma) ≤ 1 := by
    rw [Real.rpow_neg hw.le]
    apply inv_le_one_of_one_le₀
    have hbase : 1 ≤ jp ((k : ℝ) / L) := by
      dsimp [jp]
      apply Real.one_le_sqrt.2
      nlinarith [sq_nonneg ((k : ℝ) / L)]
    exact Real.one_le_rpow hbase (by dsimp [sigma]; norm_num)
  calc
    ‖hcoeff L f k‖ = jp ((k : ℝ) / L) ^ (-sigma) * ‖f k‖ := hnorm
    _ ≤ 1 * ‖f k‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    _ = ‖f k‖ := one_mul _
    _ ≤ ‖f‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f k

/-- `toHsig` identifies `f` with an element of `H^σ` when `𝒩_σ(f) < ∞`. -/
theorem toHsig_spec (L : ℝ) (f : ℝ → ℂ) (hf : sobolevNorm L sigma f < ⊤) :
    (∀ k, hcoeff L (toHsig L f) k = coeff L k f) ∧ ‖toHsig L f‖ₑ = sobolevNorm L sigma f := by
  let a : ℤ → ℝ := fun k => jp ((k : ℝ) / L) ^ (2 * sigma) * ‖coeff L k f‖ ^ 2
  let e : ℤ → ℝ≥0∞ := fun k =>
    ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) * ‖coeff L k f‖ₑ ^ 2
  let w : ℤ → ℂ := fun k =>
    ((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * coeff L k f
  have ha (k : ℤ) : 0 ≤ a k := by
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt (jp_pos_local _)) _)
      (sq_nonneg _)
  have hcoeffEnorm (k : ℤ) : ‖coeff L k f‖ₑ = ENNReal.ofReal ‖coeff L k f‖ := by
    rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
    rfl
  have hterm (k : ℤ) : e k = ENNReal.ofReal (a k) := by
    calc
      e k = ENNReal.ofReal (jp ((k : ℝ) / L) ^ (2 * sigma)) *
          ENNReal.ofReal (‖coeff L k f‖ ^ 2) := by
        simp only [e, hcoeffEnorm]
        rw [← ENNReal.ofReal_pow (norm_nonneg _) 2]
      _ = ENNReal.ofReal (a k) := by
        exact (ENNReal.ofReal_mul (Real.rpow_nonneg
          (le_of_lt (jp_pos_local _)) _)).symm
  have hA : (∑' k : ℤ, e k) ≠ ⊤ := by
    intro htop
    have htop' : sobolevNorm L sigma f = ⊤ := by
      rw [sobolevNorm, htop]
      exact ENNReal.top_rpow_of_pos (by norm_num)
    exact (ne_of_lt hf) htop'
  have hsumToReal : Summable fun k : ℤ => (e k).toReal := ENNReal.summable_toReal hA
  have htermReal (k : ℤ) : (e k).toReal = a k := by
    rw [hterm, ENNReal.toReal_ofReal (ha k)]
  have hsumA : Summable a := by
    convert hsumToReal using 1
    funext k
    exact (htermReal k).symm
  have hweightSq (k : ℤ) : ‖w k‖ ^ 2 = a k := by
    have hw : 0 < jp ((k : ℝ) / L) := jp_pos_local _
    have hnorm : ‖w k‖ = jp ((k : ℝ) / L) ^ sigma * ‖coeff L k f‖ := by
      change ‖((jp ((k : ℝ) / L) ^ sigma : ℝ) : ℂ) * coeff L k f‖ = _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (Real.rpow_pos_of_pos hw _)]
    have hpow : (jp ((k : ℝ) / L) ^ sigma) ^ 2 =
        jp ((k : ℝ) / L) ^ (2 * sigma) := by
      calc
        (jp ((k : ℝ) / L) ^ sigma) ^ 2 =
            (jp ((k : ℝ) / L) ^ sigma) ^ (2 : ℝ) :=
          (Real.rpow_natCast (jp ((k : ℝ) / L) ^ sigma) 2).symm
        _ = jp ((k : ℝ) / L) ^ (sigma * 2) :=
          (Real.rpow_mul hw.le sigma (2 : ℝ)).symm
        _ = jp ((k : ℝ) / L) ^ (2 * sigma) := by rw [mul_comm]
    calc
      ‖w k‖ ^ 2 = (jp ((k : ℝ) / L) ^ sigma * ‖coeff L k f‖) ^ 2 := by rw [hnorm]
      _ = (jp ((k : ℝ) / L) ^ sigma) ^ 2 * ‖coeff L k f‖ ^ 2 := by rw [mul_pow]
      _ = a k := by rw [hpow]
  have hmem : Memℓp w 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).2
    convert hsumA using 1
    funext k
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
    exact hweightSq k
  have hfirst : ∀ k, hcoeff L (toHsig L f) k = coeff L k f := by
    intro k
    exact hcoeff_ofCoeff L (fun k => coeff L k f) hmem k
  have hnormTerm (k : ℤ) : ‖toHsig L f k‖ ^ 2 = a k := by
    calc
      ‖toHsig L f k‖ ^ 2 =
          jp ((k : ℝ) / L) ^ (2 * sigma) * ‖hcoeff L (toHsig L f) k‖ ^ 2 :=
        (hcoeff_weighted_norm_sq L (toHsig L f) k).symm
      _ = a k := by rw [hfirst k]
  have hsumNorm : (∑' k : ℤ, ‖toHsig L f k‖ ^ 2) = ∑' k : ℤ, a k := by
    apply tsum_congr
    intro k
    exact hnormTerm k
  have hnormReal : ‖toHsig L f‖ =
      (∑' k : ℤ, ‖toHsig L f k‖ ^ 2) ^ (1 / 2 : ℝ) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (lp.norm_eq_tsum_rpow (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (toHsig L f))
  have hENNsum : ENNReal.ofReal (∑' k : ℤ, a k) = ∑' k : ℤ, e k := by
    rw [ENNReal.ofReal_tsum_of_nonneg ha hsumA]
    apply tsum_congr
    intro k
    exact (hterm k).symm
  have hnormENN : ‖toHsig L f‖ₑ = (∑' k : ℤ, e k) ^ (1 / 2 : ℝ) := by
    have hGEnorm : ‖toHsig L f‖ₑ = ENNReal.ofReal ‖toHsig L f‖ := by
      rw [enorm_eq_nnnorm, ENNReal.coe_nnreal_eq]
      rfl
    rw [hGEnorm, hnormReal, hsumNorm]
    calc
      ENNReal.ofReal ((∑' k : ℤ, a k) ^ (1 / 2 : ℝ)) =
          (ENNReal.ofReal (∑' k : ℤ, a k)) ^ (1 / 2 : ℝ) :=
        (ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg ha) (by norm_num)).symm
      _ = (∑' k : ℤ, e k) ^ (1 / 2 : ℝ) := by rw [hENNsum]
  refine ⟨hfirst, ?_⟩
  rw [hnormENN, sobolevNorm]

private lemma diagMul_apply (m : ℤ → ℂ) (hm : ∀ k, ‖m k‖ ≤ 1) (f : Hsig) (k : ℤ) :
    diagMul m hm f k = m k * f k := by
  rfl

private lemma prop_apply (L t : ℝ) (f : Hsig) (k : ℤ) :
    prop L t f k = Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) * f k := by
  simp only [prop, diagMul_apply]

private lemma hproj_apply (L N : ℝ) (f : Hsig) (k : ℤ) :
    hproj L N f k = if k ∈ modes L N then f k else 0 := by
  simp only [hproj, diagMul_apply]
  split_ifs <;> simp only [one_mul, zero_mul]

private lemma hblock_apply (L : ℝ) (j : ℕ) (f : Hsig) (k : ℤ) :
    hblock L j f k = if k ∈ blockModes L j then f k else 0 := by
  simp only [hblock, diagMul_apply]
  split_ifs <;> simp only [one_mul, zero_mul]

theorem hcoeff_prop (L t : ℝ) (f : Hsig) (k : ℤ) :
    hcoeff L (prop L t f) k =
      Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) * hcoeff L f k := by
  simp only [hcoeff, prop_apply]
  ring

theorem hcoeff_hproj (L N : ℝ) (f : Hsig) (k : ℤ) :
    hcoeff L (hproj L N f) k = if k ∈ modes L N then hcoeff L f k else 0 := by
  simp only [hcoeff, hproj_apply]
  split_ifs <;> simp only [mul_zero]

theorem hcoeff_hblock (L : ℝ) (j : ℕ) (f : Hsig) (k : ℤ) :
    hcoeff L (hblock L j f) k = if k ∈ blockModes L j then hcoeff L f k else 0 := by
  simp only [hcoeff, hblock_apply]
  split_ifs <;> simp only [mul_zero]

/-- Lemma 2.2(a): `S(t)` is unitary. -/
theorem norm_prop (L t : ℝ) (f : Hsig) : ‖prop L t f‖ = ‖f‖ := by
  apply le_antisymm
  · apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro k
    rw [prop_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro k
    rw [prop_apply, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Lemma 2.2(a): group law. -/
theorem prop_add (L s t : ℝ) : prop L (s + t) = (prop L s).comp (prop L t) := by
  ext f k
  simp only [ContinuousLinearMap.comp_apply, prop_apply]
  have hexp :
      Complex.exp (((-((s + t) * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) =
        Complex.exp (((-(s * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) *
          Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, mul_assoc]

theorem prop_zero (L : ℝ) : prop L 0 = ContinuousLinearMap.id ℂ Hsig := by
  ext f k
  simp only [prop_apply, ContinuousLinearMap.id_apply, zero_mul, neg_zero,
    Complex.ofReal_zero, Complex.exp_zero, one_mul]

/-- Lemma 2.2(a): strong continuity. -/
theorem continuous_prop_apply (L : ℝ) (f : Hsig) : Continuous fun t ↦ prop L t f := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply Metric.tendsto_nhds.2
  intro ε hε
  let F : ℝ → ℤ → ℝ := fun t k =>
    ‖(Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) -
      Complex.exp (((-(s * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I)) * f k‖ ^ 2
  let B : ℤ → ℝ := fun k => 4 * ‖f k‖ ^ 2
  have hsum : Summable B := by
    have hbase := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f).summable
    have hbase' : Summable (fun k : ℤ => ‖f k‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hbase
    simpa only [B] using hbase'.mul_left 4
  have hpoint (k : ℤ) : Tendsto (F · k) (𝓝 s) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ => F t k) := by
      fun_prop
    have hzero : F s k = 0 := by
      norm_num [F]
    have ht : Tendsto (fun t : ℝ => F t k) (𝓝 s) (𝓝 (F s k)) :=
      (hcont.continuousAt (x := s)).tendsto
    simpa only [hzero] using ht
  have hpointBound (t : ℝ) (k : ℤ) : ‖F t k‖ ≤ B k := by
    have hExp : ‖Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) -
        Complex.exp (((-(s * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I)‖ ≤ 2 := by
      calc
        _ ≤ ‖Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I)‖ +
            ‖Complex.exp (((-(s * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I)‖ := norm_sub_le _ _
        _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
    have hnn : 0 ≤ F t k := sq_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    calc
      F t k = (‖Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) -
          Complex.exp (((-(s * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I)‖ * ‖f k‖) ^ 2 := by
        change ‖(Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) -
          Complex.exp (((-(s * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I)) * f k‖ ^ 2 = _
        rw [norm_mul]
      _ ≤ (2 * ‖f k‖) ^ 2 := by gcongr
      _ = B k := by ring
  have hbound : ∀ᶠ t in 𝓝 s, ∀ k, ‖F t k‖ ≤ B k :=
    Filter.Eventually.of_forall hpointBound
  have hsumlim : Tendsto (fun t => ∑' k, F t k) (𝓝 s) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum hpoint hbound
  have hsumEq (t : ℝ) : ‖prop L t f - prop L s f‖ ^ 2 = ∑' k, F t k := by
    rw [lp_norm_sq_eq_tsum]
    apply tsum_congr
    intro k
    change ‖prop L t f k - prop L s f k‖ ^ 2 = F t k
    apply congrArg (fun z : ℂ => ‖z‖ ^ 2)
    change prop L t f k - prop L s f k =
      (Complex.exp (((-(t * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I) -
        Complex.exp (((-(s * ((k : ℝ) / L) ^ 2)) : ℝ) * Complex.I)) * f k
    rw [prop_apply, prop_apply, sub_mul]
  have hsq : Tendsto (fun t => ‖prop L t f - prop L s f‖ ^ 2) (𝓝 s) (𝓝 0) := by
    convert hsumlim using 1
    · funext t
      exact hsumEq t
  have hnorm : Tendsto (fun t => ‖prop L t f - prop L s f‖) (𝓝 s) (𝓝 0) := by
    have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    convert hroot using 1
    · funext t
      change ‖prop L t f - prop L s f‖ =
        Real.sqrt (‖prop L t f - prop L s f‖ ^ 2)
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    · norm_num
  have hdist : Tendsto (fun t => dist (prop L t f) (prop L s f)) (𝓝 s) (𝓝 0) := by
    simpa only [dist_eq_norm] using hnorm
  exact hdist.eventually (Iio_mem_nhds hε)

/-- Lemma 2.2(b). -/
theorem prop_comp_hproj (L t N : ℝ) :
    (prop L t).comp (hproj L N) = (hproj L N).comp (prop L t) := by
  ext f k
  simp only [ContinuousLinearMap.comp_apply, prop_apply, hproj_apply]
  split_ifs <;> simp only [mul_zero]

theorem prop_comp_hblock (L t : ℝ) (j : ℕ) :
    (prop L t).comp (hblock L j) = (hblock L j).comp (prop L t) := by
  ext f k
  simp only [ContinuousLinearMap.comp_apply, prop_apply, hblock_apply]
  split_ifs <;> simp only [mul_zero]

/-- Lemma 2.2(d): `S(t + 2πL²) = S(t)`. -/
theorem prop_add_period (L : ℝ) (hL : 0 < L) (t : ℝ) :
    prop L (t + 2 * Real.pi * L ^ 2) = prop L t := by
  ext f k
  let q : ℝ := (k : ℝ) / L
  have hscale : L ^ 2 * q ^ 2 = (k : ℝ) ^ 2 := by
    dsimp [q]
    field_simp [ne_of_gt hL]
  have hcast : ((k ^ 2 : ℤ) : ℝ) = (k : ℝ) ^ 2 := by norm_cast
  have hperiod : (2 * Real.pi * L ^ 2) * q ^ 2 =
      ((k ^ 2 : ℤ) : ℝ) * (2 * Real.pi) := by
    calc
      (2 * Real.pi * L ^ 2) * q ^ 2 = 2 * Real.pi * (L ^ 2 * q ^ 2) := by ring
      _ = 2 * Real.pi * ((k : ℝ) ^ 2) := by rw [hscale]
      _ = ((k ^ 2 : ℤ) : ℝ) * (2 * Real.pi) := by rw [hcast]; ring
  have hphase : -((t + 2 * Real.pi * L ^ 2) * q ^ 2) =
      -(t * q ^ 2) - ((k ^ 2 : ℤ) : ℝ) * (2 * Real.pi) := by
    calc
      -((t + 2 * Real.pi * L ^ 2) * q ^ 2) =
          -(t * q ^ 2) - (2 * Real.pi * L ^ 2) * q ^ 2 := by ring
      _ = -(t * q ^ 2) - ((k ^ 2 : ℤ) : ℝ) * (2 * Real.pi) := by rw [hperiod]
  have hExp :
      Complex.exp (((-((t + 2 * Real.pi * L ^ 2) * q ^ 2)) : ℝ) * Complex.I) =
        Complex.exp (((-(t * q ^ 2)) : ℝ) * Complex.I) := by
    rw [hphase]
    convert Complex.exp_mul_I_periodic.sub_int_mul_eq (k ^ 2 : ℤ) using 1
    congr 1
    push_cast
    ring
  rw [prop_apply, prop_apply, hExp]

theorem norm_hproj_le (L N : ℝ) (f : Hsig) : ‖hproj L N f‖ ≤ ‖f‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro k
  rw [hproj_apply]
  split_ifs
  · exact le_rfl
  · simp only [norm_zero]
    exact norm_nonneg (f k)

theorem hproj_pow_eq_sum_hblock (L : ℝ) (hL : 0 < L) (K : ℕ) (f : Hsig) :
    hproj L (2 ^ K) f = ∑ j ∈ Finset.range (K + 1), hblock L j f := by
  apply lp.ext
  funext k
  have hdec := modes_pow_eq_biUnion L hL K
  have hparts :
      (if k ∈ modes L (2 ^ K) then f k else 0) =
        ∑ j ∈ Finset.range (K + 1),
          (if k ∈ blockModes L j then f k else 0) := by
    by_cases hk : k ∈ modes L (2 ^ K)
    · have hkUnion : k ∈ (Finset.range (K + 1)).biUnion (blockModes L) := by
        simpa only [hdec.1] using hk
      rcases Finset.mem_biUnion.mp hkUnion with ⟨j, hj, hjk⟩
      rw [ite_eq_left hk]
      rw [Finset.sum_eq_single_of_mem j hj]
      · simp only [ite_eq_left hjk]
      · intro i hi hij
        have hdisj := hdec.2 hi hj hij
        change Disjoint (blockModes L i) (blockModes L j) at hdisj
        have hnot : k ∉ blockModes L i := by
          intro hik
          exact (Finset.disjoint_left.mp hdisj) hik hjk
        simp only [ite_eq_right hnot]
    · have hnone : ∀ j ∈ Finset.range (K + 1), k ∉ blockModes L j := by
        intro j hj hjk
        apply hk
        rw [hdec.1]
        exact Finset.mem_biUnion.mpr ⟨j, hj, hjk⟩
      rw [ite_eq_right hk]
      have hsum :
          ∑ j ∈ Finset.range (K + 1),
            (if k ∈ blockModes L j then f k else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        simp only [ite_eq_right (hnone j hj)]
      rw [hsum]
  simp only [hproj_apply, lp.coeFn_sum, Finset.sum_apply, hblock_apply]
  exact hparts

/-- A fact that Lemma 5.8 uses without proof: `P_N f → f` in `H^σ` along dyadic `N`. -/
theorem tendsto_hproj (L : ℝ) (hL : 0 < L) (f : Hsig) :
    Tendsto (fun m : ℕ ↦ hproj L (2 ^ m) f) atTop (𝓝 f) := by
  let F : ℕ → ℤ → ℝ := fun m k =>
    if k ∈ modes L (2 ^ m) then 0 else ‖f k‖ ^ 2
  let B : ℤ → ℝ := fun k => ‖f k‖ ^ 2
  have hpow : Tendsto (fun m : ℕ => (2 : ℝ) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hmem (k : ℤ) : ∀ᶠ m in atTop, k ∈ modes L (2 ^ m) := by
    filter_upwards [hpow.eventually_gt_atTop (|(k : ℝ) / L|)] with m hm
    exact (mem_modes L (2 ^ m) hL k).2 hm
  have hsum : Summable B := by
    have hbase := (lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) f).summable
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, B] using hbase
  have hpoint (k : ℤ) : Tendsto (fun m : ℕ => F m k) atTop (𝓝 0) := by
    have hevent : (fun m : ℕ => F m k) =ᶠ[atTop] fun _ : ℕ => 0 := by
      filter_upwards [hmem k] with m hm
      simp only [F, ite_eq_left hm]
    exact Filter.Tendsto.congr' hevent.symm tendsto_const_nhds
  have hbound (m : ℕ) (k : ℤ) : ‖F m k‖ ≤ B k := by
    have hnn : 0 ≤ F m k := by
      dsimp [F]
      split_ifs <;> positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    dsimp [F, B]
    split_ifs
    · positivity
    · rfl
  have hbound' : ∀ᶠ m in atTop, ∀ k, ‖F m k‖ ≤ B k :=
    Filter.Eventually.of_forall hbound
  have hsumlim : Tendsto (fun m => ∑' k, F m k) atTop (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hsum hpoint hbound'
  have hsumEq (m : ℕ) :
      ‖hproj L (2 ^ m) f - f‖ ^ 2 = ∑' k, F m k := by
    rw [lp_norm_sq_eq_tsum]
    apply tsum_congr
    intro k
    change ‖hproj L (2 ^ m) f k - f k‖ ^ 2 = F m k
    simp only [hproj_apply, F]
    split_ifs with hm
    · simp only [sub_self, norm_zero]
      norm_num
    · simp only [zero_sub, norm_neg]
  have hsq : Tendsto (fun m : ℕ => ‖hproj L (2 ^ m) f - f‖ ^ 2) atTop (𝓝 0) := by
    convert hsumlim using 1
    funext m
    exact hsumEq m
  have hnorm : Tendsto (fun m : ℕ => ‖hproj L (2 ^ m) f - f‖) atTop (𝓝 0) := by
    have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    convert hroot using 1
    · funext m
      change ‖hproj L (2 ^ m) f - f‖ =
        Real.sqrt (‖hproj L (2 ^ m) f - f‖ ^ 2)
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]
    · norm_num
  have hdist : Tendsto (fun m : ℕ => dist (hproj L (2 ^ m) f) f) atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using hnorm
  apply Metric.tendsto_nhds.2
  intro ε hε
  exact hdist.eventually (Iio_mem_nhds hε)

/-- A fact that Lemma 3.6 uses without proof: `⋃_N E_N` is dense in `H^σ`. -/
theorem dense_finiteModes (L : ℝ) (hL : 0 < L) :
    Dense (⋃ m : ℕ, Set.range (hproj L (2 ^ m))) := by
  refine dense_iff_closure_eq.2 ?_
  rw [Set.eq_univ_iff_forall]
  intro f
  apply mem_closure_of_tendsto (tendsto_hproj L hL f)
  exact Filter.Eventually.of_forall fun m =>
    Set.mem_iUnion.mpr ⟨m, ⟨f, rfl⟩⟩

end InfiniteVolume.Periodic

end
