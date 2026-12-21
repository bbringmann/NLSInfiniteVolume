module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Weak maximum principle and the local barrier

Exponential damping and a quadratic spatial barrier give the weak maximum principle.
The explicit singular supersolution gives the local barrier with the constant `barrierB`
(Lemma S5.1 of `docs/notes/stochastic-heat-langevin.md`).
-/

@[expose] public noncomputable section

namespace InfiniteVolume.Stochastic

open Filter Set Topology

private theorem second_deriv_nonpos_of_local_max {f : ℝ → ℝ} {x : ℝ}
    (hm : IsLocalMax f x) (hc : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hn := isLocalMin_of_deriv_deriv_pos hp hm.deriv_eq_zero hc
  have he : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [hm, hn] with y hy hy'
    exact le_antisymm hy hy'
  have he' := he.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at he'
  linarith

private theorem left_deriv_nonneg_of_max {f : ℝ → ℝ} {t d : ℝ} (ht : 0 < t)
    (hd : HasDerivWithinAt f d (Iic t) t)
    (hm : ∀ s ∈ Icc 0 t, f s ≤ f t) : 0 ≤ d := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd.Iio_of_Iic
  apply ge_of_tendsto hs
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hst hs0
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s ⟨hs0.le, hst.le⟩))
    (sub_nonpos.mpr hst.le)

private theorem strict_comparison_rectangle (T R : ℝ) (hT : 0 < T) (hR : 0 < R)
    (w : ℝ → ℝ → ℝ)
    (hc : ContinuousOn (fun q : ℝ × ℝ => w q.1 q.2) (Icc 0 T ×ˢ Icc (-R) R))
    (hx : ∀ t ∈ Ioc 0 T, ContDiff ℝ 2 (w t))
    (hd : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo (-R) R, 0 < w t x → ∃ d,
      HasDerivWithinAt (fun s => w s x) d (Iic t) t ∧
        d - iteratedDeriv 2 (w t) x < 0)
    (h0 : ∀ x ∈ Icc (-R) R, w 0 x ≤ 0)
    (hL : ∀ t ∈ Icc 0 T, w t (-R) ≤ 0)
    (hU : ∀ t ∈ Icc 0 T, w t R ≤ 0) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc (-R) R, w t x ≤ 0 := by
  intro t ht x hxx
  by_contra! hp
  obtain ⟨q, hq, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), ⟨⟨le_rfl, hT.le⟩, ⟨by linarith, hR.le⟩⟩⟩ hc
  have hqpos : 0 < w q.1 q.2 := hp.trans_le (hmax (show (t, x) ∈ _ from ⟨ht, hxx⟩))
  have hqt : q.1 ∈ Ioc 0 T := by
    refine ⟨lt_of_le_of_ne hq.1.1 ?_, hq.1.2⟩
    intro he
    exact (not_lt_of_ge (h0 q.2 hq.2)) (by simpa only [← he] using hqpos)
  have hqx : q.2 ∈ Ioo (-R) R := by
    constructor
    · refine lt_of_le_of_ne hq.2.1 ?_
      intro he
      exact (not_lt_of_ge (hL q.1 hq.1)) (by simpa only [← he] using hqpos)
    · refine lt_of_le_of_ne hq.2.2 ?_
      intro he
      exact (not_lt_of_ge (hU q.1 hq.1)) (by simpa only [he] using hqpos)
  obtain ⟨d, hder, hineq⟩ := hd q.1 hqt q.2 hqx hqpos
  have hdpos : 0 ≤ d := left_deriv_nonneg_of_max hqt.1 hder fun s hs =>
    hmax (show (s, q.2) ∈ _ from ⟨⟨hs.1, hs.2.trans hq.1.2⟩, hq.2⟩)
  have hm : IsLocalMax (w q.1) q.2 := by
    apply IsMaxOn.isLocalMax (s := Icc (-R) R) _ (Icc_mem_nhds hqx.1 hqx.2)
    intro y hy
    exact hmax (show (q.1, y) ∈ _ from ⟨hq.1, hy⟩)
  have hsecond := second_deriv_nonpos_of_local_max hm (hx q.1 hqt).continuous.continuousAt
  have hid : iteratedDeriv 2 (w q.1) q.2 = deriv (deriv (w q.1)) q.2 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hid] at hineq
  linarith

private theorem second_deriv_scaled_sub_quad (E δ : ℝ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (x : ℝ) :
    iteratedDeriv 2 (fun y => E * f y - δ * (3 + y ^ 2)) x =
      E * iteratedDeriv 2 f x - 2 * δ := by
  rw [iteratedDeriv_fun_sub (contDiff_const.mul hf).contDiffAt (by fun_prop),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field,
    iteratedDeriv_const_add (by decide), iteratedDeriv_pow]
  norm_num
  ring

/-- Lemma S2.6 (weak maximum principle for bounded classical subsolutions; only left time
derivatives are needed). -/
theorem weak_maximum_principle (b T : ℝ) (hT : 0 < T) (w : ℝ → ℝ → ℝ)
    (hb : ∃ C, ∀ t ∈ Set.Icc 0 T, ∀ x, |w t x| ≤ C)
    (hc : ContinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (Set.Icc 0 T ×ˢ Set.univ))
    (hx : ∀ t ∈ Set.Ioc 0 T, ContDiff ℝ 2 (w t))
    (hd : ∀ t ∈ Set.Ioc 0 T, ∀ x, ∃ d, HasDerivWithinAt (fun s ↦ w s x) d (Set.Iic t) t ∧
      d - iteratedDeriv 2 (w t) x + b * w t x ≤ 0)
    (h0 : ∀ x, w 0 x ≤ 0) : ∀ t ∈ Set.Icc 0 T, ∀ x, w t x ≤ 0 := by
  intro t ht x
  by_contra! hw
  obtain ⟨C, hC⟩ := hb
  have hC0 : 0 ≤ C := (abs_nonneg (w 0 0)).trans (hC 0 ⟨le_rfl, hT.le⟩ 0)
  let K := |b| + 1
  have hK : 0 < K := by dsimp only [K]; positivity
  have hbK : 1 ≤ b + K := by dsimp only [K]; linarith [neg_abs_le b]
  let E : ℝ → ℝ := fun s => Real.exp (-K * s)
  have hEpos (s : ℝ) : 0 < E s := Real.exp_pos _
  have hEle (s : ℝ) (hs : 0 ≤ s) : E s ≤ 1 := by
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK.le) hs)
  have hbound (s : ℝ) (hs : s ∈ Icc 0 T) (y : ℝ) : E s * w s y ≤ C := by
    calc
      E s * w s y ≤ E s * C :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC s hs y)) (hEpos s).le
      _ ≤ C := (mul_le_mul_of_nonneg_right (hEle s hs.1) hC0).trans_eq (one_mul C)
  let δ := E t * w t x / (2 * (3 + x ^ 2))
  have hδ : 0 < δ := div_pos (mul_pos (hEpos t) hw) (by positivity)
  have hδeq : δ * (2 * (3 + x ^ 2)) = E t * w t x :=
    div_mul_cancel₀ _ (by positivity)
  let R := |x| + C / δ + 2
  have hR2 : 2 ≤ R := by
    dsimp only [R]
    linarith [abs_nonneg x, div_nonneg hC0 hδ.le]
  have hR : 0 < R := by linarith
  have hxR : x ∈ Icc (-R) R := by
    have : |x| ≤ R := by
      dsimp only [R]
      linarith [div_nonneg hC0 hδ.le]
    exact abs_le.mp this
  have hCR : C ≤ δ * (3 + R ^ 2) := by
    have heq : δ * R = δ * |x| + C + 2 * δ := by
      dsimp only [R]
      rw [mul_add, mul_add, mul_div_cancel₀ _ hδ.ne']
      ring
    have hsq : R ≤ R ^ 2 := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hsq hδ.le
    have hnonneg := mul_nonneg hδ.le (abs_nonneg x)
    nlinarith
  let g : ℝ → ℝ → ℝ := fun s y => E s * w s y - δ * (3 + y ^ 2)
  have hgcont : ContinuousOn (fun q : ℝ × ℝ => g q.1 q.2)
      (Icc 0 T ×ˢ Icc (-R) R) := by
    have hwcont := hc.mono (Set.prod_mono_right (subset_univ (Icc (-R) R)))
    exact ((by fun_prop : Continuous (fun q : ℝ × ℝ => E q.1)).continuousOn.mul
      hwcont).sub (by fun_prop : Continuous (fun q : ℝ × ℝ => δ * (3 + q.2 ^ 2))).continuousOn
  have hgx (s : ℝ) (hs : s ∈ Ioc 0 T) : ContDiff ℝ 2 (g s) := by
    exact (contDiff_const.mul (hx s hs)).sub (by fun_prop)
  have hgd (s : ℝ) (hs : s ∈ Ioc 0 T) (y : ℝ) (_hy : y ∈ Ioo (-R) R)
      (hgp : 0 < g s y) : ∃ d, HasDerivWithinAt (fun v => g v y) d (Iic s) s ∧
        d - iteratedDeriv 2 (g s) y < 0 := by
    obtain ⟨d, hdt, hdi⟩ := hd s hs y
    have hExp : HasDerivAt E (E s * (-K)) s := by
      simpa only [E, id_eq, mul_one] using (hasDerivAt_id s |>.const_mul (-K)).exp
    refine ⟨E s * (-K) * w s y + E s * d, ?_, ?_⟩
    · exact (hExp.hasDerivWithinAt.mul hdt).sub_const _
    · rw [second_deriv_scaled_sub_quad (E s) δ (hx s hs) y]
      have hfpos : 0 < E s * w s y := by
        dsimp only [g] at hgp
        have hnonneg : 0 ≤ δ * (3 + y ^ 2) := by positivity
        linarith
      have hmul := mul_nonpos_of_nonneg_of_nonpos (hEpos s).le hdi
      have hcoef := mul_nonneg (sub_nonneg.mpr hbK) hfpos.le
      have hquad := mul_nonneg hδ.le (sq_nonneg y)
      dsimp only [g] at hgp
      nlinarith
  have hg0 (y : ℝ) (_hy : y ∈ Icc (-R) R) : g 0 y ≤ 0 := by
    have hh := mul_nonpos_of_nonneg_of_nonpos (hEpos 0).le (h0 y)
    dsimp only [g]
    have hquad : 0 ≤ δ * (3 + y ^ 2) := by positivity
    linarith
  have hgL (s : ℝ) (hs : s ∈ Icc 0 T) : g s (-R) ≤ 0 := by
    dsimp only [g]
    rw [neg_sq]
    linarith [hbound s hs (-R)]
  have hgU (s : ℝ) (hs : s ∈ Icc 0 T) : g s R ≤ 0 := by
    dsimp only [g]
    linarith [hbound s hs R]
  have hgle := strict_comparison_rectangle T R hT hR g hgcont hgx hgd hg0 hgL hgU t ht x hxR
  dsimp only [g] at hgle
  have hquad : 0 < δ * (3 + x ^ 2) := by positivity
  nlinarith

/-- The constant of Lemma S5.1: `B₁(2^α + 1)` with `α = 1/(κ - 1)`, `d_α = 48α + 64α²`,
`B₁ = (2d_α/c)^α`. -/
def barrierB (κ c : ℝ) : ℝ :=
  (2 * (48 * (κ - 1)⁻¹ + 64 * ((κ - 1)⁻¹) ^ 2) / c) ^ (κ - 1)⁻¹ * (2 ^ (κ - 1)⁻¹ + 1)

private theorem spatial_barrier_hasDerivAt (α x : ℝ) (hx : x ∈ Ioo (-2 : ℝ) 2) :
    HasDerivAt (fun y : ℝ => (4 - y ^ 2) ^ (-2 * α))
      (4 * α * x * (4 - x ^ 2) ^ (-2 * α - 1)) x := by
  have hbase : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hh := ((hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_id x).pow 2)).rpow_const
    (p := -2 * α) (Or.inl hbase.ne')
  simp only [Pi.sub_def, Pi.pow_def, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    mul_one, zero_sub] at hh
  convert hh using 1
  ring

private theorem spatial_barrier_second_deriv (α x : ℝ) (hx : x ∈ Ioo (-2 : ℝ) 2) :
    iteratedDeriv 2 (fun y : ℝ => (4 - y ^ 2) ^ (-2 * α)) x =
      4 * α * (4 - x ^ 2) ^ (-2 * α - 1) +
        8 * α * (2 * α + 1) * x ^ 2 * (4 - x ^ 2) ^ (-2 * α - 2) := by
  have hbase : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have he : deriv (fun y : ℝ => (4 - y ^ 2) ^ (-2 * α)) =ᶠ[𝓝 x]
      (fun y => 4 * α * y * (4 - y ^ 2) ^ (-2 * α - 1)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact (spatial_barrier_hasDerivAt α y hy).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, he.deriv_eq]
  have hh := ((hasDerivAt_const x (4 : ℝ)).sub ((hasDerivAt_id x).pow 2)).rpow_const
    (p := -2 * α - 1) (Or.inl hbase.ne')
  simp only [Pi.sub_def, Pi.pow_def, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one,
    mul_one, zero_sub] at hh
  have hd := ((hasDerivAt_id x).const_mul (4 * α)).mul hh
  simp only [Pi.mul_def, id_eq, mul_one] at hd
  have heq : -2 * α - 1 - 1 = -2 * α - 2 := by ring
  rw [hd.deriv, heq]
  ring

private theorem spatial_barrier_second_deriv_le (α x : ℝ) (hα : 0 < α)
    (hx : x ∈ Ioo (-2 : ℝ) 2) :
    iteratedDeriv 2 (fun y : ℝ => (4 - y ^ 2) ^ (-2 * α)) x ≤
      (48 * α + 64 * α ^ 2) * (4 - x ^ 2) ^ (-2 * α - 2) := by
  have hbase : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have he : (4 - x ^ 2) ^ (-2 * α - 1) =
      (4 - x ^ 2) ^ (-2 * α - 2) * (4 - x ^ 2) := by
    rw [← Real.rpow_add_one hbase.ne']
    congr 1
    ring
  rw [spatial_barrier_second_deriv α x hx, he]
  have hp := Real.rpow_pos_of_pos hbase (-2 * α - 2)
  have hx4 : x ^ 2 ≤ 4 := by nlinarith [hx.1, hx.2]
  have hmul := mul_le_mul_of_nonneg_left hx4
    (show 0 ≤ (4 * α + 16 * α ^ 2) * (4 - x ^ 2) ^ (-2 * α - 2) by positivity)
  nlinarith

private theorem barrier_strict_supersolution (α κ c A B₁ B₀ t x : ℝ)
    (hα : 0 < α) (hκ : 1 < κ) (hc : 0 < c) (hB₁ : 0 < B₁) (hB₀ : 0 ≤ B₀)
    (hακ : α * κ = α + 1)
    (hcoef : c * B₁ ^ κ = 2 * (48 * α + 64 * α ^ 2) * B₁)
    (hforcing : A < c * B₀ ^ κ) (ht : 0 < t) (hx : x ∈ Ioo (-2 : ℝ) 2) :
    -c * ((B₁ * t ^ (-α) + B₀) + B₁ * (4 - x ^ 2) ^ (-2 * α)) ^ κ + A <
      -B₁ * α * t ^ (-α - 1) -
        B₁ * iteratedDeriv 2 (fun y : ℝ => (4 - y ^ 2) ^ (-2 * α)) x := by
  let a := t ^ (-α)
  let q := (4 - x ^ 2) ^ (-2 * α)
  let d := 48 * α + 64 * α ^ 2
  have ha : 0 < a := Real.rpow_pos_of_pos ht _
  have hbase : 0 < 4 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hq : 0 < q := Real.rpow_pos_of_pos hbase _
  have hd : α ≤ d := by dsimp only [d]; nlinarith [sq_nonneg α]
  have hak : a ^ κ = t ^ (-α - 1) := by
    dsimp only [a]
    rw [← Real.rpow_mul ht.le]
    congr 1
    nlinarith [hακ]
  have hqk : q ^ κ = (4 - x ^ 2) ^ (-2 * α - 2) := by
    dsimp only [q]
    rw [← Real.rpow_mul hbase.le]
    congr 1
    nlinarith [hακ]
  have hp₁ := Real.add_rpow_le_rpow_add (mul_nonneg hB₁.le ha.le) hB₀ hκ.le
  have hp₂ := Real.add_rpow_le_rpow_add
    (add_nonneg (mul_nonneg hB₁.le ha.le) hB₀) (mul_nonneg hB₁.le hq.le) hκ.le
  rw [Real.mul_rpow hB₁.le ha.le] at hp₁
  rw [Real.mul_rpow hB₁.le hq.le] at hp₂
  have hsum : B₁ ^ κ * a ^ κ + B₁ ^ κ * q ^ κ + B₀ ^ κ ≤
      ((B₁ * a + B₀) + B₁ * q) ^ κ := by linarith
  have hsumc := mul_le_mul_of_nonneg_left hsum hc.le
  have hcoef' : c * B₁ ^ κ = 2 * d * B₁ := hcoef
  have hsumc' : 2 * d * B₁ * a ^ κ + 2 * d * B₁ * q ^ κ + c * B₀ ^ κ ≤
      c * ((B₁ * a + B₀) + B₁ * q) ^ κ := by
    calc
      _ = (c * B₁ ^ κ) * a ^ κ + (c * B₁ ^ κ) * q ^ κ + c * B₀ ^ κ := by
        rw [hcoef']
      _ = c * (B₁ ^ κ * a ^ κ + B₁ ^ κ * q ^ κ + B₀ ^ κ) := by ring
      _ ≤ _ := hsumc
  have hsp := mul_le_mul_of_nonneg_left (spatial_barrier_second_deriv_le α x hα hx) hB₁.le
  rw [← hqk] at hsp
  have hda := mul_le_mul_of_nonneg_right hd (mul_nonneg hB₁.le (Real.rpow_nonneg ha.le κ))
  have ha₁ : 0 < B₁ * a ^ κ := mul_pos hB₁ (Real.rpow_pos_of_pos ha κ)
  have hq₁ : 0 < B₁ * q ^ κ := mul_pos hB₁ (Real.rpow_pos_of_pos hq κ)
  have hdpos : 0 < d := hα.trans_le hd
  change -c * ((B₁ * a + B₀) + B₁ * q) ^ κ + A < _
  rw [← hak]
  change B₁ * iteratedDeriv 2 (fun y : ℝ => (4 - y ^ 2) ^ (-2 * α)) x ≤
    B₁ * (d * q ^ κ) at hsp
  nlinarith [mul_pos hdpos ha₁, mul_pos hdpos hq₁]

private theorem exists_barrier_cutoff (α B M ε : ℝ) (hα : 0 < α) (hB : 0 < B)
    (hε : 0 < ε) : ∃ δ ∈ Ioo (0 : ℝ) ε, M < B * δ ^ (-α) := by
  have hlim := Tendsto.const_mul_atTop hB (tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos hα))
  have he := hlim.eventually (eventually_gt_atTop M)
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
  obtain ⟨δ, hδ, hM⟩ := (show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 ε ∧
      M < B * δ ^ (-α) from hsmall.and he).exists
  exact ⟨δ, hδ, hM⟩

private theorem barrier_parameters (κ c A : ℝ) (hκ : 1 < κ) (hc : 0 < c) (hA : 0 ≤ A) :
    let α := (κ - 1)⁻¹
    let d := 48 * α + 64 * α ^ 2
    let B₁ := (2 * d / c) ^ α
    let B₀ := (A / c) ^ (1 / κ) + 1
    0 < α ∧ 0 < B₁ ∧ 0 ≤ B₀ ∧ α * κ = α + 1 ∧
      c * B₁ ^ κ = 2 * d * B₁ ∧ A < c * B₀ ^ κ := by
  dsimp only
  let α := (κ - 1)⁻¹
  let d := 48 * α + 64 * α ^ 2
  have hα : 0 < α := inv_pos.mpr (sub_pos.mpr hκ)
  have hd : 0 < d := by dsimp only [d]; positivity
  have hbase : 0 < 2 * d / c := by positivity
  have hακ : α * κ = α + 1 := by
    dsimp only [α]
    field_simp
    ring
  have hcoef : c * ((2 * d / c) ^ α) ^ κ = 2 * d * (2 * d / c) ^ α := by
    rw [← Real.rpow_mul hbase.le, hακ, Real.rpow_add_one hbase.ne']
    field_simp
  have hroot : ((A / c) ^ (1 / κ)) ^ κ = A / c := by
    rw [← Real.rpow_mul (div_nonneg hA hc.le), one_div_mul_cancel (by linarith : κ ≠ 0),
      Real.rpow_one]
  have hs := Real.add_rpow_le_rpow_add
    (Real.rpow_nonneg (div_nonneg hA hc.le) (1 / κ)) (show (0 : ℝ) ≤ 1 by norm_num) hκ.le
  rw [hroot, Real.one_rpow] at hs
  have hsc := mul_le_mul_of_nonneg_left hs hc.le
  have hdiv : c * (A / c + 1) = A + c := by field_simp
  rw [hdiv] at hsc
  exact ⟨hα, Real.rpow_pos_of_pos hbase _, by positivity, hακ, hcoef, by linarith⟩

private theorem left_deriv_nonneg_of_max_from {f : ℝ → ℝ} {a t d : ℝ} (ht : a < t)
    (hd : HasDerivWithinAt f d (Iic t) t)
    (hm : ∀ s ∈ Icc a t, f s ≤ f t) : 0 ≤ d := by
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).mp hd.Iio_of_Iic
  apply ge_of_tendsto hs
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hst hs0
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm s ⟨hs0.le, hst.le⟩))
    (sub_nonpos.mpr hst.le)

/-- Lemma S5.1 (local barrier, classical form; `χ(t, ·)` of class `C²` on `ℝ`, as in its only use,
Proposition S5.2). -/
theorem local_barrier (κ c A : ℝ) (hκ : 1 < κ) (hc : 0 < c) (hA : 0 ≤ A) (χ : ℝ → ℝ → ℝ)
    (hχc : ContinuousOn (fun q : ℝ × ℝ ↦ χ q.1 q.2) (Set.Icc 0 1 ×ˢ Set.Icc (-2) 2))
    (hχ0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (-2 : ℝ) 2, 0 ≤ χ t x)
    (hx : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ContDiff ℝ 2 (χ t))
    (hd : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ x ∈ Set.Ioo (-2 : ℝ) 2, ∃ d,
      HasDerivWithinAt (fun s ↦ χ s x) d (Set.Iic t) t ∧
        d - iteratedDeriv 2 (χ t) x ≤ -c * χ t x ^ κ + A) :
    ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      χ t x ≤ barrierB κ c + (A / c) ^ (1 / κ) + 1 := by
  have _ := hχ0
  let α := (κ - 1)⁻¹
  let B₁ := (2 * (48 * α + 64 * α ^ 2) / c) ^ α
  let B₀ := (A / c) ^ (1 / κ) + 1
  obtain ⟨hα, hB₁, hB₀, hακ, hcoef, hforcing⟩ := barrier_parameters κ c A hκ hc hA
  change 0 < α at hα
  change 0 < B₁ at hB₁
  change 0 ≤ B₀ at hB₀
  let B : ℝ → ℝ → ℝ := fun t x => (B₁ * t ^ (-α) + B₀) +
    B₁ * (4 - x ^ 2) ^ (-2 * α)
  obtain ⟨qM, hqM, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(0, 0), by norm_num⟩ hχc
  let M := χ qM.1 qM.2
  have hbound (s y : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (-2 : ℝ) 2) :
      χ s y ≤ M := hM (show (s, y) ∈ _ from ⟨hs, hy⟩)
  obtain ⟨δ, hδ, hδM⟩ := exists_barrier_cutoff α B₁ M (1 / 2) hα hB₁ (by norm_num)
  obtain ⟨η, hη, hηM⟩ := exists_barrier_cutoff (2 * α) B₁ M 1 (by positivity) hB₁ zero_lt_one
  let R := Real.sqrt (4 - η)
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by linarith [hη.2])
  have hRsq : R ^ 2 = 4 - η := Real.sq_sqrt (by linarith [hη.2])
  have hR1 : 1 < R := by nlinarith [hη.2]
  have hR2 : R < 2 := by nlinarith [hη.1]
  have hsubset : Icc δ 1 ×ˢ Icc (-R) R ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-2 : ℝ) 2 := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    exact ⟨⟨hδ.1.le.trans hs.1, hs.2⟩, ⟨by linarith [hy.1], by linarith [hy.2]⟩⟩
  have hbase (y : ℝ) (hy : y ∈ Icc (-R) R) : 0 < 4 - y ^ 2 := by
    nlinarith [hy.1, hy.2, hRsq, hη.1]
  have hBcont : ContinuousOn (fun q : ℝ × ℝ => B q.1 q.2) (Icc δ 1 ×ˢ Icc (-R) R) := by
    intro q hq
    have htpos : 0 < q.1 := hδ.1.trans_le hq.1.1
    have htcont := (Real.continuousAt_rpow_const q.1 (-α) (Or.inl htpos.ne')).comp
      (continuous_fst.continuousAt (x := q))
    have hxcont := (Real.continuousAt_rpow_const (4 - q.2 ^ 2) (-2 * α)
      (Or.inl (hbase q.2 hq.2).ne')).comp (f := fun q : ℝ × ℝ => 4 - q.2 ^ 2)
        (show ContinuousAt (fun q : ℝ × ℝ => 4 - q.2 ^ 2) q from by fun_prop)
    exact (((continuousAt_const.mul htcont).add continuousAt_const).add
      (continuousAt_const.mul hxcont)).continuousWithinAt
  have hB0 (y : ℝ) (hy : y ∈ Icc (-R) R) : χ δ y < B δ y := by
    have hy2 : y ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have hχM := hbound δ y ⟨hδ.1.le, by linarith [hδ.2]⟩ hy2
    have hqnonneg : 0 ≤ B₁ * (4 - y ^ 2) ^ (-2 * α) :=
      mul_nonneg hB₁.le (Real.rpow_nonneg (hbase y hy).le _)
    dsimp only [B]
    linarith
  have hBx (s y : ℝ) (hs : s ∈ Icc δ 1) (hy : y = -R ∨ y = R) : χ s y < B s y := by
    have hyI : y ∈ Icc (-R) R := by rcases hy with rfl | rfl <;> constructor <;> linarith
    have hySq : y ^ 2 = R ^ 2 := by rcases hy with rfl | rfl <;> ring
    have hsq := hsubset (show (s, y) ∈ _ from ⟨hs, hyI⟩)
    have hχM := hbound s y hsq.1 hsq.2
    have hq : (4 - y ^ 2) ^ (-2 * α) = η ^ (-(2 * α)) := by rw [hySq, hRsq]; congr 1 <;> ring
    have htnonneg : 0 ≤ B₁ * s ^ (-α) :=
      mul_nonneg hB₁.le (Real.rpow_nonneg (hδ.1.le.trans hs.1) _)
    dsimp only [B]
    rw [hq]
    linarith
  have hcomparison : ∀ s ∈ Icc δ 1, ∀ y ∈ Icc (-R) R, χ s y ≤ B s y := by
    intro s hs y hy
    by_contra! hpos
    let g : ℝ → ℝ → ℝ := fun v z => χ v z - B v z
    obtain ⟨q, hq, hmax⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
      ⟨(δ, 0), ⟨⟨le_rfl, by linarith [hδ.2]⟩, ⟨by linarith, hRpos.le⟩⟩⟩
      ((hχc.mono hsubset).sub hBcont)
    have hqp : 0 < g q.1 q.2 :=
      (sub_pos.mpr hpos).trans_le (hmax (show (s, y) ∈ _ from ⟨hs, hy⟩))
    have hqt : δ < q.1 := by
      refine lt_of_le_of_ne hq.1.1 ?_
      intro he
      have hh := hB0 q.2 hq.2
      dsimp only [g] at hqp
      rw [← he] at hqp
      linarith
    have hqx : q.2 ∈ Ioo (-R) R := by
      constructor
      · refine lt_of_le_of_ne hq.2.1 ?_
        intro he
        have hh := hBx q.1 q.2 hq.1 (Or.inl he.symm)
        dsimp only [g] at hqp
        linarith
      · refine lt_of_le_of_ne hq.2.2 ?_
        intro he
        have hh := hBx q.1 q.2 hq.1 (Or.inr he)
        dsimp only [g] at hqp
        linarith
    have hqt0 : q.1 ∈ Ioc (0 : ℝ) 1 := ⟨hδ.1.trans hqt, hq.1.2⟩
    have hqx2 : q.2 ∈ Ioo (-2 : ℝ) 2 := ⟨by linarith [hqx.1], by linarith [hqx.2]⟩
    have hBdiff : ContDiffAt ℝ 2 (B q.1) q.2 := by
      have hh : ContDiffAt ℝ 2 (fun z : ℝ => 4 - z ^ 2) q.2 := by fun_prop
      exact contDiffAt_const.add (contDiffAt_const.mul (hh.rpow_const_of_ne (hbase q.2 hq.2).ne'))
    have hBxx : iteratedDeriv 2 (B q.1) q.2 =
        B₁ * iteratedDeriv 2 (fun z : ℝ => (4 - z ^ 2) ^ (-2 * α)) q.2 := by
      rw [iteratedDeriv_const_add (by decide), iteratedDeriv_const_mul_field]
    have hBt : HasDerivAt (fun v => B v q.2) (-B₁ * α * q.1 ^ (-α - 1)) q.1 := by
      have hp := (hasDerivAt_id q.1).rpow_const (p := -α) (Or.inl hqt0.1.ne')
      have hh := ((hp.const_mul B₁).add_const B₀).add_const
        (B₁ * (4 - q.2 ^ 2) ^ (-2 * α))
      simp only [id_eq, one_mul] at hh
      convert hh using 1
      ring
    obtain ⟨dχ, hdχ, hineq⟩ := hd q.1 hqt0 q.2 hqx2
    have hdt := hdχ.sub hBt.hasDerivWithinAt
    have htime : 0 ≤ dχ - (-B₁ * α * q.1 ^ (-α - 1)) :=
      left_deriv_nonneg_of_max_from hqt hdt fun v hv =>
        hmax (show (v, q.2) ∈ _ from ⟨⟨hv.1, hv.2.trans hq.1.2⟩, hq.2⟩)
    have hm : IsLocalMax (g q.1) q.2 := by
      apply IsMaxOn.isLocalMax (s := Icc (-R) R) _ (Icc_mem_nhds hqx.1 hqx.2)
      intro z hz
      exact hmax (show (q.1, z) ∈ _ from ⟨hq.1, hz⟩)
    have hsecond := second_deriv_nonpos_of_local_max hm
      ((hx q.1 hqt0).continuous.continuousAt.sub hBdiff.continuousAt)
    have hsecid : deriv (deriv (g q.1)) q.2 =
        iteratedDeriv 2 (χ q.1) q.2 - iteratedDeriv 2 (B q.1) q.2 := by
      have he : iteratedDeriv 2 (g q.1) q.2 = deriv (deriv (g q.1)) q.2 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [← he]
      exact iteratedDeriv_fun_sub (hx q.1 hqt0).contDiffAt hBdiff
    rw [hsecid, hBxx] at hsecond
    have hBpos : 0 < B q.1 q.2 := by
      have htPow := Real.rpow_pos_of_pos hqt0.1 (-α)
      have hxPow := Real.rpow_pos_of_pos (hbase q.2 hq.2) (-2 * α)
      dsimp only [B]
      positivity
    have hrpow := Real.rpow_le_rpow hBpos.le (by
      dsimp only [g] at hqp
      linarith : B q.1 q.2 ≤ χ q.1 q.2) (by linarith : 0 ≤ κ)
    have hmono := mul_le_mul_of_nonpos_left hrpow (neg_nonpos.mpr hc.le)
    have hstrict := barrier_strict_supersolution α κ c A B₁ B₀ q.1 q.2 hα hκ hc hB₁ hB₀
      hακ hcoef hforcing hqt0.1 hqx2
    change -c * (B q.1 q.2) ^ κ + A < _ at hstrict
    linarith
  intro t ht x hxx
  have htδ : t ∈ Icc δ 1 := ⟨by linarith [hδ.2, ht.1], ht.2⟩
  have hxR : x ∈ Icc (-R) R := ⟨by linarith [hxx.1], by linarith [hxx.2]⟩
  have hta : t ^ (-α) ≤ 2 ^ α := by
    have hh := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1 / 2) ht.1
      (neg_nonpos.mpr hα.le)
    have he : (1 / 2 : ℝ) ^ (-α) = 2 ^ α := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    exact hh.trans_eq he
  have hspace : (4 - x ^ 2) ^ (-2 * α) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · nlinarith [hxx.1, hxx.2]
    · linarith
  have htaB := mul_le_mul_of_nonneg_left hta hB₁.le
  have hspaceB := mul_le_mul_of_nonneg_left hspace hB₁.le
  have hh := hcomparison t htδ x hxR
  dsimp only [B, B₀] at hh
  change χ t x ≤ B₁ * (2 ^ α + 1) + (A / c) ^ (1 / κ) + 1
  linarith

end InfiniteVolume.Stochastic
