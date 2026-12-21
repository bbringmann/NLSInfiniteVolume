module

public import InfiniteVolume.Frozen.Defs.HolderNorm
public import InfiniteVolume.Frozen.Defs.SpaceTimeHolderNorm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Mixed space-time Hölder norms

`‖u‖_{C^α_t C^β_x(J × I)}`, undefined in the source (lines 1224, 1248, 1319), read as Hölder in
`t ∈ J` with values in `C^β_x(I)`, with the time seminorm over `0 < |t - s| ≤ 1` (the convention
of the frozen `holderNorm`); for `α = 0` it is the supremum in `t`. This is the reading of
Deviation 8 in `docs/ERRATA-AND-DEVIATIONS.md`, used for every `α ≥ 0`; it occurs only in
intermediate results.

Junk-value conventions use `ℝ≥0∞` arithmetic (`x / 0 = ⊤` for `x ≠ 0`; suprema over
empty sets are `0`).
-/

@[expose] public section

open scoped ENNReal

namespace InfiniteVolume

/-- `‖u‖_{C^α_t C^β_x(J × I)}` (the reading of Deviation 8):
Hölder in `t ∈ J` with values in `C^β_x(I)`, seminorm over `0 < |t - s| ≤ 1`; for `α = 0` only the
supremum in `t`. -/
noncomputable def mixedHolderNorm (α β : ℝ) (J I : Set ℝ) (u : ℝ × ℝ → ℂ) : ℝ≥0∞ :=
  (⨆ t ∈ J, holderNorm β I fun x ↦ u (t, x)) +
    if α = 0 then 0 else
      ⨆ (t ∈ J) (s ∈ J) (_ : 0 < |t - s| ∧ |t - s| ≤ 1),
        holderNorm β I (fun x ↦ u (t, x) - u (s, x)) / ENNReal.ofReal (|t - s| ^ α)

end InfiniteVolume

end

public section

open Filter
open scoped ENNReal
open scoped Topology

namespace InfiniteVolume

private theorem lowerSemicontinuous_holderNorm (α : ℝ) (I : Set ℝ) :
    LowerSemicontinuous fun f : C(ℝ, ℂ) ↦ holderNorm α I f := by
  classical
  have hhead : LowerSemicontinuous fun f : C(ℝ, ℂ) ↦ ⨆ x ∈ I, ‖f x‖ₑ := by
    apply lowerSemicontinuous_biSup
    intro x hx
    exact (continuous_enorm.comp (continuous_eval_const x)).lowerSemicontinuous
  have hsemi : LowerSemicontinuous fun f : C(ℝ, ℂ) ↦
      ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
        ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := by
    apply lowerSemicontinuous_biSup
    intro x hx
    apply lowerSemicontinuous_biSup
    intro y hy
    apply lowerSemicontinuous_iSup
    intro hxy
    have hd : 0 < ENNReal.ofReal (|x - y| ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hxy.1 α)
    have evx : Continuous fun f : C(ℝ, ℂ) ↦ f x := continuous_eval_const x
    have evy : Continuous fun f : C(ℝ, ℂ) ↦ f y := continuous_eval_const y
    have hcont :=
      (ENNReal.continuous_div_const _ hd.ne').comp
        (continuous_enorm.comp (evx.sub evy))
    exact hcont.lowerSemicontinuous
  by_cases hα : α = 0
  · simpa only [holderNorm, ite_eq_left hα, add_zero] using hhead
  · simpa only [holderNorm, ite_eq_right hα] using hhead.add hsemi

theorem mixedHolderNorm_zero_left (β T : ℝ) (I : Set ℝ) (u : ℝ × ℝ → ℂ) :
    mixedHolderNorm 0 β (Set.Icc (-T) T) I u = spaceTimeHolderNorm β T I u := by
  simp [mixedHolderNorm, spaceTimeHolderNorm]

theorem holderNorm_add_le (α : ℝ) (I : Set ℝ) (f g : ℝ → ℂ) :
    holderNorm α I (f + g) ≤ holderNorm α I f + holderNorm α I g := by
  classical
  unfold holderNorm
  by_cases hα : α = 0
  · simp only [ite_eq_left hα, add_zero]
    apply iSup₂_le
    intro x hx
    calc
      ‖(f + g) x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ := by
        simpa using (enorm_add_le (f x) (g x))
      _ ≤ (⨆ x ∈ I, ‖f x‖ₑ) + ⨆ x ∈ I, ‖g x‖ₑ :=
        add_le_add (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
          (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
  · simp only [ite_eq_right hα]
    have hhead :
        (⨆ x ∈ I, ‖(f + g) x‖ₑ) ≤
          (⨆ x ∈ I, ‖f x‖ₑ) + ⨆ x ∈ I, ‖g x‖ₑ := by
      apply iSup₂_le
      intro x hx
      calc
        ‖(f + g) x‖ₑ ≤ ‖f x‖ₑ + ‖g x‖ₑ := by
          simpa using (enorm_add_le (f x) (g x))
        _ ≤ (⨆ x ∈ I, ‖f x‖ₑ) + ⨆ x ∈ I, ‖g x‖ₑ :=
          add_le_add (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
            (le_iSup_of_le x (le_iSup_of_le hx le_rfl))
    have hsemi :
        (⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
          ‖(f + g) x - (f + g) y‖ₑ / ENNReal.ofReal (|x - y| ^ α)) ≤
          (⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
            ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α)) +
          ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
            ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := by
      apply iSup₂_le
      intro x hx
      apply iSup₂_le
      intro y hy
      apply iSup_le
      intro hxy
      have hnum :
          ‖(f + g) x - (f + g) y‖ₑ ≤ ‖f x - f y‖ₑ + ‖g x - g y‖ₑ := by
        rw [show (f + g) x - (f + g) y = (f x - f y) + (g x - g y) by
          simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]]
        exact enorm_add_le _ _
      calc
        _ ≤ (‖f x - f y‖ₑ + ‖g x - g y‖ₑ) / ENNReal.ofReal (|x - y| ^ α) :=
          ENNReal.div_le_div_right hnum _
        _ = ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α) +
            ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := ENNReal.add_div
        _ ≤ (⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
              ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α)) +
            ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
              ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := by
          apply add_le_add
          · exact le_iSup_of_le x (le_iSup_of_le hx <| le_iSup_of_le y <|
              le_iSup_of_le hy <| le_iSup_of_le hxy le_rfl)
          · exact le_iSup_of_le x (le_iSup_of_le hx <| le_iSup_of_le y <|
              le_iSup_of_le hy <| le_iSup_of_le hxy le_rfl)
    calc
      _ ≤ ((⨆ x ∈ I, ‖f x‖ₑ) + (⨆ x ∈ I, ‖g x‖ₑ)) +
            ((⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
                ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α)) +
              (⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
                ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α))) :=
          add_le_add hhead hsemi
      _ = ((⨆ x ∈ I, ‖f x‖ₑ) +
            (⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
              ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α))) +
          ((⨆ x ∈ I, ‖g x‖ₑ) +
            (⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
              ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α))) := by ac_rfl

theorem holderNorm_mono_set (α : ℝ) {I J : Set ℝ} (hIJ : I ⊆ J) (f : ℝ → ℂ) :
    holderNorm α I f ≤ holderNorm α J f := by
  classical
  unfold holderNorm
  apply add_le_add
  · apply iSup₂_le
    intro x hx
    exact le_iSup_of_le x (le_iSup_of_le (hIJ hx) le_rfl)
  · by_cases hα : α = 0
    · simp only [ite_eq_left hα]
      exact le_rfl
    · simp only [ite_eq_right hα]
      apply iSup₂_le
      intro x hx
      apply iSup₂_le
      intro y hy
      apply iSup_le
      intro hxy
      exact le_iSup_of_le x (le_iSup_of_le (hIJ hx) <| le_iSup_of_le y <|
        le_iSup_of_le (hIJ hy) <| le_iSup_of_le hxy le_rfl)

theorem holderNorm_mono_exponent {α α' : ℝ} (hα : 0 ≤ α) (hαα' : α ≤ α') (I : Set ℝ)
    (f : ℝ → ℂ) : holderNorm α I f ≤ holderNorm α' I f := by
  classical
  unfold holderNorm
  by_cases hzero : α = 0
  · simp only [ite_eq_left hzero, add_zero]
    exact le_add_of_nonneg_right bot_le
  · have hzero' : α' ≠ 0 := by
      intro h
      apply hzero
      exact le_antisymm (h ▸ hαα') (h ▸ hα)
    simp only [ite_eq_right hzero, ite_eq_right hzero']
    apply add_le_add le_rfl
    apply iSup₂_le
    intro x hx
    apply iSup₂_le
    intro y hy
    apply iSup_le
    intro hxy
    have hpow : |x - y| ^ α' ≤ |x - y| ^ α :=
      Real.rpow_le_rpow_of_exponent_ge hxy.1 hxy.2 hαα'
    calc
      _ ≤ ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α') :=
        ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal hpow) _
      _ ≤ ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
          ‖f x - f y‖ₑ / ENNReal.ofReal (|x - y| ^ α') :=
        le_iSup_of_le x (le_iSup_of_le hx <| le_iSup_of_le y <|
          le_iSup_of_le hy <| le_iSup_of_le hxy le_rfl)

theorem holderNorm_le_of_tendsto (α : ℝ) (I : Set ℝ) (F : ℕ → ℝ → ℂ)
    (f : ℝ → ℂ)
    (hF : ∀ x ∈ I, Tendsto (fun n ↦ F n x) atTop (𝓝 (f x))) (B : ℝ≥0∞)
    (hB : ∀ᶠ n in atTop, holderNorm α I (F n) ≤ B) : holderNorm α I f ≤ B := by
  classical
  let X := {x : ℝ // x ∈ I}
  let P := {p : X × X // 0 < |p.1.1 - p.2.1| ∧ |p.1.1 - p.2.1| ≤ 1}
  let headAt (g : ℝ → ℂ) (o : Option X) : ℝ≥0∞ :=
    o.elim 0 fun x ↦ ‖g x.1‖ₑ
  let semiAt (g : ℝ → ℂ) (o : Option P) : ℝ≥0∞ :=
    o.elim 0 fun p ↦
      if α = 0 then 0 else
        ‖g p.1.1.1 - g p.1.2.1‖ₑ /
          ENNReal.ofReal (|p.1.1.1 - p.1.2.1| ^ α)
  have hhead_eq (g : ℝ → ℂ) :
      (⨆ o : Option X, headAt g o) = ⨆ x ∈ I, ‖g x‖ₑ := by
    calc
      (⨆ o : Option X, headAt g o) = ⨆ x : X, ‖g x.1‖ₑ := by
        rw [iSup_option]
        simp [headAt]
      _ = ⨆ x ∈ I, ‖g x‖ₑ := by rw [iSup_subtype]
  have hpair_eq (g : ℝ → ℂ) :
      (⨆ p : P, ‖g p.1.1.1 - g p.1.2.1‖ₑ /
          ENNReal.ofReal (|p.1.1.1 - p.1.2.1| ^ α)) =
        ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
          ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := by
    calc
      _ = ⨆ z : X × X, ⨆ _ : 0 < |z.1.1 - z.2.1| ∧ |z.1.1 - z.2.1| ≤ 1,
          ‖g z.1.1 - g z.2.1‖ₑ /
            ENNReal.ofReal (|z.1.1 - z.2.1| ^ α) := by
        rw [iSup_subtype]
      _ = ⨆ x : X, ⨆ y : X, ⨆ _ : 0 < |x.1 - y.1| ∧ |x.1 - y.1| ≤ 1,
          ‖g x.1 - g y.1‖ₑ / ENNReal.ofReal (|x.1 - y.1| ^ α) := by
        rw [iSup_prod]
      _ = ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
          ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := by
        simp_rw [X, iSup_subtype]
  have hsemi_eq (g : ℝ → ℂ) :
      (⨆ o : Option P, semiAt g o) =
        if α = 0 then 0 else
          ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
            ‖g x - g y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := by
    by_cases hα : α = 0
    · rw [ite_eq_left hα]
      have hzero (o : Option P) : semiAt g o = 0 := by
        cases o <;> simp [semiAt, hα]
      simp_rw [hzero]
      simp
    · rw [ite_eq_right hα]
      calc
        (⨆ o : Option P, semiAt g o) =
            ⨆ p : P, ‖g p.1.1.1 - g p.1.2.1‖ₑ /
              ENNReal.ofReal (|p.1.1.1 - p.1.2.1| ^ α) := by
          rw [iSup_option]
          simp [semiAt, hα]
        _ = _ := hpair_eq g
  have hnorm_eq (g : ℝ → ℂ) :
      holderNorm α I g =
        (⨆ o : Option X, headAt g o) + ⨆ o : Option P, semiAt g o := by
    unfold holderNorm
    rw [← hhead_eq g, ← hsemi_eq g]
  have hhead_le (n : ℕ) (x : X) :
      ‖F n x.1‖ₑ ≤ holderNorm α I (F n) := by
    unfold holderNorm
    have hhead : ‖F n x.1‖ₑ ≤ ⨆ y ∈ I, ‖F n y‖ₑ :=
      le_iSup₂_of_le x.1 x.2 le_rfl
    exact hhead.trans (le_add_of_nonneg_right (zero_le : (0 : ℝ≥0∞) ≤ _))
  have hsemi_le (n : ℕ) (p : P) :
      semiAt (F n) (some p) ≤ holderNorm α I (F n) := by
    by_cases hα : α = 0
    · simp only [semiAt, Option.elim_some, ite_eq_left hα]
      unfold holderNorm
      simp only [ite_eq_left hα, add_zero]
      exact bot_le
    · simp only [semiAt, Option.elim_some, ite_eq_right hα]
      unfold holderNorm
      simp only [ite_eq_right hα]
      have hq :
          ‖F n p.1.1.1 - F n p.1.2.1‖ₑ /
              ENNReal.ofReal (|p.1.1.1 - p.1.2.1| ^ α) ≤
            ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
              ‖F n x - F n y‖ₑ / ENNReal.ofReal (|x - y| ^ α) := by
        exact le_iSup₂_of_le p.1.1.1 p.1.1.2 <| le_iSup₂_of_le p.1.2.1 p.1.2.2 <|
          le_iSup_of_le p.2 le_rfl
      exact hq.trans (le_add_of_nonneg_left (zero_le : (0 : ℝ≥0∞) ≤ _))
  have hboth_le (n : ℕ) (x : X) (p : P) :
      headAt (F n) (some x) + semiAt (F n) (some p) ≤ holderNorm α I (F n) := by
    by_cases hα : α = 0
    · simp only [headAt, Option.elim_some, semiAt, ite_eq_left hα]
      unfold holderNorm
      simp only [ite_eq_left hα, add_zero]
      exact le_iSup₂_of_le x.1 x.2 le_rfl
    · simp only [headAt, Option.elim_some, semiAt, ite_eq_right hα]
      unfold holderNorm
      simp only [ite_eq_right hα]
      apply add_le_add
      · exact le_iSup₂_of_le x.1 x.2 le_rfl
      · exact le_iSup₂_of_le p.1.1.1 p.1.1.2 <|
          le_iSup₂_of_le p.1.2.1 p.1.2.2 <| le_iSup_of_le p.2 le_rfl
  have hhead_tendsto (o : Option X) :
      Tendsto (fun n ↦ headAt (F n) o) atTop (𝓝 (headAt f o)) := by
    cases o with
    | none => simp [headAt]
    | some x =>
      simpa only [headAt, Option.elim_some] using (hF x.1 x.2).enorm
  have hsemi_tendsto (o : Option P) :
      Tendsto (fun n ↦ semiAt (F n) o) atTop (𝓝 (semiAt f o)) := by
    cases o with
    | none => simp [semiAt]
    | some p =>
      by_cases hα : α = 0
      · simp only [semiAt, Option.elim_some, ite_eq_left hα]
        exact tendsto_const_nhds
      · simp only [semiAt, Option.elim_some, ite_eq_right hα]
        have hd : 0 < ENNReal.ofReal (|p.1.1.1 - p.1.2.1| ^ α) :=
          ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos p.2.1 α)
        have hdiff :
            Tendsto (fun n ↦ F n p.1.1.1 - F n p.1.2.1) atTop
              (𝓝 (f p.1.1.1 - f p.1.2.1)) :=
          (hF p.1.1.1 p.1.1.2).sub (hF p.1.2.1 p.1.2.2)
        have hnorm := (continuous_enorm.tendsto _).comp hdiff
        exact (ENNReal.continuous_div_const _ hd.ne').continuousAt.tendsto.comp hnorm
  have hterm_le (o : Option X) (p : Option P) :
      headAt f o + semiAt f p ≤ B := by
    apply le_of_tendsto ((hhead_tendsto o).add (hsemi_tendsto p))
    filter_upwards [hB] with n hn
    cases o with
    | none =>
      cases p with
      | none => simp [headAt, semiAt]
      | some p =>
        simpa only [headAt, Option.elim_none, semiAt, Option.elim_some, zero_add] using
          (hsemi_le n p).trans hn
    | some x =>
      cases p with
      | none =>
        simpa only [headAt, Option.elim_some, semiAt, Option.elim_none, add_zero] using
          (hhead_le n x).trans hn
      | some p =>
        simpa only [headAt, Option.elim_some, semiAt, Option.elim_some] using
          (hboth_le n x p).trans hn
  have hsup :
      (⨆ o : Option X, headAt f o) + ⨆ o : Option P, semiAt f o ≤ B := by
    apply ENNReal.iSup_add_iSup_le
    intro o p
    exact hterm_le o p
  rw [hnorm_eq f]
  exact hsup

theorem spaceTimeHolderNorm_add_le (α T : ℝ) (I : Set ℝ) (u v : ℝ × ℝ → ℂ) :
    spaceTimeHolderNorm α T I (u + v) ≤
      spaceTimeHolderNorm α T I u + spaceTimeHolderNorm α T I v := by
  classical
  unfold spaceTimeHolderNorm
  apply iSup₂_le
  intro t ht
  calc
    holderNorm α I (fun x ↦ (u + v) (t, x)) ≤
        holderNorm α I (fun x ↦ u (t, x)) + holderNorm α I (fun x ↦ v (t, x)) :=
      holderNorm_add_le α I _ _
    _ ≤ (⨆ t ∈ Set.Icc (-T) T, holderNorm α I fun x ↦ u (t, x)) +
        ⨆ t ∈ Set.Icc (-T) T, holderNorm α I fun x ↦ v (t, x) :=
      add_le_add (le_iSup_of_le t (le_iSup_of_le ht le_rfl))
        (le_iSup_of_le t (le_iSup_of_le ht le_rfl))

theorem spaceTimeHolderNorm_mono {α α' T T' : ℝ} {I J : Set ℝ} (hα : 0 ≤ α)
    (hαα' : α ≤ α') (hT : T ≤ T') (hIJ : I ⊆ J) (u : ℝ × ℝ → ℂ) :
    spaceTimeHolderNorm α T I u ≤ spaceTimeHolderNorm α' T' J u := by
  classical
  unfold spaceTimeHolderNorm
  apply iSup₂_le
  intro t ht
  have ht' : t ∈ Set.Icc (-T') T' := Set.Icc_subset_Icc (neg_le_neg hT) hT ht
  exact le_iSup_of_le t (le_iSup_of_le ht' <|
    (holderNorm_mono_exponent hα hαα' I _).trans (holderNorm_mono_set α' hIJ _))

theorem spaceTimeHolderNorm_le_of_tendsto (α T : ℝ) (I : Set ℝ)
    (F : ℕ → ℝ × ℝ → ℂ)
    (f : ℝ × ℝ → ℂ) (hF : ∀ z, Tendsto (fun n ↦ F n z) atTop (𝓝 (f z)))
    (B : ℝ≥0∞)
    (hB : ∀ᶠ n in atTop, spaceTimeHolderNorm α T I (F n) ≤ B) :
    spaceTimeHolderNorm α T I f ≤ B := by
  classical
  unfold spaceTimeHolderNorm
  apply iSup₂_le
  intro t ht
  apply holderNorm_le_of_tendsto α I (fun n x ↦ F n (t, x)) (fun x ↦ f (t, x))
  · intro x hx
    exact hF (t, x)
  · filter_upwards [hB] with n hn
    exact (le_iSup₂_of_le t ht le_rfl).trans hn

private theorem continuous_timeSlice (t : ℝ) :
    Continuous fun u : C(ℝ × ℝ, ℂ) ↦ u.curry t := by
  have hcurry :
      Continuous fun u : C(ℝ × ℝ, ℂ) ↦ u.curry := ContinuousMap.continuous_curry
  have heval : Continuous fun v : C(ℝ, C(ℝ, ℂ)) ↦ v t := continuous_eval_const t
  exact heval.comp hcurry

private theorem lowerSemicontinuous_spatialDifference (β t s : ℝ) (I : Set ℝ) :
    LowerSemicontinuous fun u : C(ℝ × ℝ, ℂ) ↦
      holderNorm β I (fun x ↦ u (t, x) - u (s, x)) := by
  classical
  have hhead : LowerSemicontinuous fun u : C(ℝ × ℝ, ℂ) ↦
      ⨆ x ∈ I, ‖u (t, x) - u (s, x)‖ₑ := by
    apply lowerSemicontinuous_biSup
    intro x hx
    exact (continuous_enorm.comp
      ((continuous_eval_const (t, x)).sub (continuous_eval_const (s, x)))).lowerSemicontinuous
  have hsemi : LowerSemicontinuous fun u : C(ℝ × ℝ, ℂ) ↦
      ⨆ x ∈ I, ⨆ y ∈ I, ⨆ _ : 0 < |x - y| ∧ |x - y| ≤ 1,
        ‖(u (t, x) - u (s, x)) - (u (t, y) - u (s, y))‖ₑ /
          ENNReal.ofReal (|x - y| ^ β) := by
    apply lowerSemicontinuous_biSup
    intro x hx
    apply lowerSemicontinuous_biSup
    intro y hy
    apply lowerSemicontinuous_iSup
    intro hxy
    have hd : 0 < ENNReal.ofReal (|x - y| ^ β) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hxy.1 β)
    have hdx : Continuous fun u : C(ℝ × ℝ, ℂ) ↦ u (t, x) - u (s, x) :=
      (continuous_eval_const (t, x)).sub (continuous_eval_const (s, x))
    have hdy : Continuous fun u : C(ℝ × ℝ, ℂ) ↦ u (t, y) - u (s, y) :=
      (continuous_eval_const (t, y)).sub (continuous_eval_const (s, y))
    have hcont :=
      (ENNReal.continuous_div_const _ hd.ne').comp
        (continuous_enorm.comp (hdx.sub hdy))
    exact hcont.lowerSemicontinuous
  by_cases hβ : β = 0
  · simpa only [holderNorm, ite_eq_left hβ, add_zero] using hhead
  · simpa only [holderNorm, ite_eq_right hβ] using hhead.add hsemi

private theorem lowerSemicontinuous_mixedHolderNorm (α β : ℝ) (J I : Set ℝ) :
    LowerSemicontinuous fun u : C(ℝ × ℝ, ℂ) ↦ mixedHolderNorm α β J I u := by
  classical
  have hhead : LowerSemicontinuous fun u : C(ℝ × ℝ, ℂ) ↦
      ⨆ t ∈ J, holderNorm β I (fun x ↦ u (t, x)) := by
    apply lowerSemicontinuous_biSup
    intro t ht
    have heq :
        (fun u : C(ℝ × ℝ, ℂ) ↦ holderNorm β I (fun x ↦ u (t, x))) =
          fun u ↦ holderNorm β I (u.curry t) := by
      funext u
      congr 1
    rw [heq]
    exact (lowerSemicontinuous_holderNorm β I).comp (continuous_timeSlice t)
  have hsemi : LowerSemicontinuous fun u : C(ℝ × ℝ, ℂ) ↦
      ⨆ t ∈ J, ⨆ s ∈ J, ⨆ _ : 0 < |t - s| ∧ |t - s| ≤ 1,
        holderNorm β I (fun x ↦ u (t, x) - u (s, x)) / ENNReal.ofReal (|t - s| ^ α) := by
    apply lowerSemicontinuous_biSup
    intro t ht
    apply lowerSemicontinuous_biSup
    intro s hs
    apply lowerSemicontinuous_iSup
    intro hts
    have hd : 0 < ENNReal.ofReal (|t - s| ^ α) :=
      ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hts.1 α)
    have hnorm := lowerSemicontinuous_spatialDifference β t s I
    exact (ENNReal.continuous_div_const _ hd.ne').comp_lowerSemicontinuous hnorm
      (fun x y hxy ↦ ENNReal.div_le_div_right hxy _)
  by_cases hα : α = 0
  · simpa only [mixedHolderNorm, ite_eq_left hα, add_zero] using hhead
  · simpa only [mixedHolderNorm, ite_eq_right hα] using hhead.add hsemi

theorem measurable_holderNorm (α a b : ℝ) :
    Measurable fun f : C(ℝ, ℂ) ↦ holderNorm α (Set.Icc a b) f := by
  exact (lowerSemicontinuous_holderNorm α (Set.Icc a b)).measurable

theorem measurable_mixedHolderNorm (α β a b c d : ℝ) :
    Measurable fun u : C(ℝ × ℝ, ℂ) ↦
      mixedHolderNorm α β (Set.Icc a b) (Set.Icc c d) u := by
  exact (lowerSemicontinuous_mixedHolderNorm α β (Set.Icc a b) (Set.Icc c d)).measurable

end InfiniteVolume

end
