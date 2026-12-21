module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Couplings

Couplings of two laws (the set `Γ(μ, ν)` of tex L1036–1039), the product coupling, and the
glued chain of couplings with prescribed adjacent pair laws (disintegration by `condKernel`
and `Kernel.trajMeasure`; Deviation 18 in `docs/ERRATA-AND-DEVIATIONS.md`).
-/

@[expose] public noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace BoundedContinuousFunction

namespace InfiniteVolume

/-- `γ` is a coupling of `μ` and `ν`: its marginals are `μ` and `ν` (the set `Γ(μ, ν)` of tex
L1036–1039, on the carrier `X`). -/
def IsCoupling {X : Type*} [MeasurableSpace X] (μ ν : Measure X) (γ : Measure (X × X)) : Prop :=
  γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν

/-- A coupling of probability measures is a probability measure. -/
theorem IsCoupling.isProbabilityMeasure {X : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {γ : Measure (X × X)} (hγ : IsCoupling μ ν γ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure γ := by
  have hmap : IsProbabilityMeasure (γ.map Prod.fst) := by
    rw [hγ.1]
    infer_instance
  let := hmap
  exact Measure.isProbabilityMeasure_of_map measurable_fst.aemeasurable

/-- The product coupling. -/
theorem isCoupling_prod {X : Type*} [MeasurableSpace X] (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsCoupling μ ν (μ.prod ν) := by
  constructor <;> simp

private theorem map_compProd_comap {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (κ : Kernel B C) [SFinite μ] [IsSFiniteKernel κ]
    (f : A → B) (hf : Measurable f) :
    (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) = (μ.map f) ⊗ₘ κ := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs]
  rw [Measure.compProd_apply (hs.preimage (by fun_prop))]
  rw [Measure.compProd_apply hs]
  simp only [Kernel.comap_apply']
  have hsection (b : B) : Measurable (fun x : B ↦ κ b (Prod.mk x ⁻¹' s)) := by
    exact measurable_measure_prodMk_left (ν := κ b) hs
  have hm : Measurable (fun b ↦ κ b (Prod.mk b ⁻¹' s)) := by
    let δ : Kernel B (B × C) := (Kernel.id ∥ₖ κ).comap (fun b ↦ (b, b)) (by fun_prop)
    have hm' := δ.measurable_coe hs
    have heq : (fun b ↦ δ b s) = fun b ↦ κ b (Prod.mk b ⁻¹' s) := by
      funext b
      simp [δ, Kernel.parallelComp_apply, Kernel.id_apply,
        Measure.prod_apply hs, MeasureTheory.lintegral_dirac' b (hsection b)]
    exact heq ▸ hm'
  rw [MeasureTheory.lintegral_map' hm.aemeasurable hf.aemeasurable]
  congr 1

/-- Gluing (Deviation 18): couplings `γ n ∈ Γ(ν (n+1), ν n)` are the consecutive pair
laws of one process (disintegrate `γ n` over its second marginal, `Measure.condKernel`; iterate the
kernels, `Kernel.trajMeasure`). -/
theorem exists_glued_chain {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] [Nonempty X] (ν : ℕ → Measure X) [∀ n, IsProbabilityMeasure (ν n)]
    (γ : ℕ → Measure (X × X)) (hγ : ∀ n, IsCoupling (ν (n + 1)) (ν n) (γ n)) :
    ∃ Q : Measure (ℕ → X), IsProbabilityMeasure Q ∧
      (∀ n, Q.map (fun x ↦ x n) = ν n) ∧
      ∀ n, Q.map (fun x ↦ (x (n + 1), x n)) = γ n := by
  classical
  let ρ : ℕ → Measure (X × X) := fun n ↦ (γ n).map Prod.swap
  have hρfst (n : ℕ) : (ρ n).fst = ν n := by
    dsimp [ρ, Measure.fst]
    rw [Measure.map_map measurable_fst measurable_swap]
    simpa [Function.comp_def, Measure.snd] using (hγ n).2
  have hρsnd (n : ℕ) : (ρ n).snd = ν (n + 1) := by
    dsimp [ρ, Measure.snd]
    rw [Measure.map_map measurable_snd measurable_swap]
    simpa [Function.comp_def, Measure.fst] using (hγ n).1
  have (n : ℕ) : IsProbabilityMeasure (ρ n) := by
    have : IsProbabilityMeasure (γ n) := (hγ n).isProbabilityMeasure
    dsimp [ρ]
    infer_instance
  have hcond (n : ℕ) : (ν n).bind (ρ n).condKernel = ν (n + 1) := by
    calc
      (ν n).bind (ρ n).condKernel = (ρ n).fst.bind (ρ n).condKernel := by rw [hρfst]
      _ = (ρ n).snd := by
        rw [← Measure.snd_compProd, Measure.disintegrate]
      _ = ν (n + 1) := hρsnd n
  let κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, X) X := fun n ↦
    (ρ n).condKernel.comap (fun x ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop)
  have (n : ℕ) : IsMarkovKernel (κ n) := by
    dsimp [κ]
    infer_instance
  let Q : Measure (ℕ → X) := Kernel.trajMeasure (X := fun _ ↦ X) (ν 0) κ
  have hQprob : IsProbabilityMeasure Q := by
    dsimp [Q]
    infer_instance
  have htraj0 : (Kernel.traj (X := fun _ ↦ X) κ 0).map (fun x : ℕ → X ↦ x 0) =
      Kernel.deterministic (fun x : Π i : Finset.Iic 0, X ↦
        x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop) := by
    rw [show (fun x : ℕ → X ↦ x 0) =
        (fun y : Π i : Finset.Iic 0, X ↦
          y ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘ Preorder.frestrictLe 0 by
          funext x
          rfl]
    rw [Kernel.map_comp_right _ (Preorder.measurable_frestrictLe _) (by fun_prop),
      Kernel.traj_map_frestrictLe,
      Kernel.partialTraj_self]
    exact Kernel.id_map (by fun_prop)
  have hlast (n : ℕ) : Q.map (fun x ↦ x n) = ν n := by
    induction n with
    | zero =>
        dsimp [Q, Kernel.trajMeasure]
        let e : X ≃ᵐ (Π i : Finset.Iic 0, X) :=
          (MeasurableEquiv.piUnique (fun _ : Finset.Iic 0 ↦ X)).symm
        have heval : (fun f : Π i : Finset.Iic 0, X ↦ f
            ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘ e = id := by
          funext x
          simp [e]
        change Measure.map (fun x : ℕ → X ↦ x 0)
          ((Kernel.traj (X := fun _ ↦ X) κ 0) ∘ₘ Measure.map e (ν 0)) = ν 0
        calc
          _ = ((Kernel.traj (X := fun _ ↦ X) κ 0).map
              (fun x : ℕ → X ↦ x 0)) ∘ₘ Measure.map e (ν 0) := by
                exact Measure.map_comp (Measure.map e (ν 0))
                  (Kernel.traj (X := fun _ ↦ X) κ 0) (by fun_prop)
          _ = Kernel.deterministic
              (fun x : Π i : Finset.Iic 0, X ↦
                x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop) ∘ₘ
                Measure.map e (ν 0) := by rw [htraj0]
          _ = Measure.map
              (fun x : Π i : Finset.Iic 0, X ↦
                x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) (Measure.map e (ν 0)) :=
                Measure.deterministic_comp_eq_map (by fun_prop)
          _ = _ := by
                rw [Measure.map_map (hg := measurable_pi_apply
                  ⟨0, Finset.mem_Iic.mpr le_rfl⟩) (hf := e.measurable)]
                rw [heval, Measure.map_id]
    | succ n ih =>
        have hpref : (Q.map (Preorder.frestrictLe n) ⊗ₘ κ n) =
            Q.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
          exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
            (X := fun _ ↦ X) (μ₀ := ν 0) (κ := κ) (a := n)
        have hnext : Q.map (fun x ↦ x (n + 1)) =
            κ n ∘ₘ (Q.map (Preorder.frestrictLe n)) := by
          calc
            Q.map (fun x ↦ x (n + 1)) =
                (Q.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))).snd := by
                  rw [Measure.snd, Measure.map_map measurable_snd (by fun_prop)]
                  congr 1
            _ = (Q.map (Preorder.frestrictLe n) ⊗ₘ κ n).snd := by rw [← hpref]
            _ = κ n ∘ₘ (Q.map (Preorder.frestrictLe n)) := Measure.snd_compProd _ _
        rw [hnext]
        calc
          κ n ∘ₘ Q.map (Preorder.frestrictLe n) =
              (fun x ↦ κ n (Preorder.frestrictLe n x)) ∘ₘ Q := by
                exact Measure.bind_map (Preorder.measurable_frestrictLe n).aemeasurable
                  (κ n).aemeasurable
          _ = (ρ n).condKernel ∘ₘ Q.map (fun x ↦ x n) := by
                change (fun x ↦ (ρ n).condKernel (x n)) ∘ₘ Q =
                  (ρ n).condKernel ∘ₘ Q.map (fun x ↦ x n)
                exact (Measure.bind_map
                  (measurable_pi_apply n).aemeasurable
                  (ρ n).condKernel.aemeasurable).symm
          _ = ν (n + 1) := by rw [ih, hcond]
  refine ⟨Q, hQprob, hlast, ?_⟩
  intro n
  -- The trajectory identity gives the joint law of the full history and the next point.
  have hpref : (Q.map (Preorder.frestrictLe n) ⊗ₘ κ n) =
      Q.map (fun x ↦ (Preorder.frestrictLe n x, x (n + 1))) := by
    exact Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
      (X := fun _ ↦ X) (μ₀ := ν 0) (κ := κ) (a := n)
  -- Mapping that identity to the two endpoints recovers the prescribed coupling.
  have hmap :
      ((Q.map (Preorder.frestrictLe n)) ⊗ₘ κ n).map
          (fun z ↦ (z.2, z.1 ⟨n, Finset.mem_Iic.mpr le_rfl⟩)) = (ρ n).map Prod.swap := by
    calc
      _ = (((Q.map (Preorder.frestrictLe n)) ⊗ₘ κ n).map
          (Prod.map (fun x ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) id)).map Prod.swap := by
            calc
              _ = ((Q.map (Preorder.frestrictLe n) ⊗ₘ κ n).map
                  (Prod.swap ∘ Prod.map
                    (fun x ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) id)) := by
                      congr 1
              _ = _ := by
                    rw [Measure.map_map measurable_swap (by fun_prop)]
      _ = ((Q.map (Preorder.frestrictLe n)).map
          (fun x ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) ⊗ₘ
            (ρ n).condKernel).map Prod.swap := by
            rw [show κ n = (ρ n).condKernel.comap
              (fun x ↦ x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (by fun_prop) by rfl]
            rw [map_compProd_comap]
      _ = ((ν n) ⊗ₘ (ρ n).condKernel).map Prod.swap := by
            have hmapEval : (Q.map (Preorder.frestrictLe n)).map
                (fun x : Π i : Finset.Iic n, X ↦
                  x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) = Q.map (fun x ↦ x n) := by
              exact @Measure.map_map (ℕ → X) (Π i : Finset.Iic n, X) X _ _ _ Q
                (fun x : Π i : Finset.Iic n, X ↦
                  x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) (Preorder.frestrictLe n)
                (by fun_prop) (by fun_prop)
            have hmargin : (Q.map (Preorder.frestrictLe n)).map
                (fun x : Π i : Finset.Iic n, X ↦
                  x ⟨n, Finset.mem_Iic.mpr le_rfl⟩) = ν n := by
              rw [hmapEval, hlast n]
            rw [hmargin]
      _ = (ρ n).map Prod.swap := by
            calc
              _ = ((ρ n).fst ⊗ₘ (ρ n).condKernel).map Prod.swap := by rw [← hρfst]
              _ = (ρ n).map Prod.swap := by rw [Measure.disintegrate]
  calc
    Q.map (fun x ↦ (x (n + 1), x n)) =
      ((Q.map (Preorder.frestrictLe n)) ⊗ₘ κ n).map
          (fun z ↦ (z.2, z.1 ⟨n, by simp⟩)) := by
            rw [hpref]
            calc
              _ = Q.map ((fun z ↦ (z.2, z.1 ⟨n, by simp⟩)) ∘
                  (fun x ↦ (Preorder.frestrictLe n x, x (n + 1)))) := by
                    congr 1
              _ = _ := by
                    rw [← Measure.map_map (by fun_prop) (by fun_prop)]
    _ = (ρ n).map Prod.swap := hmap
    _ = γ n := by
      dsimp [ρ]
      rw [Measure.map_map measurable_swap measurable_swap]
      simp

end InfiniteVolume
