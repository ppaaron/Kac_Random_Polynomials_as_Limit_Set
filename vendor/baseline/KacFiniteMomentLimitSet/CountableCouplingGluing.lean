import KacLimitSet2611.CouplingViaConditionalLaw
import Mathlib.Probability.Kernel.IonescuTulcea.Traj

set_option autoImplicit false

/-! Countably many couplings with a common first marginal can be placed
on one extension of that marginal, preserving every pair distribution. -/

open MeasureTheory ProbabilityTheory Set Preorder

universe u

namespace KacFiniteMomentLimitSet

@[reducible]
def CommonCouplingState (A : Type u) (B : ℕ → Type u) : ℕ → Type u
  | 0 => A
  | n + 1 => B n

@[reducible]
def commonCouplingMeasurableSpace (A : Type u) (B : ℕ → Type u) [MeasurableSpace A] [∀ n, MeasurableSpace (B n)] :
    (n : ℕ) → MeasurableSpace (CommonCouplingState A B n)
  | 0 => inferInstance
  | _ + 1 => inferInstance

theorem glue_countable_couplings_over_common_marginal {A : Type u} {B : ℕ → Type u}
    [MeasurableSpace A] [∀ n, MeasurableSpace (B n)] [Nonempty A] [∀ n, Nonempty (B n)] [∀ n, StandardBorelSpace (B n)]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (P : (n : ℕ) → Measure (A × B n)) [∀ n, IsProbabilityMeasure (P n)]
    (hFirst : ∀ n, (P n).map Prod.fst = μ) :
    ∃ R : Measure (A × ((n : ℕ) → B n)), IsProbabilityMeasure R ∧ R.map Prod.fst = μ ∧
      ∀ n : ℕ, R.map (fun z => (z.1, z.2 n)) = P n := by
  let X := CommonCouplingState A B
  letI : ∀ n, MeasurableSpace (X n) := commonCouplingMeasurableSpace A B
  let k (n : ℕ) : Kernel A (B n) := condDistrib Prod.snd Prod.fst (P n)
  let e₀ (n : ℕ) (x : (i : Finset.Iic n) → X i) : A := x ⟨0, Finset.mem_Iic.mpr (Nat.zero_le n)⟩
  have he₀ (n : ℕ) : Measurable (e₀ n) := by fun_prop
  let κ (n : ℕ) : Kernel ((i : Finset.Iic n) → X i) (X (n + 1)) := (k n).comap (e₀ n) (he₀ n)
  letI (n : ℕ) : IsMarkovKernel (k n) := by dsimp only [k]; infer_instance
  letI (n : ℕ) : IsMarkovKernel (κ n) := by dsimp only [κ]; infer_instance
  let S : Measure ((n : ℕ) → X n) := Kernel.trajMeasure (X := X) μ κ
  let e : ((i : Finset.Iic (0 : ℕ)) → X i) ≃ᵐ A := MeasurableEquiv.piUnique (fun i : Finset.Iic (0 : ℕ) => X i)
  have hRestrict : S.map (frestrictLe 0) = μ.map e.symm := by
    dsimp only [S]
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
    rfl
  have hZero : S.map (fun x => x 0) = μ := by
    calc
      _ = (S.map (frestrictLe 0)).map e :=
        (Measure.map_map (μ := S) e.measurable (measurable_frestrictLe 0)).symm
      _ = (μ.map e.symm).map e := congrArg (fun Q => Q.map e) hRestrict
      _ = μ := MeasurableEquiv.map_map_symm e
  have hPair (n : ℕ) : S.map (fun x => (x 0, x (n + 1))) = P n := by
    let Q := S.map (frestrictLe n)
    have hQ : Q.map (e₀ n) = μ := by
      dsimp only [Q]
      rw [Measure.map_map (he₀ n) (measurable_frestrictLe n)]
      exact hZero
    have hDisintegrate : μ ⊗ₘ k n = P n := by
      have h := compProd_map_condDistrib (mβ := inferInstance) (X := Prod.fst) (Y := Prod.snd) (μ := P n) measurable_snd.aemeasurable
      rw [hFirst n] at h
      simpa only [Prod.mk.eta, Measure.map_id'] using h
    have hTraj := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := X) (μ₀ := μ) (κ := κ) (a := n)
    have hMap : Measurable (fun z : (((i : Finset.Iic n) → X i) × B n) => (e₀ n z.1, z.2)) :=
      ((he₀ n).comp measurable_fst).prodMk measurable_snd
    calc
      _ = (Q ⊗ₘ κ n).map (fun z => (e₀ n z.1, z.2)) := by
        rw [show Q ⊗ₘ κ n = S.map (fun x => (frestrictLe n x, x (n + 1))) from hTraj,
          Measure.map_map hMap (by fun_prop)]
        rfl
      _ = (Q.map (e₀ n)) ⊗ₘ k n := KacLimitSet2611.map_compProd_comap_graph Q (k n) (he₀ n)
      _ = P n := by rw [hQ]; exact hDisintegrate
  let F (x : (n : ℕ) → X n) : A × ((n : ℕ) → B n) := (x 0, fun n => x (n + 1))
  have hF : Measurable F := by fun_prop
  let R := S.map F
  refine ⟨R, Measure.isProbabilityMeasure_map hF.aemeasurable, ?_, ?_⟩
  · dsimp only [R]
    rw [Measure.map_map measurable_fst hF]
    exact hZero
  · intro n
    dsimp only [R]
    rw [Measure.map_map (by fun_prop) hF]
    exact hPair n

end KacFiniteMomentLimitSet
