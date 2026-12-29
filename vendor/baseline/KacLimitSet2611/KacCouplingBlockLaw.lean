import KacLimitSet2611.KacCouplingBlockIndex
import Mathlib.Probability.Independence.InfinitePi

/-! The countable product of finite block laws has the correct marginal
law after flattening each coordinate and reindexing by the naturals. -/
open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem measurePreserving_evaluate_coupling_block {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)] (j : ℕ) :
    MeasurePreserving (fun ω : ∀ k, Ω k => ω j) (Measure.infinitePi P) (P j) :=
  ⟨measurable_pi_apply j,Measure.infinitePi_map_eval P j⟩

theorem measurePreserving_concatenateKacCouplingBlocks {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (P : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (P k)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (X : ∀ k : ℕ, Ω k → Fin (kacCouplingBlockLength k) → ℝ)
    (hX : ∀ k, MeasurePreserving (X k) (P k)
      (Measure.infinitePi (fun _ : Fin (kacCouplingBlockLength k) => ν))) :
    MeasurePreserving
      (fun ω : ∀ k, Ω k => concatenateKacCouplingBlocks (fun k => X k (ω k)))
      (Measure.infinitePi P) (iidCoefficientMeasure ν) := by
  let μ := Measure.infinitePi P
  let V (k : ℕ) (i : Fin (kacCouplingBlockLength k)) (ω : ∀ j, Ω j) := X k (ω k) i
  have hm (k : ℕ) (i : Fin (kacCouplingBlockLength k)) : Measurable (V k i) :=
    (measurable_pi_apply i).comp ((hX k).measurable.comp (measurable_pi_apply k))
  have hgroup (k : ℕ) :
      MeasurePreserving (fun ω : ∀ j, Ω j => X k (ω k)) μ
        (Measure.infinitePi (fun _ : Fin (kacCouplingBlockLength k) => ν)) :=
    (hX k).comp (measurePreserving_evaluate_coupling_block P k)
  have hcoord (k : ℕ) (i : Fin (kacCouplingBlockLength k)) : μ.map (V k i)=ν := by
    have h : MeasurePreserving (fun ξ : Fin (kacCouplingBlockLength k) → ℝ => ξ i)
        (Measure.infinitePi (fun _ : Fin (kacCouplingBlockLength k) => ν)) ν :=
      ⟨measurable_pi_apply _,Measure.infinitePi_map_eval _ _⟩
    exact (h.comp (hgroup k)).map_eq
  have h₁ : iIndepFun (fun k ω => (V k · ω)) μ :=
    iIndepFun_infinitePi (P:=P) (X:=X) (fun k => (hX k).measurable)
  have h₂ (k : ℕ) : iIndepFun (V k) μ := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (hm k)]
    simp only [hcoord]
    exact (hgroup k).map_eq
  have hu := iIndepFun_uncurry hm h₁ h₂
  let e := kacCouplingBlockEquiv.symm
  exact measurePreserving_iidCoefficientPaths (fun n ω => V (e n).1 (e n).2 ω)
    (fun n => hm _ _) (hu.precomp e.injective) (fun n => hcoord _ _)

end KacLimitSet2611
