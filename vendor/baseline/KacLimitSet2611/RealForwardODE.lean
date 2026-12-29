import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall

/-! A bounded Lipschitz scalar vector field has a forward trajectory
defined on the entire nonnegative time axis. -/
open Filter Set
open scoped Topology NNReal

namespace KacLimitSet2611

def IsRealForwardSolution (F : ℝ → ℝ) (u : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0:ℝ), HasDerivWithinAt u (F (u t)) (Ici (0:ℝ)) t

private theorem Icc_eventuallyEq_Ici_of_lt_right {a b t : ℝ} (ht : t<b) :
    (Icc a b : ℝ → Prop)=ᶠ[𝓝 t](Ici a : ℝ → Prop) := by
  filter_upwards [eventually_lt_nhds ht] with x hx
  exact propext ⟨fun h => h.1,fun h => ⟨h,hx.le⟩⟩

theorem exists_real_forward_solution_of_bounded_lipschitz
    {F : ℝ → ℝ} {K B : ℝ≥0} (hK : LipschitzWith K F)
    (hB : ∀ x, ‖F x‖≤(B:ℝ)) (x₀ : ℝ) :
    ∃ u : ℝ → ℝ, u 0=x₀ ∧ IsRealForwardSolution F u := by
  let T (n : ℕ) := (n:ℝ)+1
  have hN (n : ℕ) : ∃ u : ℝ → ℝ, u 0=x₀ ∧
      ∀ t ∈ Icc (0:ℝ) (T n), HasDerivWithinAt u (F (u t)) (Icc (0:ℝ) (T n)) t := by
    let z : Icc (0:ℝ) (T n) := ⟨0,le_rfl,by unfold T; positivity⟩
    let A := B*((n:ℝ≥0)+1)
    have h : IsPicardLindelof (fun _ x => F x) z x₀ A 0 B K := by
      constructor
      · exact fun _ _ => hK.lipschitzOnWith
      · exact fun _ _ => continuousOn_const
      · exact fun _ _ x _ => hB x
      · simp [A,z,T,max_eq_left (show (0:ℝ)≤(n:ℝ)+1 by positivity)]
    exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  choose f hf₀ hf using hN
  have hEq {n m : ℕ} (hnm : n≤m) : EqOn (f n) (f m) (Icc (0:ℝ) (T n)) := by
    have hT : T n≤T m := add_le_add_left (Nat.cast_le.mpr hnm) _
    have hsubset : Icc (0:ℝ) (T n)⊆Icc (0:ℝ) (T m) := Icc_subset_Icc_right hT
    apply ODE_solution_unique_of_mem_Icc_right
      (v:=fun _ x => F x) (s:=fun _ => (univ:Set ℝ))
      (fun _ _ => hK.lipschitzOnWith)
      (fun t ht => (hf n t ht).continuousWithinAt) _
      (fun _ _ => mem_univ _)
      (fun t ht => (hf m t (hsubset ht)).continuousWithinAt.mono hsubset) _
      (fun _ _ => mem_univ _) ((hf₀ n).trans (hf₀ m).symm)
    · intro t ht
      exact ((hf n t ⟨ht.1,ht.2.le⟩).congr_set (Icc_eventuallyEq_Ici_of_lt_right ht.2)).mono
        (Ici_subset_Ici.mpr ht.1)
    · intro t ht
      have ht' : t<T m := ht.2.trans_le hT
      exact ((hf m t ⟨ht.1,ht'.le⟩).congr_set (Icc_eventuallyEq_Ici_of_lt_right ht')).mono
        (Ici_subset_Ici.mpr ht.1)
  let u (t : ℝ) := f ⌈t⌉₊ t
  have hUni (n : ℕ) : EqOn u (f n) (Icc (0:ℝ) (T n)) := by
    intro t ht
    let j := ⌈t⌉₊
    have hj : t≤T j := (Nat.le_ceil t).trans (by unfold T; linarith)
    let k := max n j
    have h₁ := hEq (le_max_right n j) (show t∈Icc (0:ℝ) (T j) from ⟨ht.1,hj⟩)
    have h₂ := hEq (le_max_left n j) ht
    exact h₁.trans h₂.symm
  refine ⟨u,by simpa only [u,Nat.ceil_zero] using hf₀ 0,?_⟩
  intro t ht
  let n := ⌈t⌉₊
  have hLt : t<T n := (Nat.le_ceil t).trans_lt (by unfold T; linarith)
  have hMem : t∈Icc (0:ℝ) (T n) := ⟨ht,hLt.le⟩
  have he := hUni n hMem
  rw [he]
  exact ((hf n t hMem).congr_of_mem
    (fun x hx => hUni n hx) hMem).congr_set (Icc_eventuallyEq_Ici_of_lt_right hLt)

end KacLimitSet2611
