import KacLimitSet2611.BlockIndependence
import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.IdentDistribIndep

/-! Entire iid tails have the original path law and are independent of finite prefixes. -/

open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

theorem identDistrib_iid_reindex {Ω E ι : Type*} [MeasurableSpace Ω]
    [MeasurableSpace E] [Countable ι] {μ : Measure Ω} {X : ℕ → Ω → E}
    (hi : iIndepFun X μ) (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ)
    {f g : ι → ℕ} (hf : Function.Injective f) (hg : Function.Injective g) :
    IdentDistrib (fun ω i => X (f i) ω) (fun ω i => X (g i) ω) μ μ :=
  IdentDistrib.pi (fun i => (hid (f i)).trans (hid (g i)).symm)
    (hi.precomp hf) (hi.precomp hg)

theorem identDistrib_iid_tail {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : ℕ → Ω → E} (hi : iIndepFun X μ)
    (hid : ∀ n, IdentDistrib (X n) (X 0) μ μ) (n : ℕ) :
    IdentDistrib (fun ω j => X (n+j) ω) (fun ω j => X j ω) μ μ :=
  identDistrib_iid_reindex hi hid (by intro i j h; omega) Function.injective_id

/-- Independence holds for the whole infinite future, not just its individual coordinates. -/
theorem indep_iid_prefix_tail {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {X : ℕ → Ω → E} (hm : ∀ j, Measurable (X j))
    (hi : iIndepFun X μ) (n : ℕ) :
    IndepFun (fun ω (i : Fin n) => X i.val ω) (fun ω j => X (n+j) ω) μ := by
  classical
  haveI := hi.isProbabilityMeasure
  apply IndepFun.indepFun_process (by fun_prop) (fun j => hm (n+j))
  intro I
  let T : Finset ℕ := I.image (fun j => n+j)
  have hd : Disjoint (Finset.range n) T := by
    apply Finset.disjoint_left.mpr
    intro j hj hjT
    obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hjT
    have hjn := Finset.mem_range.mp hj
    omega
  have h := hi.indepFun_finset (Finset.range n) T hd hm
  let f : (Finset.range n → E) → Fin n → E :=
    fun p i => p ⟨i.val, Finset.mem_range.mpr i.isLt⟩
  let g : (T → E) → I → E :=
    fun p j => p ⟨n+j.val, Finset.mem_image.mpr ⟨j.val, j.property, rfl⟩⟩
  exact h.comp (show Measurable f by fun_prop) (show Measurable g by fun_prop)

end KacLimitSet2611
