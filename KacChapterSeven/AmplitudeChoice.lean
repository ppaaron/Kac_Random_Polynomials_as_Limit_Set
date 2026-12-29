import KacChapterSeven.StageEvents

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def WeightSchedule (h : ℕ → ℝ) : Prop :=
  (∀ i, h i ∈ Ioc (0:ℝ) 1) ∧ Tendsto (fun n => ∑ i ∈ Finset.range n, h i) atTop atTop

abbrev StageData (h : ℕ → ℝ) := ℕ × {L // SparseParameters h L}

def GoodStep (h : ℕ → ℝ) (A : Test) (s : ℕ) (x y : StageData h) : Prop :=
  x.1 < y.1 ∧ (∀ i < s, y.2.val i = x.2.val i) ∧
    ((y.1:ℝ)+1) * (h s / y.2.val s ^ 2) ≤ budget s ∧
    (iidCoefficientMeasure (stageLaw h x.2.val s)).real (hit s x.1 y.1)ᶜ ≤ budget s ∧
    ∀ M, SparseParameters h M → (∀ i < s, M i = x.2.val i) →
    (iidCoefficientMeasure (stageLaw h M (s+1))).real (failures A (s+1) y.1) ≤ budget s

theorem goodStep_exists {h : ℕ → ℝ} {A : Test} (hu : UniformStep h A)
    (s : ℕ) (x : StageData h) : ∃ y : StageData h, GoodStep h A s x y := by
  obtain ⟨N,hN⟩ := hu x.2.val x.2.property s
  obtain ⟨b,hb,hb',hVisit⟩ := ((eventually_gt_atTop x.1).and
    ((eventually_ge_atTop N).and (finite_stage_hit x.2.property s x.1))).exists
  let R := max ((2:ℝ)^(s+1)) (Real.sqrt (((b:ℝ)+1)*h s / budget s))
  let M := Function.update x.2.val s R
  have hM : SparseParameters h M := by
    refine ⟨fun i => ⟨(step_h x.2.property i).1, (step_h x.2.property i).2, ?_⟩, x.2.property.2⟩
    by_cases hi : i = s
    · subst i; simpa only [M, Function.update_self] using (le_max_left ((2:ℝ)^(s+1)) _ :
        (2:ℝ)^(s+1) ≤ R)
    · simpa only [M, Function.update_of_ne hi] using (x.2.property.1 i).2.2
  refine ⟨(b,⟨M,hM⟩),hb,fun i hi => Function.update_of_ne hi.ne R x.2.val,?_,hVisit,?_⟩
  · change ((b : ℝ)+1) * (h s / M s ^ 2) ≤ budget s
    have hpos := budget_pos s
    have hM' := step_L hM s
    rw [← mul_div_assoc, div_le_iff₀ (by nlinarith : 0 < M s ^ 2), mul_comm (budget s),
      ← div_le_iff₀ hpos]
    have hs : Real.sqrt (((b:ℝ)+1)*h s / budget s) ≤ M s := by
      simp only [M, Function.update_self, R, le_max_iff, le_refl, or_true]
    exact (Real.sqrt_le_iff.mp hs).2
  · intro M' hM' he
    letI := stage_probability hM' (s+1)
    apply le_trans _ (hN M' hM' he)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    rintro ξ ⟨n,hn,hξ⟩
    exact ⟨n,le_trans hb' hn,hξ⟩

def MeetsSchedule (h L : ℕ → ℝ) (m : ℕ → ℕ) (A : Test) : Prop :=
  SparseParameters h L ∧ StrictMono m ∧ ∀ s,
    ((m (s+1):ℝ)+1) * (h s / L s ^ 2) ≤ budget s ∧
    (iidCoefficientMeasure (stageLaw h L s)).real (hit s (m s) (m (s+1)))ᶜ ≤ budget s ∧
    (iidCoefficientMeasure (stageLaw h L (s+1))).real (failures A (s+1) (m (s+1))) ≤ budget s

/-- First choose the degree threshold, then choose the amplitude. Later
updates preserve every law needed for the windows already selected. -/
theorem choose_schedule {h : ℕ → ℝ} {A : Test} (hh : WeightSchedule h) (hu : UniformStep h A) :
    ∃ L m, MeetsSchedule h L m A := by
  let I : StageData h := (2, ⟨fun i => 2^(i+1),
    ⟨fun i => ⟨(hh.1 i).1, (hh.1 i).2, le_rfl⟩,hh.2⟩⟩)
  choose f hf using goodStep_exists hu
  let D : ℕ → StageData h := Nat.rec I f
  have hd (s : ℕ) : GoodStep h A s (D s) (D (s+1)) := hf s (D s)
  let L := fun i => (D (i+1)).2.val i
  have hp : SparseParameters h L := ⟨fun i => ((D (i+1)).2.property.1 i),hh.2⟩
  have hprefix (s : ℕ) : ∀ i < s, L i = (D s).2.val i := by
    induction s with
    | zero => intro i hi; omega
    | succ s ih =>
      intro i hi
      by_cases he : i = s
      · subst i; rfl
      · have hlt : i < s := by omega
        exact (ih i hlt).trans ((hd s).2.1 i hlt).symm
  refine ⟨L,fun s => (D s).1,hp,strictMono_nat_of_lt_succ fun s => (hd s).1,fun s => ?_⟩
  refine ⟨(hd s).2.2.1,?_,(hd s).2.2.2.2 L hp (hprefix s)⟩
  rw [stage_local hp (D s).2.property (hprefix s)]
  exact (hd s).2.2.2.1

end KacChapterSeven
