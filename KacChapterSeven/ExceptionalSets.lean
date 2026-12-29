import KacChapterSeven.UniformCentralReverse

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

/-- An exceptional set is allowed to be nonmeasurable. Its size is the outer measure. -/
def ExceptOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (r : ℝ) (F : Ω → Prop) : Prop :=
  ∃ E : Set Ω, P.real E ≤ r ∧ ∀ x ∉ E, F x

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {r s : ℝ} {F G : Ω → Prop}

omit [IsProbabilityMeasure P] in
theorem ExceptOn.both (h : ExceptOn P r F) (k : ExceptOn P s G) :
    ExceptOn P (r+s) (fun x => F x ∧ G x) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := k
  refine ⟨A ∪ B,(measureReal_union_le _ _).trans (add_le_add ha hb),?_⟩
  exact fun x hx => ⟨hA x (fun h => hx (Or.inl h)), hB x (fun h => hx (Or.inr h))⟩

theorem ExceptOn.pull (h : ExceptOn P r F) {f : Ω' → Ω} (hf : MeasurePreserving f Q P) :
    ExceptOn Q r (fun x => F (f x)) := by
  obtain ⟨A,ha,hA⟩ := h
  exact ⟨f ⁻¹' A, (measureReal_preimage_le_of_preserving hf A).trans ha, fun x => hA (f x)⟩

omit [IsProbabilityMeasure P] in
theorem ExceptOn.imp (h : ExceptOn P r F) (hrs : r ≤ s)
    (himp : ∀ x, F x → G x) : ExceptOn P s G := by
  obtain ⟨A,ha,hA⟩ := h
  exact ⟨A,ha.trans hrs,fun x hx => himp x (hA x hx)⟩

theorem exceptOn_uniform {Ω : Type*} [MeasurableSpace Ω] {p : ℕ → ℝ} (hp : ∀ b, 0 ≤ p b)
    (hs : Summable p) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m : ℕ in atTop, ∀ (P : Measure Ω) [IsProbabilityMeasure P] (H : ℕ → Ω → Prop),
      (∀ b ≥ m, ExceptOn P (p b) (H b)) → ExceptOn P η (fun x => ∀ b ≥ m, H b x) := by
  filter_upwards [uniform_late_visit (Ω := Ω) hp hs hη] with m h
  intro P _ H hH
  let D (b : ℕ) := {x | ¬H b x}
  refine ⟨lateVisit D m,h P D ?_,fun x hx b hb => Classical.byContradiction fun hbad => hx ⟨b,hb,hbad⟩⟩
  intro b hb
  obtain ⟨E,hE,hGood⟩ := hH b hb
  exact (measureReal_mono (show D b ⊆ E from fun x hx => Classical.byContradiction fun k => hx (hGood x k))).trans hE

theorem exceptOn_summable (H : ℕ → Ω → Prop) (p : ℕ → ℝ)
    (hs : Summable p) (hp : ∀ b, 0 ≤ p b)
    (hH : ∀ᶠ b in atTop, ExceptOn P (p b) (H b)) :
    ∀ η > 0, ∀ᶠ m : ℕ in atTop, ExceptOn P η (fun x => ∀ b ≥ m, H b x) := by
  intro η hη
  obtain ⟨M,hM⟩ := eventually_atTop.mp hH
  filter_upwards [eventually_ge_atTop M, exceptOn_uniform (Ω := Ω) hp hs hη] with m hm ht
  exact ht _ _ (fun b hb => hM b (hm.trans hb))

end KacChapterSeven
