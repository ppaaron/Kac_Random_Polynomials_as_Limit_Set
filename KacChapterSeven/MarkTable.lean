import KacChapterSeven.SignTransfer

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

abbrev MarkTable := ℕ → MarkSpace
def tableLaw (m : Path) := Measure.infinitePi fun _ : ℕ => markSpaceLaw m
def byLayer (w : MarkTable) : MarkColumns := fun i j => (w j).2 i
def byDegree (b : Path) (w : MarkTable) : Path := fun j => completeMarks b (w j)

theorem table_probability {m : Path} (hm : ∀ i, 2 ≤ m i) : IsProbabilityMeasure (tableLaw m) := by
  letI := marks_prob hm
  haveI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  unfold tableLaw
  infer_instance

theorem byDegree_preserving {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L) :
    MeasurePreserving (byDegree b) (tableLaw m) (iidCoefficientMeasure (inwardLaw m b)) := by
  letI := marks_prob (all_scales hp (by linarith))
  haveI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  refine ⟨measurable_pi_lambda _ (fun i => (measurable_completeMarks b).comp
    (measurable_pi_apply i)),?_⟩
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => markSpaceLaw m)
    (f := fun _ => completeMarks b) (fun _ => measurable_completeMarks b)
  simp_rw [completeMarks_law hp hL] at h
  exact h

abbrev GridIndex := (_ : ℕ) × ℕ

def transposeIndex : GridIndex ≃ GridIndex :=
  (Equiv.sigmaEquivProd ℕ ℕ).trans
    ((Equiv.prodComm ℕ ℕ).trans (Equiv.sigmaEquivProd ℕ ℕ).symm)

theorem transpose_marks {m : Path} (hm : ∀ i, 2 ≤ m i) :
    (Measure.infinitePi fun _ : ℕ => marks m).map
      (fun w : MarkColumns => fun i j => w j i) = columns m := by
  letI := fun i => mark_prob (hm i)
  let e := MeasurableEquiv.piCongrLeft (fun _ : GridIndex => ℝ × ℝ) transposeIndex
  let c := MeasurableEquiv.piCurry (fun _ _ : ℕ => ℝ × ℝ)
  let f := fun w : MarkColumns => fun i j => w j i
  have hf : Measurable f := by unfold f; fun_prop
  have he : f ∘ c = c ∘ e := by
    funext w i j
    change w ⟨j,i⟩ = e w (transposeIndex ⟨j,i⟩)
    exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => ℝ × ℝ) transposeIndex w ⟨j,i⟩).symm
  let μ := fun p : GridIndex => markLaw (m p.1)
  have ht : (Measure.infinitePi fun p => μ (transposeIndex p)).map e = Measure.infinitePi μ :=
    Measure.infinitePi_map_piCongrLeft μ transposeIndex
  have hrow : (Measure.infinitePi fun p => μ (transposeIndex p)).map c =
      Measure.infinitePi fun _ : ℕ => marks m :=
    Measure.infinitePi_map_piCurry (fun _ i : ℕ => markLaw (m i))
  rw [← hrow,Measure.map_map hf c.measurable,he,← Measure.map_map c.measurable e.measurable,ht]
  exact Measure.infinitePi_map_piCurry (fun i _ : ℕ => markLaw (m i))

theorem byLayer_preserving {m : Path} (hm : ∀ i, 2 ≤ m i) :
    MeasurePreserving byLayer (tableLaw m) (columns m) := by
  letI := marks_prob hm
  haveI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  have h : (markSpaceLaw m).map Prod.snd = marks m := by
    change ((gaussianReal 0 1).prod (marks m)).map Prod.snd = _
    rw [Measure.map_snd_prod,measure_univ,one_smul]
  have hrow := Measure.infinitePi_map_pi (fun _ : ℕ => markSpaceLaw m)
    (f := fun _ => Prod.snd) (fun _ => measurable_snd)
  simp_rw [h] at hrow
  refine ⟨by unfold byLayer; fun_prop,?_⟩
  rw [← transpose_marks hm,← hrow,Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

end KacChapterSeven
