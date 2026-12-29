import KacChapterSeven.InwardJoint

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def tableEntry (i : ℕ × ℕ) (w : MarkTable) := (w i.2).2 i.1

def flagAt (i : ℕ × ℕ) (w : MarkTable) := (tableEntry i w).1

theorem tableEntry_meas (i : ℕ × ℕ) : Measurable (tableEntry i) :=
  (measurable_pi_apply _).comp (measurable_pi_apply _).snd

theorem tableEntry_law {m : Path} (hm : ∀ i, 2 ≤ m i) (i : ℕ × ℕ) :
    MeasurePreserving (tableEntry i) (tableLaw m) (markLaw (m i.1)) := by
  letI := fun i => mark_prob (hm i)
  letI := fun i => column_prob (hm i)
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => markLaw (m i.1)) i.2).comp
    ((measurePreserving_eval_infinitePi (fun i => markColumn (m i)) i.1).comp (byLayer_preserving hm))

theorem tableEntry_independent {m : Path} (hm : ∀ i, 2 ≤ m i) :
    iIndepFun tableEntry (tableLaw m) := by
  letI := table_probability hm
  letI := fun i => mark_prob (hm i)
  let e := MeasurableEquiv.piCurry (fun _ _ : ℕ => ℝ × ℝ)
  let M (i : GridIndex) := markLaw (m i.1)
  let Z (i : GridIndex) (w : MarkTable) := (w i.2).2 i.1
  have he : MeasurePreserving e (Measure.infinitePi M) (columns m) :=
    ⟨e.measurable,Measure.infinitePi_map_piCurry (fun i _ : ℕ => markLaw (m i))⟩
  have hi : iIndepFun Z (tableLaw m) := by
    have hu (i : GridIndex) : (tableLaw m).map (Z i) = M i :=
      (tableEntry_law hm (i.1,i.2)).map_eq
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X:=Z) (fun i => tableEntry_meas (i.1,i.2))]
    simp_rw [hu]
    exact ((MeasurePreserving.symm e he).comp (byLayer_preserving hm)).map_eq
  exact hi.precomp (g:=(Equiv.sigmaEquivProd ℕ ℕ).symm) (Equiv.sigmaEquivProd ℕ ℕ).symm.injective

theorem flag_law {m : Path} (hm : ∀ i, 2 ≤ m i) (i : ℕ × ℕ) :
    MeasurePreserving (flagAt i) (tableLaw m) (activation (m i.1)) := by
  letI := activation_prob (hm i.1)
  letI := uniform_prob
  exact (measurePreserving_fst (ν:=intervalUniform)).comp (tableEntry_law hm i)

theorem flag_independent {m : Path} (hm : ∀ i, 2 ≤ m i) :
    iIndepFun flagAt (tableLaw m) :=
  (tableEntry_independent hm).comp (fun _ => Prod.fst) (fun _ => measurable_fst)

end KacChapterSeven
