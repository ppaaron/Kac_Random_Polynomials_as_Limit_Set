import KacChapterSeven.SpikeWindow

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def suffix (n : ℕ) (x : Path) : Path := fun i => x (n+i)

theorem out_iid : iIndepFun (fun i (x : Path) => x i) outP := by
  letI := outward_heavy.1
  exact iIndepFun_infinitePi (P := fun _ : ℕ => outwardLaw)
    (X := fun _ => (id : ℝ → ℝ)) (fun _ => measurable_id)

theorem suffix_law (n : ℕ) : MeasurePreserving (suffix n) outP outP := by
  have hi (i : ℕ) : IdentDistrib (fun x : Path => x i) (fun x => x 0) outP outP :=
    ⟨(out_eval i).measurable.aemeasurable,(out_eval 0).measurable.aemeasurable,
      (out_eval i).map_eq.trans (out_eval 0).map_eq.symm⟩
  have h := (identDistrib_iid_tail out_iid hi n).map_eq
  exact ⟨measurable_pi_lambda _ fun i => measurable_pi_apply _,h.trans Measure.map_id⟩

def DependsBefore (n : ℕ) (A : Set Path) :=
  ∀ x y : Path, (∀ i < n, x i = y i) → (x ∈ A ↔ y ∈ A)

theorem prefix_suffix_probability {n : ℕ} {A B : Set Path}
    (ha : MeasurableSet A) (hd : DependsBefore n A) (hb : MeasurableSet B) :
    outP.real (A ∩ suffix n ⁻¹' B) = outP.real A * outP.real B := by
  let U (x : Path) (i : Fin n) := x i.val
  let C := (@extendFiniteCoefficients n) ⁻¹' A
  have hc : MeasurableSet C := ha.preimage (measurable_pi_lambda _ fun i =>
    measurable_extendFiniteCoefficients n i)
  have he : U ⁻¹' C = A := by
    ext x
    apply hd
    intro i hi
    simp [extendFiniteCoefficients,hi,U]
  have h : outP (U ⁻¹' C ∩ suffix n ⁻¹' B) = outP (U ⁻¹' C) * outP (suffix n ⁻¹' B) :=
    (indep_iid_prefix_tail (fun i => measurable_pi_apply i) out_iid n).measure_inter_preimage_eq_mul C B hc hb
  rw [he,(suffix_law n).measure_preimage hb.nullMeasurableSet] at h
  simp only [measureReal_def,h,ENNReal.toReal_mul]

theorem quiet_meas (m : ℕ) (t : ℝ) : MeasurableSet (quiet m t) := by
  let B (σ : ℝ) := {x : Path | ∀ j ≤ m, |∑ i ∈ Finset.range j, σ^i * x i| ≤ 2*t}
  have he : quiet m t = B 1 ∩ B (-1) := by
    ext x
    refine ⟨fun hx => ⟨hx 1 (by norm_num),hx (-1) (by norm_num)⟩,fun hx σ hσ => ?_⟩
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
    · exact hx.1
    · exact hx.2
  have hb (σ : ℝ) : MeasurableSet (B σ) := by
    simp only [B,setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (Finset.measurable_sum _ (fun i _ =>
        (measurable_pi_apply (X := fun _ : ℕ => ℝ) i).const_mul (σ^i))).abs measurable_const
  rw [he]
  exact (hb 1).inter (hb (-1))

theorem quiet_local (m : ℕ) (t : ℝ) : DependsBefore m (quiet m t) := by
  intro x y h
  have he (σ : ℝ) (j : ℕ) (hj : j ≤ m) :
      (∑ i ∈ Finset.range j, σ^i * x i) = ∑ i ∈ Finset.range j, σ^i * y i :=
    Finset.sum_congr rfl fun i hi => by rw [h i ((Finset.mem_range.mp hi).trans_le hj)]
  constructor
  · intro hx σ hs j hj; rw [← he σ j hj]; exact hx σ hs j hj
  · intro hy σ hs j hj; rw [he σ j hj]; exact hy σ hs j hj

def lead (t : ℝ) (m : ℕ) : Set Path := quiet m t ∩ {x | 16*t < x m}

theorem lead_meas (t : ℝ) (m : ℕ) : MeasurableSet (lead t m) :=
  (quiet_meas m t).inter (measurableSet_lt measurable_const (measurable_pi_apply m))

theorem lead_probability (t : ℝ) (m : ℕ) :
    outP.real (lead t m) = outP.real (quiet m t) * outwardLaw.real {x | 16*t < x} := by
  let B := {x : Path | 16*t < x 0}
  have hb : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have he : lead t m = quiet m t ∩ suffix m ⁻¹' B := by
    ext x
    simp [lead,suffix,B]
  rw [he,prefix_suffix_probability (quiet_meas m t) (quiet_local m t) hb]
  congr 1
  exact (out_eval 0).measureReal_preimage
    (show MeasurableSet {x : ℝ | 16*t < x} from
      measurableSet_lt measurable_const measurable_id).nullMeasurableSet

end KacChapterSeven
