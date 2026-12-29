import KacChapterSeven.SimulatedLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem upWindow_meas (K c ε : ℝ) : MeasurableSet (upWindow K c ε) := by
  unfold upWindow
  simp only [setOf_exists]
  apply MeasurableSet.iUnion
  intro n
  by_cases h : K ≤ n ∧ (n:ℝ) < 2*K
  · simp only [h.1,h.2,true_and]
    exact measurableSet_le measurable_const ((Measurable.of_discrete
      (f:=fun j : ℕ => (j:ℝ))).comp (measurable_realRootCount_kacPolynomial_univ n))
  · rw [show {x : Path | K ≤ n ∧ (n:ℝ) < 2*K ∧
        (shortGain c - ε)*Real.log K ≤ (realRootCount (kacPolynomial x n) univ : ℝ)} = ∅ from
      eq_empty_of_forall_notMem (fun _ hx => h ⟨hx.1,hx.2.1⟩)]
    exact MeasurableSet.empty

def hitCylinder (S : Finset ℕ) (w : ℝ) : Set (Path × Path) :=
  ⋃ i ∈ S, {z | z.1 i ≤ w}

theorem hitCylinder_meas (S : Finset ℕ) (w : ℝ) : MeasurableSet (hitCylinder S w) :=
  MeasurableSet.biUnion S.countable_toSet (fun i _ => measurableSet_le
    ((measurable_pi_apply i).comp measurable_fst) measurable_const)

theorem hitCylinder_bound (S : Finset ℕ) {w : ℝ} (hw : 0 ≤ w) :
    restorations.real (hitCylinder S w) ≤ S.card*w := by
  apply (measureReal_biUnion_finset_le _ _).trans
  have h : MeasurePreserving Prod.fst restorations clocks := measurePreserving_fst
  have hh (i : ℕ) : restorations.real {z | z.1 i ≤ w} ≤ w :=
    (h.measureReal_preimage (measurableSet_le (measurable_pi_apply i)
      measurable_const).nullMeasurableSet).trans_le (clock_hit hw i)
  simpa using (Finset.sum_le_sum (s:=S) (fun i _ => hh i))

def shiftedPath (m : ℝ) (Y : Path) : Path := fun i => Y i-m

theorem cylinder_no_hit {S : Finset ℕ} {B : Set (S → ℝ)} {w : ℝ} {z : Path × Path}
    (hz : z ∉ hitCylinder S w) (Y : Path) (m : ℝ) :
    restored w m Y z ∈ cylinder S B ↔ shiftedPath m Y ∈ cylinder S B := by
  have he : S.restrict (restored w m Y z) = S.restrict (shiftedPath m Y) := by
    ext i
    have h : ¬z.1 i ≤ w := fun h => hz (mem_iUnion₂.mpr ⟨i,i.2,h⟩)
    exact congrArg (fun y => y - m) (if_neg h)
  rw [mem_cylinder,mem_cylinder,he]

theorem cylinder_marks_bound {μ : Measure BackSample} [IsProbabilityMeasure μ]
    {Y : BackSample → Path} (hY : Measurable Y) {w m : ℝ} (hw : 0 < w)
    {S : Finset ℕ} {B : Set (S → ℝ)} (hB : MeasurableSet B) {F : Set BackSample}
    (hF : MeasurableSet F) (hs : S.card*w ≤ 0.00000001) {D : Set Path} (hD : MeasurableSet D)
    (hh : ∀ᵐ x ∂μ, x ∉ F → 0.00000008 ≤ restorations.real {z | restored w m (Y x) z ∈ D}) :
    let R := fun p : BackSample × (Path × Path) => restored w m (Y p.1) p.2
    let Q := μ.prod restorations
    (Q.real (R ⁻¹' cylinder S B) - S.card*w - μ.real F)*0.00000007 ≤
      Q.real (R ⁻¹' (cylinder S B ∩ D)) := by
  intro R Q
  let A := {x | shiftedPath m (Y x) ∈ cylinder S B}
  have hA : MeasurableSet A := (show Measurable (fun x => shiftedPath m (Y x)) from
    measurable_pi_lambda _ (fun i => (hY.eval (a:=i)).sub_const m)) (hB.cylinder S)
  have hR : Measurable R := (measurable_restore w m).comp
    ((hY.comp measurable_fst).prodMk measurable_snd)
  have hp : Q.real (R ⁻¹' cylinder S B) ≤ μ.real A + S.card*w := by
    have hi : R ⁻¹' cylinder S B ⊆ Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' hitCylinder S w := by
      intro p hp
      by_cases h : p.2 ∈ hitCylinder S w
      · exact Or.inr h
      · exact Or.inl ((cylinder_no_hit h (Y p.1) m).mp hp)
    apply (measureReal_mono hi).trans
    apply (measureReal_union_le _ _).trans
    rw [measurePreserving_fst.measureReal_preimage hA.nullMeasurableSet,
      measurePreserving_snd.measureReal_preimage (hitCylinder_meas S w).nullMeasurableSet]
    exact add_le_add le_rfl (hitCylinder_bound S hw.le)
  apply le_trans _ (sections_lower (hA.diff hF) (hR ((hB.cylinder S).inter hD))
    (by norm_num : (0:ℝ) ≤ 0.00000007) ?_)
  · exact mul_le_mul_of_nonneg_right ((sub_le_sub (sub_le_iff_le_add.mpr hp) le_rfl).trans
      (difference_lower A F)) (by norm_num)
  · filter_upwards [hh] with x hx hxf
    let G := {z | restored w m (Y x) z ∈ D}
    have h₁ : 0.00000008 ≤ restorations.real G := hx hxf.2
    have h₂ := (hitCylinder_bound S hw.le).trans hs
    have h₃ : 0.00000007 ≤ restorations.real G - restorations.real (hitCylinder S w) := by
      linarith only [h₁,h₂]
    apply (h₃.trans (difference_lower _ _)).trans
    exact measureReal_mono fun z hz => ⟨(cylinder_no_hit hz.2 _ _).mpr hxf.1,hz.1⟩

end KacChapterSeven
