import KacLimitSet2611.GaussianSignGrid

/-! Half-open cells and their product rectangles for the existing uniform grid. -/

open MeasureTheory Filter Set
open scoped BigOperators ENNReal Topology

namespace KacLimitSet2611

def halfOpenRectangle {ι : Type*} (a b : ι → ℝ) : Set (ι → ℝ) :=
  univ.pi (fun i => Ico (a i) (b i))

theorem measurableSet_halfOpenRectangle {ι : Type*} [Countable ι] (a b : ι → ℝ) :
    MeasurableSet (halfOpenRectangle a b) :=
  (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _ => measurableSet_Ico))

theorem volume_halfOpenRectangle {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : a ≤ b) :
    (volume : Measure (ι → ℝ)) (halfOpenRectangle a b) = ENNReal.ofReal (∏ i : ι, (b i - a i)) := by
  rw [halfOpenRectangle, Real.volume_pi_Ico (a := a) (b := b)]
  exact (ENNReal.ofReal_prod_of_nonneg (s := Finset.univ) (f := fun i => b i - a i)
    (fun i _ => sub_nonneg.mpr (hab i))).symm

noncomputable def gaussianGridCell (a b : ℝ) (m : ℕ) (j : Fin (m+1)) : Set ℝ :=
  Ico (gaussianGridPoint a b m j.val) (gaussianGridPoint a b m (j.val+1))

theorem gaussianGridCell_subset {a b : ℝ} (hab : a ≤ b) (m : ℕ) (j : Fin (m+1)) :
    gaussianGridCell a b m j ⊆ Ico a b := by
  have h := gaussianGridPoint_mono hab m
  have hlo : a ≤ gaussianGridPoint a b m j.val := by
    simpa only [gaussianGridPoint_zero] using h (Nat.zero_le j.val)
  have hhi : gaussianGridPoint a b m (j.val+1) ≤ b := by
    simpa only [gaussianGridPoint_last] using h (Nat.succ_le_of_lt j.isLt)
  exact fun _ hx => ⟨hlo.trans hx.1, hx.2.trans_le hhi⟩

theorem pairwise_disjoint_gaussianGridCell {a b : ℝ} (hab : a ≤ b) (m : ℕ) :
    Pairwise (fun j k : Fin (m+1) => Disjoint (gaussianGridCell a b m j) (gaussianGridCell a b m k)) := by
  have h (j k : Fin (m+1)) (hjk : j < k) :
      Disjoint (gaussianGridCell a b m j) (gaussianGridCell a b m k) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ht := gaussianGridPoint_mono hab m (Nat.succ_le_of_lt hjk)
    exact (not_lt_of_ge (ht.trans hy.1)) hx.2
  intro j k hjk
  rcases lt_or_gt_of_ne hjk with hjk | hkj
  · exact h j k hjk
  · exact (h k j hkj).symm

theorem exists_mem_gaussianGridCell {a b x : ℝ} (hx : x ∈ Ico a b) (m : ℕ) :
    ∃ j : Fin (m+1), x ∈ gaussianGridCell a b m j := by
  have h : x ∈ Ico (gaussianGridPoint a b m 0) (gaussianGridPoint a b m (m+1)) := by
    simpa only [gaussianGridPoint_zero, gaussianGridPoint_last] using hx
  have he := Ico_subset_biUnion_Ico (m+1) (gaussianGridPoint a b m) h
  simp only [mem_iUnion, Finset.mem_range] at he
  obtain ⟨j,hj,hxj⟩ := he
  exact ⟨⟨j,hj⟩,hxj⟩

noncomputable def gaussianGridCellIndex {a b : ℝ} (m : ℕ) (x : Ico a b) : Fin (m+1) :=
  (exists_mem_gaussianGridCell x.property m).choose

theorem mem_gaussianGridCell_index {a b : ℝ} (m : ℕ) (x : Ico a b) :
    (x : ℝ) ∈ gaussianGridCell a b m (gaussianGridCellIndex m x) :=
  (exists_mem_gaussianGridCell x.property m).choose_spec

theorem gaussianGridCellIndex_eq_of_mem {a b : ℝ} (hab : a ≤ b) {m : ℕ} {x : Ico a b}
    {j : Fin (m+1)} (hj : (x : ℝ) ∈ gaussianGridCell a b m j) :
    gaussianGridCellIndex m x = j := by
  by_contra he
  exact Set.disjoint_left.mp (pairwise_disjoint_gaussianGridCell hab m he)
    (mem_gaussianGridCell_index m x) hj

theorem abs_sub_le_gaussianGridStep_of_mem_cell {a b x y : ℝ} {m : ℕ} {j : Fin (m+1)}
    (hx : x ∈ gaussianGridCell a b m j) (hy : y ∈ gaussianGridCell a b m j) :
    |x-y| ≤ gaussianGridStep a b m := by
  rw [← gaussianGridPoint_succ_sub a b m j.val, abs_le]
  have hx₁ := hx.1
  have hx₂ := hx.2
  have hy₁ := hy.1
  have hy₂ := hy.2
  constructor <;> linarith

theorem gaussianGridCellIndex_eventually_injective {α : Type*} [Fintype α] {a b : ℝ}
    (v : α → Ico a b) (hv : Function.Injective v) :
    ∀ᶠ m in atTop, Function.Injective (gaussianGridCellIndex m ∘ v) := by
  classical
  have hsep (x y : α) : ∀ᶠ m in atTop,
      x ≠ y → gaussianGridStep a b m < |(v x : ℝ) - (v y : ℝ)| := by
    by_cases hxy : x = y
    · exact Eventually.of_forall (fun _ hne => (hne hxy).elim)
    · have hpos : 0 < |(v x : ℝ) - (v y : ℝ)| :=
        abs_pos.mpr (sub_ne_zero.mpr (fun he => hxy (hv (Subtype.ext he))))
      exact ((tendsto_order.mp (tendsto_gaussianGridStep a b)).2 _ hpos).mono
        (fun _ h _ => h)
  have hsep_all : ∀ᶠ m in atTop, ∀ x ∈ (Finset.univ : Finset α), ∀ y ∈ (Finset.univ : Finset α),
      x ≠ y → gaussianGridStep a b m < |(v x : ℝ) - (v y : ℝ)| :=
    (Finset.eventually_all _).mpr (fun x _ => (Finset.eventually_all _).mpr (fun y _ => hsep x y))
  filter_upwards [hsep_all] with m hm
  intro x y he
  by_contra hne
  change gaussianGridCellIndex m (v x) = gaussianGridCellIndex m (v y) at he
  have hy := mem_gaussianGridCell_index m (v y)
  rw [← he] at hy
  exact (not_le_of_gt (hm x (Finset.mem_univ x) y (Finset.mem_univ y) hne))
    (abs_sub_le_gaussianGridStep_of_mem_cell (mem_gaussianGridCell_index m (v x)) hy)

noncomputable def gaussianGridTag {ι : Type*} (a b : ι → ℝ) (m : ℕ)
    (j : ι → Fin (m+1)) : ι → ℝ :=
  fun i => gaussianGridPoint (a i) (b i) m (j i).val

noncomputable def gaussianGridRectangle {ι : Type*} (a b : ι → ℝ) (m : ℕ)
    (j : ι → Fin (m+1)) : Set (ι → ℝ) :=
  univ.pi (fun i => gaussianGridCell (a i) (b i) m (j i))

theorem measurableSet_gaussianGridRectangle {ι : Type*} [Countable ι] (a b : ι → ℝ) (m : ℕ)
    (j : ι → Fin (m+1)) : MeasurableSet (gaussianGridRectangle a b m j) :=
  (measurableSet_pi countable_univ).mpr (Or.inl (fun _ _ => measurableSet_Ico))

theorem gaussianGridRectangle_subset {ι : Type*} {a b : ι → ℝ} (hab : a ≤ b) (m : ℕ)
    (j : ι → Fin (m+1)) : gaussianGridRectangle a b m j ⊆ halfOpenRectangle a b := by
  intro x hx
  apply mem_univ_pi.mpr
  exact fun i => gaussianGridCell_subset (hab i) m (j i) ((mem_univ_pi.mp hx) i)

theorem pairwise_disjoint_gaussianGridRectangle {ι : Type*} {a b : ι → ℝ} (hab : a ≤ b) (m : ℕ) :
    Pairwise (fun j k : ι → Fin (m+1) => Disjoint (gaussianGridRectangle a b m j)
      (gaussianGridRectangle a b m k)) := by
  intro j k hjk
  obtain ⟨i,hi⟩ := not_forall.mp (fun he : ∀ i, j i = k i => hjk (funext he))
  exact Set.disjoint_left.mpr (fun _ hx hy =>
    Set.disjoint_left.mp (pairwise_disjoint_gaussianGridCell (hab i) m hi)
      ((mem_univ_pi.mp hx) i) ((mem_univ_pi.mp hy) i))

theorem gaussianGridTag_mem_closedRectangle {ι : Type*} {a b : ι → ℝ} (hab : a ≤ b) (m : ℕ)
    (j : ι → Fin (m+1)) : gaussianGridTag a b m j ∈ univ.pi (fun i => Icc (a i) (b i)) := by
  apply mem_univ_pi.mpr
  intro i
  have h := gaussianGridPoint_mono (hab i) m
  exact ⟨by simpa only [gaussianGridTag, gaussianGridPoint_zero] using h (Nat.zero_le (j i).val),
    by simpa only [gaussianGridTag, gaussianGridPoint_last] using h (j i).isLt.le⟩

theorem volume_gaussianGridRectangle {ι : Type*} [Fintype ι] {a b : ι → ℝ} (hab : a ≤ b) (m : ℕ)
    (j : ι → Fin (m+1)) : (volume : Measure (ι → ℝ)) (gaussianGridRectangle a b m j) =
      ENNReal.ofReal (∏ i, gaussianGridStep (a i) (b i) m) := by
  have h := volume_halfOpenRectangle
    (a := fun i => gaussianGridPoint (a i) (b i) m (j i).val)
    (b := fun i => gaussianGridPoint (a i) (b i) m ((j i).val+1))
    (fun i => gaussianGridPoint_mono (hab i) m (Nat.le_succ _))
  simpa only [halfOpenRectangle, gaussianGridRectangle, gaussianGridCell, gaussianGridPoint_succ_sub] using h

end KacLimitSet2611
