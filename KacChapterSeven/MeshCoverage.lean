import KacChapterSeven.SparseBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def meshSites (w δ : ℝ) (l j : ℕ) :=
  siteWindow w l (((j:ℝ)+1)*δ) (((j:ℝ)+2)*δ)

def meshFailure (w Y δ : ℝ) (l : ℕ) :=
  ⋃ j ∈ sparseCells Y δ, {z : MarkTable | occupied (meshSites w δ l j) z = ∅}

variable {w Y δ : ℝ} {l u v : ℕ} {m : Path}

theorem mesh_flag (h : l ∈ Finset.Ico u v) : FlagWindow u v (meshFailure w Y δ l) := by
  refine ⟨(sparseCells Y δ).biUnion (meshSites w δ l),?_,?_⟩
  · intro x y he
    have hf (j) (hj : j ∈ sparseCells Y δ) : occupied (meshSites w δ l j) x =
        occupied (meshSites w δ l j) y :=
      occupied_eq (flagPattern_mono (Finset.subset_biUnion_of_mem _ hj) he)
    simp only [meshFailure,mem_iUnion,mem_setOf_eq]
    exact ⟨fun ⟨j,hj,hh⟩ => ⟨j,hj,(hf j hj).symm.trans hh⟩,
      fun ⟨j,hj,hh⟩ => ⟨j,hj,(hf j hj).trans hh⟩⟩
  intro p hp
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hp
  rwa [(layerSites_mem.mp hj).1]

theorem mesh_tail (hm : ∀ i, 2 ≤ m i) (hw : 0 < w) (hd : 0 < δ) (hs : 2 ≤ w*δ) :
    (tableLaw m).real (meshFailure w Y δ l) ≤
      (sparseCells Y δ).card * Real.exp (-(δ/2*(w/m l))/4) := by
  letI := table_probability hm
  let E (j) := {z : MarkTable | occupied (meshSites w δ l j) z = ∅}
  have hh (j) (_ : j ∈ sparseCells Y δ) :
      (tableLaw m).real (E j) ≤ Real.exp (-(δ/2*(w/m l))/4) := by
    let S := meshSites w δ l j
    have he : E j ⊆ {z | ((occupied S z).card:ℝ) ≤ 0} := by
      intro z hz
      change occupied S z = ∅ at hz
      simp [hz]
    have hb := siteWindow_mass (l:=l) (a:=((j:ℝ)+1)*δ) (b:=((j:ℝ)+2)*δ)
      hw (by positivity) (show 0 < m l by linarith [hm l]) (by linarith only [hs])
    rw [show ((j:ℝ)+2)*δ-((j:ℝ)+1)*δ = δ by ring] at hb
    exact (measureReal_mono he (measure_ne_top _ _)).trans ((occupied_lower hm S
      (by simpa using flagMass_nn hm S)).trans (Real.exp_le_exp.mpr (by
        unfold S meshSites; linarith only [hb])))
  exact (measureReal_biUnion_finset_le (sparseCells Y δ) E).trans
    ((Finset.sum_le_sum hh).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul]))

theorem mesh_hit {z : MarkTable} (hw : 0 < w) (hd : 0 < δ) (h : z ∉ meshFailure w Y δ l)
    {x : ℝ} (hx : x ∈ Icc 0 Y) :
    ∃ p : MarkIndex, p.1 = l ∧ flagAt p z = 1 ∧ δ ≤ sitePosition w p ∧
      sitePosition w p ∈ Icc x (x+2*δ) := by
  let j := ⌊x/δ⌋₊
  have hj : j ∈ sparseCells Y δ := Finset.mem_range.mpr
    (Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hx.2 hd.le)))
  have ht : (occupied (meshSites w δ l j) z).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (fun he => h (mem_iUnion₂.mpr ⟨j,hj,he⟩))
  obtain ⟨p,hp⟩ := ht
  obtain ⟨hu,hv⟩ := Finset.mem_filter.mp hp
  obtain ⟨hl,ha,hb⟩ := (siteWindow_mem hw (by positivity : 0 ≤ ((j:ℝ)+2)*δ)).mp hu
  have hs : (j:ℝ)*δ ≤ x := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hx.1 hd.le))
  have hi : x < ((j:ℝ)+1)*δ := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  refine ⟨p,hl,hv,?_,?_,?_⟩ <;> unfold sitePosition <;>
    linarith only [ha,hb,hs,hi,mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) hd.le]

end KacChapterSeven
