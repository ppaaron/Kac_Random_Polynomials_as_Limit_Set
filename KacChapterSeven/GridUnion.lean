import KacChapterSeven.ShortSet

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet KacSecondMomentLimitSet

def shortRows (n : ℕ) (m b a : Path) (σ : Bool → ℝ) (y δ ρ : ℝ) (F : Finset RowIndex) :=
  {w | ∃ S ⊆ F, (S.card:ℝ)*Real.log (Real.log n) ≤ δ*Real.log n ∧
    ρ*Real.log n ≤ ∑ s ∈ S, (gridRoots m b a σ n y s w:ℝ)}

theorem grid_union {m b : Path} {L A B ρ D R : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hA : 0 ≤ A) (hb : 0 < B)
    (hr : 0 < ρ) (hd : 0 < D) (hR : 0 ≤ R) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (F : Finset RowIndex) (y : ℝ),
      RowGrid n (gridCap ρ n) F y → (F.card:ℝ) ≤ R*Real.log n →
      ∀ (σ : Bool → ℝ), (∀ i, |σ i| = 1) → ∀ a c : Path, RowOffsets m b a c B n →
      (tableLaw m).real (shortRows n m b a σ y δ ρ F) ≤ (n:ℝ)^(-A) + (n:ℝ)^(-D) := by
  have hd' : 0 < D+R*Real.log 2 :=
    add_pos_of_pos_of_nonneg hd (mul_nonneg hR (by linarith [Real.log_two_gt_d9]))
  obtain ⟨δ,hδ,ht⟩ := grid_tail hp hL hA hb hr hd'
  letI := table_probability (all_scales hp (by linarith))
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht,eventually_ge_atTop 3,(Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually
      (eventually_gt_atTop 0)] with n h hn hl
  intro F y hg hf σ hσ a c ho
  change 0 < Real.log (Real.log n) at hl
  let E (S : Finset RowIndex) := {w | w ∉ localFailure L A n m b ∧
    ρ*Real.log n ≤ ∑ s ∈ S, (gridRoots m b a σ n y s w:ℝ)}
  have hsize (S : Finset RowIndex) : (S.card:ℝ) ≤ δ/Real.log (Real.log n)*Real.log n ↔
      (S.card:ℝ)*Real.log (Real.log n) ≤ δ*Real.log n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
  have hv := finite_subset_exponential_union_bound (P:=tableLaw m) F E
    (δ:=δ/Real.log (Real.log n)) (D:=D) (by norm_num : (0:ℝ) ≤ 1) hf
    (fun S hs hS => by rw [one_mul]; exact h S y (hg.subset hs) ((hsize S).mp hS) σ hσ a c ho)
  rw [one_mul,←neg_mul,mul_comm (-D),← Real.rpow_def_of_pos (by positivity : (0:ℝ)<n)] at hv
  apply le_trans _ (add_le_add (local_tail hp hL hA hn) hv)
  apply le_trans _ (measureReal_union_le _ _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro w ⟨S,hs,hS,hw⟩
  by_cases he : w ∈ localFailure L A n m b
  · exact Or.inl he
  · exact Or.inr ⟨S,hs,(hsize S).mpr hS,he,hw⟩

end KacChapterSeven
