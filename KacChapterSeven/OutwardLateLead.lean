import KacChapterSeven.OutwardQuietCap

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def lateLead (k m : ℕ) := lead (markSize k) m ∩ safeBefore k m

theorem lateLead_meas (k m : ℕ) : MeasurableSet (lateLead k m) :=
  (lead_meas _ _).inter (safe_meas _ _)

theorem lateLead_prob (k m : ℕ) : outP.real (lateLead k m) =
    outP.real (quiet m (markSize k) ∩ safeBefore k m) *
      outwardLaw.real {x | height k/4 < x} := by
  let B := {x : Path | height k/4 < x 0}
  have hb : MeasurableSet B := measurableSet_lt measurable_const (measurable_pi_apply 0)
  have he : lateLead k m = (quiet m (markSize k) ∩ safeBefore k m) ∩ suffix m ⁻¹' B := by
    ext x
    simp [lateLead,lead,suffix,B,show 16 * markSize k = height k/4 by unfold markSize; ring,
      and_assoc,and_comm]
  have hd : DependsBefore m (quiet m (markSize k) ∩ safeBefore k m) := by
    intro x y h
    exact and_congr (quiet_local m _ x y h) (safe_local k m x y h)
  rw [he,prefix_suffix_probability ((quiet_meas m _).inter (safe_meas k m)) hd hb]
  congr 1
  exact (out_eval 0).measureReal_preimage
    (show MeasurableSet {x : ℝ | height k/4 < x} from
      measurableSet_lt measurable_const measurable_id).nullMeasurableSet

def lateTrial (k : ℕ) := ⋃ i : Fin (trials k / 2), lateLead k (trials k / 2 + i.val)

theorem lateTrial_meas (k : ℕ) : MeasurableSet (lateTrial k) :=
  MeasurableSet.iUnion fun _ => lateLead_meas k _

theorem lateTrial_size : ∀ᶠ k in atTop, height k ≤ ((trials k / 2 : ℕ):ℝ) ∧
    scale k * height k / (8192 * errorConstant) ≤ ((trials k / 2 : ℕ):ℝ) := by
  have hc := errorConstant_pos
  filter_upwards [trials_bounds,scale_tendsto.eventually (eventually_ge_atTop (8192*errorConstant)),
    height_tendsto.eventually (eventually_ge_atTop 1)] with k hk ha hb
  have h₁ : height k ≤ scale k * height k / (8192 * errorConstant) := by
    rw [le_div_iff₀ (by positivity),mul_comm (height k)]
    exact mul_le_mul_of_nonneg_right ha (height_pos k).le
  suffices h : scale k * height k / (8192 * errorConstant) ≤ ((trials k / 2 : ℕ):ℝ) from
    ⟨h₁.trans h,h⟩
  have h₂ : (trials k:ℝ) ≤ 2 * ((trials k / 2 : ℕ):ℝ) + 1 := by
    exact_mod_cast (show trials k ≤ 2*(trials k/2) + 1 by omega)
  have he : scale k * height k / (2048 * errorConstant) =
      4*(scale k * height k / (8192 * errorConstant)) := by ring
  linarith only [h₁,h₂,hb,hk.1,he]

theorem lateTrial_prob : ∀ᶠ k in atTop, success / 8 ≤ outP.real (lateTrial k) := by
  letI := outP_probability
  filter_upwards [lateTrial_size,quiet_probability,safe_prob,
    height_tendsto.eventually (eventually_ge_atTop (4*shift))] with k hk hq hs hbig
  have hh := height_pos k
  have hp := zero_lt_one.trans_le (scale_one_le k)
  have hc := errorConstant_pos
  have hn := normalizer_pos
  have ht : 0 < markSize k := div_pos hh (by norm_num)
  let J := fun i : Fin (trials k / 2) => trials k / 2 + i.val
  have hd : Pairwise (fun i j => Disjoint (lateLead k (J i)) (lateLead k (J j))) := by
    intro i j hij
    have hne : J i ≠ J j := fun h => hij (Fin.ext (Nat.add_left_cancel h))
    rcases lt_or_gt_of_ne hne with h|h
    · exact (lead_exclusive ht h).mono inter_subset_left inter_subset_left
    · exact (lead_exclusive ht h).symm.mono inter_subset_left inter_subset_left
  rw [lateTrial,measureReal_iUnion_fintype hd (fun i => lateLead_meas _ _)]
  let p := normalizer / (2 * scale k * height k)
  have h (i : Fin (trials k / 2)) : 1/4*p ≤ outP.real (lateLead k (J i)) := by
    have hi : J i ≤ trials k := by unfold J; omega
    have hu := (measureReal_union_le _ _).trans (add_le_add (hq (J i) hi) (hs (J i) hi))
    rw [← compl_inter, measureReal_compl ((quiet_meas _ _).inter (safe_meas _ _)),probReal_univ] at hu
    rw [lateLead_prob]
    exact mul_le_mul (by linarith only [hu]) (outward_spike k hbig)
      (by unfold p; positivity) measureReal_nonneg
  apply le_trans _ (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_right hk.2 (by unfold p; positivity : 0 ≤ 1/4*p))
  unfold success p
  exact le_of_eq (by field_simp; ring)

end KacChapterSeven
