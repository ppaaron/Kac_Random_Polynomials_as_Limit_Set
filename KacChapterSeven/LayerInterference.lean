import KacChapterSeven.DiscountedMarks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def radMark (L : ℝ) (j : ℕ) := Real.exp (-(0.99*L/((j:ℝ)+1)))
def markSample (L : ℝ) (w : MarkColumns) (i : ℕ) := radMark L (firstIndex (w i))
def tailStart (i l j : ℕ) : ℕ := if l < i then 0 else if l = i then j+1
  else ⌊collisionFactor (l-i-1) * ((j:ℝ)+1)⌋₊ + 1
def massBudget (i l : ℕ) : ℝ := 100000 * 2^(Nat.dist i l)

def interference (L : ℝ) (m : Path) (i l : ℕ) :=
  ⋃ j, ((fun w : MarkColumns => w i) ⁻¹' firstHit j) ∩
    ((fun w => w l) ⁻¹' (afterMark (tailStart i l j) ⁻¹'
      massExcess (m l) (radMark L j) (massBudget i l)))

theorem radMark_bounds {L : ℝ} (hL : 0 < L) (j : ℕ) : radMark L j ∈ Ioo (0:ℝ) 1 :=
  ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))⟩

theorem radMark_strict {L : ℝ} (hL : 0 < L) : StrictMono (radMark L) := by
  intro j l hjl
  apply Real.exp_lt_exp.mpr
  exact neg_lt_neg (div_lt_div_of_pos_left (by positivity) (by positivity)
    (add_lt_add_left (Nat.cast_lt.mpr hjl) _))

theorem interference_meas (L : ℝ) (m : Path) (i l : ℕ) : MeasurableSet (interference L m i l) :=
  MeasurableSet.iUnion fun _ => ((firstHit_meas _).preimage (measurable_pi_apply i)).inter
    (((massExcess_meas _ _ _).preimage (afterMark_meas _)).preimage (measurable_pi_apply l))

theorem interference_prob {L : ℝ} (hL : 0 < L) {m : Path} (hm : ∀ i, 2 ≤ m i) (i l : ℕ) :
    (columns m).real (interference L m i l) ≤ 0.00002 * (1/2)^Nat.dist i l := by
  letI := columns_prob hm
  have hp : 0 < massBudget i l := by unfold massBudget; positivity
  have ht := (hit_averages (hm i)).1.mul_right (2/massBudget i l)
  rw [one_mul,show 2/massBudget i l = 0.00002 * (1/2)^Nat.dist i l by
    unfold massBudget; rw [div_pow,one_pow]; ring] at ht
  apply real_union_of_series _ ht
  intro j
  rw [conditioned_column hm _ _ _ _ (by intro h; subst l; simp [tailStart])
    (massExcess_meas _ _ _)]
  obtain ⟨ha,hb⟩ := radMark_bounds hL j
  exact mul_le_mul_of_nonneg_left ((massExcess_prob (hm l) ⟨ha.le,hb⟩ hp).trans_eq
    (by unfold massBudget; rw [div_pow,one_pow]; ring)) measureReal_nonneg

def blockInterference (L : ℝ) (m : Path) (i : ℕ) :=
  ⋃ l ∈ block (clusterIndex i), interference L m i l

theorem blockInterference_prob {L : ℝ} (hL : 0 < L) {m : Path} (hm : ∀ i, 2 ≤ m i) (i : ℕ) :
    (columns m).real (blockInterference L m i) ≤ 0.00008 := by
  letI := columns_prob hm
  let E := fun t => interference L m i (i+t) ∪
    (interference L m i (i-t) ∩ {_w : MarkColumns | t ≤ i})
  have hs : blockInterference L m i ⊆ ⋃ t, E t := by
    intro w hw
    obtain ⟨l,_,hl⟩ := mem_iUnion₂.mp hw
    rcases le_total i l with h|h
    · exact mem_iUnion.mpr ⟨l-i,Or.inl (by rwa [Nat.add_sub_of_le h])⟩
    · exact mem_iUnion.mpr ⟨i-l,Or.inr ⟨by rwa [Nat.sub_sub_self h],Nat.sub_le _ _⟩⟩
  apply (measureReal_mono hs (measure_ne_top (columns m) _)).trans
  have ht := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_left 0.00004
  rw [show (0.00004:ℝ)*(1-1/2)⁻¹ = 0.00008 by norm_num] at ht
  apply real_union_of_series _ ht
  intro t
  have h := interference_prob hL hm i (i+t)
  rw [show Nat.dist i (i+t) = t by unfold Nat.dist; omega] at h
  have h' : (columns m).real (interference L m i (i-t) ∩ {_w : MarkColumns | t ≤ i}) ≤
      0.00002 * (1/2)^t := by
    by_cases hti : t ≤ i
    · apply (measureReal_mono inter_subset_left (measure_ne_top (columns m) _)).trans
      simpa only [show Nat.dist i (i-t) = t by unfold Nat.dist; omega] using interference_prob hL hm i (i-t)
    · simp only [hti,setOf_false,inter_empty,measureReal_empty]
      positivity
  exact (measureReal_union_le _ _).trans ((add_le_add h h').trans_eq (by ring))

end KacChapterSeven
