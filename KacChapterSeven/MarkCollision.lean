import KacChapterSeven.FirstMarkSeries

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def hitBy (x : ℝ) := ⋃ j ∈ Finset.range (⌊x⌋₊+1), firstHit j

theorem hitBy_meas (x : ℝ) : MeasurableSet (hitBy x) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => firstHit_meas _

theorem hitBy_prob {a x : ℝ} (ha : 2 ≤ a) (hx : 0 ≤ x) :
    (markColumn a).real (hitBy x) ≤ (x+1)/a := by
  have hp : 0 < a := by linarith
  have hq : 0 ≤ 1-1/a := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  apply (measureReal_biUnion_finset_le _ _).trans
  have h (j : ℕ) : (markColumn a).real (firstHit j) ≤ 1/a := by
    rw [hit_mass_real ha]
    exact mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ hq (sub_le_self _ (by positivity)))
  apply (Finset.sum_le_sum (fun j _ => h j)).trans
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_one_div]
  exact div_le_div_of_nonneg_right (by linarith only [Nat.floor_le hx]) hp.le

def crowded (i j : ℕ) (c : ℝ) :=
  ⋃ l : ℕ, (fun w : MarkColumns => w i) ⁻¹' firstHit l ∩
    (fun w : MarkColumns => w j) ⁻¹' hitBy (c*((l:ℝ)+1))

theorem crowded_probability {m : Path} (hm : ∀ i, 2 ≤ m i)
    {i j : ℕ} (hij : i ≠ j) {c : ℝ} (hc : 0 ≤ c) :
    (columns m).real (crowded i j c) ≤ (c*m i + 1) / m j := by
  letI := columns_prob hm
  obtain ⟨h₀,h₁⟩ := hit_averages (hm i)
  have h := (((h₁.mul_left c).add h₀).div_const (m j))
  apply real_union_of_series _ h
  intro l
  let x := c*((l:ℝ)+1)
  have hind := (columns_indep hm).indepFun hij
  rw [measureReal_def,hind.measure_inter_preimage_eq_mul _ _ (firstHit_meas _) (hitBy_meas _),
    ENNReal.toReal_mul]
  change (columns m).real ((fun w => w i) ⁻¹' firstHit l) *
    (columns m).real ((fun w => w j) ⁻¹' hitBy x) ≤ _
  rw [(column_map hm i).measureReal_preimage (firstHit_meas l).nullMeasurableSet,
    (column_map hm j).measureReal_preimage (hitBy_meas x).nullMeasurableSet]
  apply (mul_le_mul_of_nonneg_left (hitBy_prob (hm j) (by unfold x; positivity))
    measureReal_nonneg).trans
  unfold x
  exact le_of_eq (by ring)

def collisionFactor (l : ℕ) : ℝ := 1 + 1.021*((l:ℝ)+1)
def collision (i : ℕ) := ⋃ l : ℕ, crowded i (i+(l+1)) (collisionFactor l)

/-- The first positions need only be compared to later layers of the
current cluster. The 0.035 bound even holds for the union over all later layers. -/
theorem collision_probability {L : ℝ} {m b : Path} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (i : ℕ) : (columns m).real (collision i) < 0.035 := by
  have hm := all_scales hp (by linarith)
  letI := columns_prob hm
  let q := (1:ℝ)/60
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  have hs := hasSum_geometric_of_lt_one hq.le hq'
  have ht := hasSum_coe_mul_geometric_of_norm_lt_one (show ‖q‖ < 1 by
    rwa [Real.norm_of_nonneg hq.le])
  have h := (((ht.add hs).mul_left 1.021).add (hs.mul_left (1+q))).mul_right q
  refine lt_of_le_of_lt (real_union_of_series ?_ h) ?_
  · intro l
    have hi := mark_minimum hp hL i
    have ha : 0 < m i := by linarith
    have hc : 0 ≤ collisionFactor l := by unfold collisionFactor; positivity
    apply (crowded_probability hm (by omega : i ≠ i+(l+1)) hc).trans
    apply (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mark_scale_later hp hL i (l+1))).trans
    change _ ≤ (1.021*(l*q^l + q^l)+(1+q)*q^l)*q
    rw [show (1.021*(l*q^l + q^l)+(1+q)*q^l)*q = (collisionFactor l+q)*q^(l+1) by
      unfold collisionFactor; rw [pow_succ]; ring]
    unfold q
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hi (show 0 ≤ (60:ℝ)^(l+1) by positivity)]
  · unfold q
    norm_num

end KacChapterSeven
