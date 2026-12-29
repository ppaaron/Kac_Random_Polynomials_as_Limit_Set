import KacChapterSeven.ColumnBlocks

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- A fixed small proportion of each end can be discarded in C.2.2.
The constant offset also removes any prescribed finite initial segment. -/
def pairTrim (d k : ℕ) := d + k/1000
def retained (d k : ℕ) := Finset.Ico (firstLayer k + pairTrim d k)
    (firstLayer k + (k - pairTrim d k))
def pairBlocks (r : ℝ) (v : ℕ) := ⌊Real.sqrt (1.998*r*v)⌋₊

theorem retained_in_block (d k i : ℕ) (hi : i ∈ retained d k) :
    i ∈ block k ∧ i+1 ∈ block k := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  unfold block
  rw [firstLayer,Finset.mem_Ico,Finset.mem_Ico]
  omega

theorem retained_bound (d k : ℕ) :
    (retained d k).card ≤ k ∧
    0.998 * (k:ℝ) - 2*d ≤ ((retained d k).card : ℝ) := by
  unfold retained pairTrim
  rw [Nat.card_Ico]
  constructor
  · omega
  have h : 998*k ≤ 2000*d + 1000*(firstLayer k + (k-(d+k/1000)) - (firstLayer k+(d+k/1000))) :=
    by omega
  have h' := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at h'
  linarith only [h']

theorem pairBlocks_estimate {r : ℝ} (hr : 0 < r) (v : ℕ) :
    (pairBlocks r v:ℝ)^2 ≤ 1.998*r*v ∧
    1.998*r*v ≤ ((pairBlocks r v:ℝ)+1)^2 := by
  have h : 0 ≤ 1.998*r*v := by positivity
  constructor
  · exact (pow_le_pow_left₀ (by positivity) (Nat.floor_le (Real.sqrt_nonneg _)) 2).trans_eq
      (Real.sq_sqrt h)
  exact (Real.sq_sqrt h).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Nat.lt_floor_add_one _).le 2)

theorem pairBlocks_growth {r : ℝ} (hr : 0 < r) : Tendsto (pairBlocks r) atTop atTop :=
  tendsto_nat_floor_atTop.comp (Real.tendsto_sqrt_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < 1.998*r)))

theorem retained_count (d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ v : ℕ in atTop, 0.995*r*v ≤
      ∑ k ∈ Finset.range (pairBlocks r v), ((retained d k).card:ℝ) := by
  filter_upwards [(pairBlocks_growth hr).eventually (eventually_ge_atTop (10000*(d+1)))]
    with v hv
  let H := pairBlocks r v
  have hH : 10000*((d:ℝ)+1) ≤ H := by exact_mod_cast hv
  have hp : 1 ≤ H := by unfold H; omega
  have hp' : 1 ≤ (H:ℝ) := by exact_mod_cast hp
  have hs : (∑ k ∈ Finset.range H, (k:ℝ))*2 = H * ((H:ℝ)-1) := by
    have h := congrArg Nat.cast (α := ℕ) (β := ℝ) (Finset.sum_range_id_mul_two H)
    push_cast [hp] at h
    exact h
  apply le_trans _ (Finset.sum_le_sum (s := Finset.range H) fun k _ => (retained_bound d k).2)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  have hu : 1.998*r*v ≤ ((H:ℝ)+1)^2 := (pairBlocks_estimate hr v).2
  nlinarith only [hu,hp',hs,mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg H),
    (show 10000 ≤ (H:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) d]),
    mul_le_mul_of_nonneg_right (show 10000 ≤ (H:ℝ) by
      linarith [Nat.cast_nonneg (α := ℝ) d]) (Nat.cast_nonneg (α := ℝ) H)]

end KacChapterSeven
