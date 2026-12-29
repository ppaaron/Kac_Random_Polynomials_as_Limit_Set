import KacChapterSeven.ClusterPolynomial

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def deep (k : ℕ) := Finset.Ico (firstLayer k+k/1000) (firstLayer k+(k+1))
def horizon (m : Path) (k i : ℕ) := ⌈m i * Real.exp (width k)⌉₊

theorem deep_ordinary {i k : ℕ} (hi : i ∈ deep k) :
    i ∈ Finset.Ico (firstLayer k) (firstLayer k+(k+1)) := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  exact Finset.mem_Ico.mpr ⟨by omega,h₂⟩

theorem deep_in_block (k : ℕ) : deep k ⊆ block k := by
  intro i hi
  have h := Finset.mem_Ico.mp (deep_ordinary hi)
  unfold block
  rw [firstLayer]
  exact Finset.mem_Ico.mpr ⟨h.1,h.2.trans (Nat.lt_succ_self _)⟩

theorem retained_deep {i k d : ℕ} (hi : i ∈ retained d k) :
    i ∈ deep k ∧ i+1 ∈ deep k := by
  unfold retained pairTrim at hi
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  simp only [deep,Finset.mem_Ico]
  omega

theorem width_growth : Tendsto width atTop atTop :=
  tendsto_atTop_mono (f := fun k : ℕ => (k:ℝ)) (fun k => by simp [width])
    tendsto_natCast_atTop_atTop

theorem sixty_mono {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L) :
    Monotone m := monotone_nat_of_le_succ fun i =>
  le_trans (by linarith [all_scales hp (by linarith) i]) (mark_spacing hp hL i)

theorem deep_min_scale {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    {k i : ℕ} (hk : 5 ≤ k) (hi : i ∈ deep k) : 10^8 ≤ m i := by
  have hv : 5 ≤ i := hk.trans ((first_strict.id_le k).trans (Finset.mem_Ico.mp (deep_ordinary hi)).1)
  have h := mark_scale_later hp hL 0 5
  rw [zero_add] at h
  apply le_trans _ (sixty_mono hp hL hv)
  linarith only [h,mark_minimum hp hL 0]

theorem deep_upper_scale {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    {k i : ℕ} (hi : i ∈ deep k) :
    m i * Real.exp (4*L*width k) ≤ m (firstLayer (k+1)) := by
  rw [firstLayer,(hp.2 k).2.1]
  exact mul_le_mul_of_nonneg_right (sixty_mono hp hL
    (Finset.mem_Ico.mp (deep_ordinary hi)).2.le) (Real.exp_pos _).le

theorem deep_level {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 10^12 ≤ L)
    {k i : ℕ} (hi : i ∈ deep k) :
    m i * sd m b k ^ 2 * Real.exp (10*width k) ≤ layerLevel L b i ^ 2 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Ico.mp hi
  let j := i-firstLayer k
  have hj : j < k+1 := by unfold j; omega
  have hw : width k ≤ 1000*((j:ℝ)+1) := by
    unfold width
    exact_mod_cast (show k+1 ≤ 1000*(j+1) by unfold j; omega)
  have hd : 4.1*j+10*width k ≤ 2*(j*L+L-0.99*L) := by
    linarith only [hw,hL,Nat.cast_nonneg (α := ℝ) j,
      mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg j)]
  have he : firstLayer k + j = i := by unfold j; omega
  have hb := (hp.2 k).2.2.1 j hj
  have hm := (hp.2 k).1 j hj.le
  rw [he] at hb hm
  have hpos := zero_lt_one.trans_le (one_le_two.trans (base_scale hp (by linarith) k))
  have hsq : layerLevel L b i ^ 2 =
      m (firstLayer k) * sd m b k ^ 2 * Real.exp (2*(j*L+L-0.99*L)) := by
    rw [layerLevel,hb,mul_pow, sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt hpos.le,
      ← pow_mul,mul_comm j, pow_mul,neg_sq,← pow_mul,mul_comm 2,pow_mul,← Real.exp_nat_mul,
      two_mul,Real.exp_add,sub_eq_add_neg,Real.exp_add,Real.exp_add,sd]
    ring
  rw [hsq,hm,mul_right_comm (m (firstLayer k)),mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hd) (by positivity)

end KacChapterSeven
