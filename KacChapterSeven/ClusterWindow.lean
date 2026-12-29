import KacChapterSeven.ClusterMaximal

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def clusterTime (L : ℝ) (k : ℕ) : ℝ :=
  4.1 + ((4.1+4*L)/2) * k * ((k:ℝ)+1)

theorem cluster_time_next (L : ℝ) (k : ℕ) :
    clusterTime L (k+1) = clusterTime L k + (4.1+4*L)*width k := by
  unfold clusterTime width
  push_cast
  ring

theorem cluster_time_eq {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (k : ℕ) :
    m (firstLayer k) = Real.exp (clusterTime L k) := by
  induction k with
  | zero => simp [firstLayer,hp.1,clusterTime]
  | succ k ih =>
    rw [firstLayer,(hp.2 k).2.1,(hp.2 k).1 _ le_rfl,ih,← Real.exp_add,← Real.exp_add,
      cluster_time_next]
    congr 1
    unfold width
    push_cast
    ring

theorem cluster_time_bounds {L : ℝ} (hL : 30 ≤ L) (k : ℕ) :
    width k ^ 2 ≤ clusterTime L (k+1) ∧
    clusterTime L (k+2) + 1 ≤ (20*L) * width k ^ 2 := by
  have hw := width_ge k
  have h1 : clusterTime L (k+1) = 4.1 + ((4.1+4*L)/2)*(width k*(width k+1)) := by
    unfold clusterTime width
    push_cast
    ring
  have h2 : clusterTime L (k+2) = 4.1 + ((4.1+4*L)/2)*((width k+1)*(width k+2)) := by
    unfold clusterTime width
    push_cast
    ring
  rw [h1,h2]
  have hn : 0 ≤ (4.1+4*L)/2 := by linarith
  have hw' := one_le_pow₀ hw (n := 2)
  constructor
  · have hh : width k ^ 2 ≤ (4.1+4*L)/2 * (width k*(width k+1)) :=
      le_trans (by nlinarith only [hw]) (le_mul_of_one_le_left (by have := width_pos k; positivity) (by linarith))
    linarith
  · have ht : (width k+1)*(width k+2) ≤ 6*width k ^ 2 := by nlinarith only [hw]
    linarith only [hw',mul_le_mul_of_nonneg_left ht hn,mul_le_mul_of_nonneg_right hL (sq_nonneg (width k))]

theorem cluster_window {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (k₀ : ℕ) :
    ∀ᶠ K : ℕ in atTop, ∃ k ≥ k₀, m (firstLayer (k+1)) ≤ (K:ℝ) ∧
      (K:ℝ) < m (firstLayer (k+2)) ∧ width k ^ 2 ≤ logStep K ∧
      logStep K ≤ (20*L)*width k ^ 2 := by
  have hg : Tendsto (fun i => m (firstLayer (i+1))) atTop atTop := by
    apply tendsto_atTop_mono (f := fun i : ℕ => (i:ℝ)) _ tendsto_natCast_atTop_atTop
    intro i
    rw [cluster_time_eq hp]
    have h := (cluster_time_bounds hL i).1
    have he := Real.add_one_le_exp (clusterTime L (i+1))
    unfold width at h
    nlinarith
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (m (firstLayer (k₀+1))))] with K hK
  have ht : ∃ n : ℕ, (K:ℝ) < m (firstLayer (k₀+n+1)) := by
    obtain ⟨i,hi,h⟩ := ((eventually_ge_atTop k₀).and (hg.eventually (eventually_gt_atTop (K:ℝ)))).exists
    exact ⟨i-k₀,by rw [Nat.add_sub_of_le hi]; exact h⟩
  classical
  obtain ⟨n,hn⟩ : ∃ n, Nat.find ht = n+1 := Nat.exists_eq_succ_of_ne_zero (by
    intro h
    have e := Nat.find_spec ht
    rw [h,add_zero] at e
    exact (not_lt_of_ge hK) e)
  let k := k₀+n
  have h1 : m (firstLayer (k+1)) ≤ (K:ℝ) := le_of_not_gt
    (Nat.find_min ht (show n < Nat.find ht by omega))
  have h2 : (K:ℝ) < m (firstLayer (k+2)) := by
    have e := Nat.find_spec ht
    rw [hn] at e
    exact e
  refine ⟨k,Nat.le_add_right _ _,h1,h2,?_,?_⟩
  · rw [cluster_time_eq hp] at h1
    exact (cluster_time_bounds hL k).1.trans
      ((Real.le_log_iff_exp_le (by positivity : 0 < (K:ℝ)+1)).mpr (by linarith))
  · rw [cluster_time_eq hp] at h2
    apply le_trans _ (cluster_time_bounds hL k).2
    unfold logStep
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [Real.exp_add]
    have hlow : 1 ≤ Real.exp (clusterTime L (k+2)) := by
      rw [← cluster_time_eq hp]
      exact one_le_two.trans (all_scales hp (by linarith) _)
    nlinarith only [h2,hlow,mul_le_mul_of_nonneg_left Real.exp_one_gt_d9.le
      (Real.exp_pos (clusterTime L (k+2))).le]

end KacChapterSeven
