import KacChapterSeven.GrowingDisk

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def logStep (K : ℕ) := Real.log ((K:ℝ)+1)

def stripWidth (K : ℕ) (c : ℝ) := c * logStep K / K

def stripCount (ξ : Path) (n : ℕ) (s : ℝ) : ℝ :=
  realRootCount (kacPolynomial ξ n) (Icc (1-s) 1)

/-- A lower bound on just one real evaluation relative to the partial sums. -/
def EndpointValue (ξ : Path) (n : ℕ) (s A : ℝ) : Prop :=
  ξ 0 ≠ 0 ∧ ∃ H > 0, (∀ i ≤ n+1, |∑ j ∈ Finset.range i, ξ j| ≤ H) ∧
    H ≤ Real.exp A * |kacEval ξ n (1-s)|

theorem root_loss_log {A H : ℝ} (hH : 0 < H) (k : ℕ)
    (hk : H ≤ Real.exp A * H * (1/2 : ℝ)^k) :
    (k:ℝ) * Real.log 2 ≤ A := by
  have ht : (2:ℝ)^k ≤ Real.exp A := by
    rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm (Real.exp A)] at hk
    exact le_of_mul_le_mul_left hk hH
  rw [← Real.log_pow]
  exact (Real.log_le_iff_le_exp (by positivity)).mpr ht

theorem terminal_strip {ξ : Path} {n : ℕ} {s A : ℝ} (h : EndpointValue ξ n s A)
    (hs : 0 < s) (hu : s ≤ 1) :
    stripCount ξ n s * Real.log 2 ≤ A + 4*n*s := by
  obtain ⟨hξ,H,hH,hp,he⟩ := h
  let k := realRootCount (kacPolynomial ξ n) (Icc (1-s) 1)
  have hk := endpoint_value_bound hH.le hs hu hξ hp
    (realRootCount_eq_ncard_kacEval_of_ne_zero (kacPolynomial_ne_zero_of_constant hξ n) (Icc (1-s) 1)).le
  apply root_loss_log hH k
  apply (he.trans (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)).trans_eq
  rw [Real.exp_add]
  ring

theorem advance_strip {ξ : Path} {n : ℕ} {s A : ℝ} (h : EndpointValue ξ n s A)
    (hs : 0 < s) (hu : s ≤ 1) :
    stripCount ξ n s * Real.log 2 ≤ A + 3 + stripCount ξ n (3/4*s) * Real.log 2 := by
  obtain ⟨hξ,H,hH,hp,he⟩ := h
  let I := Icc (1-s) (1-s+s/4)
  let k := realRootCount (kacPolynomial ξ n) I
  have hk := kacEval_small_of_endpoint_box_roots hs hu hH.le hξ hp
    (realRootCount_eq_ncard_kacEval_of_ne_zero (kacPolynomial_ne_zero_of_constant hξ n) I).le
    (show 1-s ∈ I from ⟨le_rfl,by linarith⟩)
  have hc : (4:ℝ)*Real.exp 1 ≤ Real.exp 3 := by
    rw [show (3:ℝ)=1+1+1 by norm_num, Real.exp_add,Real.exp_add]
    exact mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_one_gt_d9]) (Real.exp_pos _).le
  have ht : (k:ℝ)*Real.log 2 ≤ A + 3 := by
    apply root_loss_log hH k
    apply (he.trans (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)).trans
    rw [Real.exp_add,mul_assoc (Real.exp A),mul_assoc (Real.exp A)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc hH.le) (by positivity)) (Real.exp_pos _).le
  have hsub : Icc (1-s) 1 ⊆ I ∪ Icc (1-3/4*s) 1 := by
    intro x hx
    rcases le_total x (1-s+s/4) with h|h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨by linarith,hx.2⟩
  have hsum : stripCount ξ n s ≤ (k:ℝ) + stripCount ξ n (3/4*s) := by
    unfold stripCount
    exact_mod_cast (realRootCount_mono (kacPolynomial ξ n) hsub).trans (realRootCount_union_le _ _ _)
  exact (mul_le_mul_of_nonneg_right hsum (by linarith [Real.log_two_gt_d9] : 0 ≤ Real.log 2)).trans
    (by rw [add_mul]; exact add_le_add_left ht _)

end KacChapterSeven
