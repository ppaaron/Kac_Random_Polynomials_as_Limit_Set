import KacChapterSeven.GroupRuleSum

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def nearbyDepth (r : ℕ) := ⌈100 * Real.log r⌉₊

def highRate (r : ℕ) := Real.exp (-(0.00000001*r*Real.log r))

def referenceDepth (M r : ℕ) := M+groupPad M+r

def referenceRate (M r : ℕ) := Real.exp (-1000000*((groupPad M:ℝ)+r)^2)

theorem half_geometric (r : ℕ) : Real.exp (-(r:ℝ)) ≤ (1/2:ℝ)^r := by
  rw [show -(r:ℝ) = (r:ℝ)*(-1) by ring,Real.exp_nat_mul,Real.exp_neg]
  exact pow_le_pow_left₀ (by positivity) (by
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith [Real.exp_one_gt_d9]) _

theorem sum_geometric_budget (S : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ r ∈ S, f r ≤ 2*Real.exp (-(r:ℝ))) : (∑ r ∈ S, f r) ≤ 4 := by
  have hS : S ⊆ Finset.range (S.sup id+1) := fun i hi =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  refine (Finset.sum_le_sum h).trans ?_
  rw [←Finset.mul_sum]
  have h₁ := Finset.sum_le_sum (s:=S) (fun r _ => half_geometric r)
  have h₂ := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun r => (1/2:ℝ)^r) hS
    (fun _ _ _ => by positivity)
  rw [geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)] at h₂
  rw [le_div_iff_of_neg (by norm_num : (1:ℝ)/2-1 < 0)] at h₂
  dsimp only at h₂
  linarith [show (0:ℝ) ≤ (1/2:ℝ)^(S.sup id+1) by positivity]

theorem windowPrice_upper {M : ℕ} (d : ℕ → ℕ) (r : ℕ) :
    windowPrice M d Nat.cast r ≤ (4*d r/(M:ℝ)+1)*r := by
  unfold windowPrice
  push_cast
  exact mul_le_mul_of_nonneg_right (add_le_add_left
    (by simpa using Nat.cast_div_le (α:=ℝ) (m:=4*d r) (n:=M)) _) (Nat.cast_nonneg _)

theorem highRate_budget {M r : ℕ} (hm : 10^16 ≤ M) (hr : 10^12 ≤ Real.log r) :
    2*highRate r*Real.exp (384*windowPrice M nearbyDepth Nat.cast r) ≤
      2*Real.exp (-(r:ℝ)) := by
  have hm' : (10:ℝ)^16 ≤ M := by exact_mod_cast hm
  have hd : (nearbyDepth r:ℝ) ≤ 101*Real.log r := by
    unfold nearbyDepth
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 100*Real.log r)]
  have hc : 384*(4*nearbyDepth r/(M:ℝ)+1) ≤ 0.00000001*Real.log r-1 := by
    have hh : 4*nearbyDepth r/(M:ℝ) ≤ 0.000000000001*Real.log r := by
      rw [div_le_iff₀ (by linarith : (0:ℝ) < M)]
      linarith only [hd,hr,mul_le_mul_of_nonneg_left hm' (Real.log_natCast_nonneg r)]
    linarith
  rw [highRate,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) r),
    windowPrice_upper (M:=M) nearbyDepth r]

end KacChapterSeven
