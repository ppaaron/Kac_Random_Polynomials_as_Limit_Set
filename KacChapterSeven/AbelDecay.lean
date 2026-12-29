import KacChapterSeven.KernelVariation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def renorm (w a : ℝ) (j : ℕ) := (j:ℝ)/w/a

variable {w a A B : ℝ} {n : ℕ}

theorem lattice_mass (hw : 1 ≤ w) (ha : 1 ≤ a) (n : ℕ) :
    SparseMass (Finset.range n) (fun j => renorm w a j / 2) (3*w*a) := by
  have hw' := zero_lt_one.trans_le hw
  have ha' := zero_lt_one.trans_le ha
  refine ⟨by positivity,fun j _ => by unfold renorm; positivity,?_⟩
  intro t ht
  have hs : (Finset.range n).filter (fun j => renorm w a j/2 ≤ t) ⊆
      Finset.range (⌊t*2*a*w⌋₊+1) := by
    intro j hj
    have hh := (Finset.mem_filter.mp hj).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor
      ((div_le_iff₀ hw').mp ((div_le_iff₀ ha').mp ((div_le_iff₀ (by norm_num :
        (0:ℝ)<2)).mp hh)))))
  refine (Nat.cast_le.mpr (Finset.card_le_card hs)).trans ?_
  rw [Finset.card_range,Nat.cast_add,Nat.cast_one]
  have hv := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t) (mul_nonneg hw'.le ha'.le)
  linarith only [hv,one_le_mul_of_one_le_of_one_le hw ha,
    Nat.floor_le (by positivity : 0 ≤ t*2*a*w),show 0 ≤ t*w*a by positivity]

theorem abel_decay (hw : 1 ≤ w) (ha : 1 ≤ a) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f g : Path} (hg : ∀ j ≤ n, |∑ l ∈ Finset.range (j+1), g l| ≤ A*Real.exp (renorm w a j))
    (hf : |f n| ≤ B*Real.exp (-2*renorm w a n))
    (hd : ∀ j < n, |f (j+1)-f j| ≤ B*Real.exp (-2*renorm w a j)/w) :
    |∑ j ∈ Finset.range (n+1), f j*g j| ≤ A*B*(1+18*a) := by
  have hw' := zero_lt_one.trans_le hw
  have ha' := zero_lt_one.trans_le ha
  have he := Finset.sum_range_by_parts f g (n+1)
  simp only [smul_eq_mul,Nat.add_sub_cancel] at he
  rw [he,mul_add,mul_one]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    refine (mul_le_mul hf (hg n le_rfl) (abs_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,←Real.exp_add,mul_comm A B]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (by linarith only [show 0 ≤ renorm w a n by unfold renorm; positivity]))
  have h := (lattice_mass hw ha n).bound (show 0 ≤ A*B/w by positivity)
    (f:=fun j => (f (j+1)-f j)*∑ l ∈ Finset.range (j+1), g l)
  refine (h ?_).trans_eq (by field_simp; ring)
  intro j hj
  have hu := Finset.mem_range.mp hj
  rw [abs_mul]
  refine (mul_le_mul (hd j hu) (hg j hu.le) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div,mul_mul_mul_comm B,←Real.exp_add,
    show -2*renorm w a j+renorm w a j = -2*(renorm w a j/2) by ring]
  ring

end KacChapterSeven
