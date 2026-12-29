import KacChapterSeven.ThresholdRates

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem referenceRate_budget {M : ℕ} (hm : 0 < M) (r : ℕ) :
    2*referenceRate M r*Real.exp (384*windowPrice M (referenceDepth M) Nat.cast r) ≤
      2*Real.exp (-(r:ℝ)) := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have he : 4*referenceDepth M r/(M:ℝ) ≤ 4*(1+(groupPad M:ℝ)+r) := by
    rw [div_le_iff₀ (by linarith : (0:ℝ) < M)]
    unfold referenceDepth
    push_cast
    linarith [mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α:=ℝ) (groupPad M)),
      mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α:=ℝ) r)]
  have hr : (r:ℝ) ≤ r^2 := by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) r
  rw [referenceRate,mul_assoc,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) r),
    windowPrice_upper (M:=M) (referenceDepth M) r,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) r) (Nat.cast_nonneg (α:=ℝ) (groupPad M))]

theorem count_budget {L : ℝ} (hL : 30 ≤ L) {M : ℕ} (hM : 10^16 ≤ M) :
    ∀ᶠ n : ℕ in atTop, (groupTops L M n).card * (4:ℝ) ≤ groupBudget L n := by
  filter_upwards [groupTops_budget hL M] with n h
  have hm : (1000:ℝ) ≤ M := by exact_mod_cast (show 1000 ≤ M by omega)
  unfold groupBudget
  linarith only [h,mul_le_mul_of_nonneg_right hm
    (Nat.cast_nonneg (α:=ℝ) (groupTops L M n).card),
    Nat.cast_nonneg (α:=ℝ) (groupTops L M n).card]

def WindowFamily (m : Path) (R : Measure GapArray) (G K : Finset ℕ)
    (d : ℕ → ℕ) (p : ℕ → ℝ) (E : ℕ × ℕ → Set GapWorld) :=
  ∀ i ∈ G, ∀ r ∈ K, BadWindow m R (i-d r) (i+d r+1) (E (i,r)) (p r)

theorem window_family_cost {m : Path} {R : Measure GapArray} [IsProbabilityMeasure R]
    {L : ℝ} {M n : ℕ} {K : Finset ℕ} {d : ℕ → ℕ} {p : ℕ → ℝ} {E : ℕ × ℕ → Set GapWorld}
    (h : WindowFamily m R (groupTops L M n) K d p E) (hm : ∀ i, 2 ≤ m i)
    (hM : 0 < M) (hg : (groupTops L M n).card * (4:ℝ) ≤ groupBudget L n)
    (hp : ∀ i ∈ K, 0 ≤ p i) (hd : ∀ i ∈ K, ∀ j ∈ K, i ≤ j → d i ≤ d j)
    (hb : ∀ r ∈ K, 2*p r*Real.exp (384*windowPrice M d Nat.cast r) ≤
      2*Real.exp (-(r:ℝ))) :
    ∃ Y, ExponentialCost (R.prod (tableLaw m)) Y 384 (groupBudget L n) ∧
      ControlsThresholds (groupTops L M n) K Nat.cast E Y := by
  obtain ⟨Y,hy,hc⟩ := joint_threshold_cost (R:=R) (E:=E) (d:=d) (w:=Nat.cast) hm
    (by norm_num : (0:ℝ) < 384) hM (group_separated hM) hp (fun _ _ => Nat.cast_nonneg _)
    (fun _ hi _ hj ht => hd _ hi _ hj (Nat.cast_le.mp ht))
    (fun ⟨i,r⟩ h' => h i (Finset.mem_product.mp h').1 r (Finset.mem_product.mp h').2)
  exact ⟨Y,hy.enlarge ((mul_le_mul_of_nonneg_left (sum_geometric_budget K _ hb)
    (Nat.cast_nonneg _)).trans hg),hc⟩

end KacChapterSeven
