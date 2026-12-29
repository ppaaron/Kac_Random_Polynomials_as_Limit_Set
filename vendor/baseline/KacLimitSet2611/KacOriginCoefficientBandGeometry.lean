import KacLimitSet2611.KacOriginVariableWindowSelection
import KacLimitSet2611.KacOriginPrefixCutoff

/-! Round coefficient interval endpoints in the same direction, so
ordered disjoint real windows give ordered disjoint integer prefix blocks. -/
open Set Finset

namespace KacLimitSet2611

noncomputable def originBandLowerIndex (a g : ℝ) (r : ℕ) (h : ℝ) : ℕ :=
  ⌈a*g^r*h⌉₊

theorem originCoefficientWindow_lower_mem {a g h : ℝ} (_ha : 0 < a)
    (ha₁ : a < 16) (hg : 0 < g) (hh : 0 < h) (r : ℕ) :
    a*g^r*h∈originCoefficientWindow a 16 g r h := by
  refine ⟨le_rfl,?_⟩
  refine (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ha₁ (pow_pos hg r)) hh).trans_le ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [Nat.cast_nonneg (α:=ℝ) r]

theorem originCoefficientWindow_disjoint_order {a g h k : ℝ} (ha : 0 < a)
    (ha₁ : a < 16) (hg : 0 < g) (_hh : 0 < h) (hk : 0 < k) {r s : ℕ}
    (hD : Disjoint (originCoefficientWindow a 16 g r h) (originCoefficientWindow a 16 g s k))
    (hL : a*g^r*h≤a*g^s*k) :
    16*g^r*(h+(r:ℝ)+1)≤a*g^s*k := by
  by_contra! hf
  rw [Set.disjoint_left] at hD
  exact hD (show a*g^s*k∈originCoefficientWindow a 16 g r h from ⟨hL,hf⟩)
    (originCoefficientWindow_lower_mem ha ha₁ hg hk s)

theorem originBand_lower_le_upper {a g h : ℝ} (ha : a < 16)
    (hg : 0 < g) (hh : 0 < h) (r : ℕ) :
    originBandLowerIndex a g r h ≤ originBandUpperIndex g r h := by
  apply Nat.ceil_mono
  have h := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right ha (pow_pos hg r)) hh
  refine h.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith only [Nat.cast_nonneg (α:=ℝ) r]

theorem kacOriginJetSupport_subset_coefficientBand {a b g h : ℝ}
    (hg : 0 < g) (hh : 0 < h) (hb : b≤16) (r : ℕ) :
    kacOriginJetSupport (originBandParameter g r) a b h ⊆
      Finset.Ico (originBandLowerIndex a g r h) (originBandUpperIndex g r h) := by
  intro i hi
  have ht := originBandParameter_pos hg r
  have hG : 0 < g^r := pow_pos hg r
  have hx := (mem_kacOriginJetSupport ht i).mp hi
  have h₁ : a*g^r*h≤(i:ℝ) := by
    have h := (le_div_iff₀ hG).mp (show a*h≤(i:ℝ)/g^r by
      simpa only [originBandParameter,div_eq_mul_inv,mul_comm (g^r)⁻¹] using hx.1)
    simpa only [mul_right_comm] using h
  have h₂ : (i:ℝ)<b*g^r*h := by
    have h := (div_lt_iff₀ hG).mp (show (i:ℝ)/g^r<b*h by
      simpa only [originBandParameter,div_eq_mul_inv,mul_comm (g^r)⁻¹] using hx.2)
    simpa only [mul_right_comm] using h
  have h₃ : b*g^r*h≤16*g^r*(h+(r:ℝ)+1) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hG.le) hh.le).trans ?_
    have h := Nat.cast_nonneg (α:=ℝ) r
    exact mul_le_mul_of_nonneg_left (by linarith only [h]) (by positivity)
  exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr h₁,Nat.lt_ceil.mpr (h₂.trans_le h₃)⟩

end KacLimitSet2611

