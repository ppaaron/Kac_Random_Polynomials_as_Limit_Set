import KacChapterSeven.RetainedPositions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def markValue (L z : ℝ) (c l : ℝ → ℝ) (x : ℝ) := c x * Real.exp (L*(l x-z*x))

def weightedMark {ι : Type} (D : Finset ι) (p : ι → ℝ) (U : Finset ℝ) (q : ℝ → ℝ)
    (L z : ℝ) (c l : ℝ → ℝ) (x : ℝ) :=
  groupWeight U q x * (groupWeight D p x * markValue L z c l x)

structure MarkBounds {ι : Type} (D : Finset ι) (p : ι → ℝ) (S E : Finset ℝ) (c l : ℝ → ℝ)
    (L X H δ : ℝ) (s : ℕ) : Prop where
  large : 100 ≤ L*δ
  delta : 0 < δ
  small : δ ≤ 1
  space : SpacingBudget S X H
  loss : H ≤ L*δ/100
  amps : ∀ x ∈ S, 1/2 ≤ |c x| ∧ |c x| ≤ 3
  count : (S.card:ℝ) ≤ Real.exp (L*δ/100)
  cost : (1+X)^s ≤ Real.exp (L*δ/100)
  before : ∀ i ∈ D, 0 ≤ p i
  after : ∀ x ∈ S, x ∉ E → Real.exp (-(L*δ/8)) ≤ |groupWeight D p x|
  capacity : D.card + (groupRetained S E l δ).card ≤ s

variable {ι : Type} {D : Finset ι} {p : ι → ℝ} {S E U : Finset ℝ}
  {c l q : ℝ → ℝ} {L X H δ σ z : ℝ} {s : ℕ}

def filteredAmp {ι : Type} (D : Finset ι) (p : ι → ℝ) (c : ℝ → ℝ) (x : ℝ) :=
  groupWeight D p x * c x

theorem MarkBounds.positive (h : MarkBounds D p S E c l L X H δ s) : 0 < L :=
  pos_of_mul_pos_left (by linarith only [h.large]) h.delta.le

theorem MarkBounds.top (h : MarkBounds D p S E c l L X H δ s)
    (ha : Aligned (groupRetained S E l δ) U q (filteredAmp D p c) σ)
    {x : ℝ} (hx : x ∈ S) (z : ℝ) :
    |weightedMark D p U q L z c l x| ≤ Real.exp (L*δ/20 + L*(l x-z*x)) := by
  have hv := h.space.2.2.1 x hx
  have hu : ∀ i ∈ U, 0 ≤ q i := fun i hi =>
    (ha.2.1 i hi).nonneg (h.space.2.2.1 i (retained_sub _ _ _ _ (ha.1 hi))).1
  have he := weight_upper hu hv
  have hd := weight_upper h.before hv
  have hc : (1+X)^U.card*(1+X)^D.card ≤ Real.exp (L*δ/100) := by
    rw [←pow_add,add_comm U.card]
    exact (pow_le_pow_right₀ (by linarith [h.space.1] : 1 ≤ 1+X)
      ((Nat.add_le_add_left (Finset.card_le_card ha.1) _).trans h.capacity)).trans h.cost
  have hb := (mul_le_mul he hd (abs_nonneg _) (by have := h.space.1; positivity)).trans hc
  have hf : |c x| ≤ Real.exp (L*δ/20 - L*δ/100) := (h.amps x hx).2.trans (by
    linarith only [h.large,Real.add_one_le_exp (L*δ/20-L*δ/100)])
  unfold weightedMark markValue
  rw [←mul_assoc,←mul_assoc,abs_mul,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul hb hf (abs_nonneg _) (Real.exp_pos _).le)
    (Real.exp_pos _).le).trans_eq (by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring)

theorem MarkBounds.bottom (h : MarkBounds D p S E c l L X H δ s)
    (ha : Aligned (groupRetained S E l δ) U q (filteredAmp D p c) σ)
    {x : ℝ} (hx : x ∈ groupRetained S E l δ) (he : x ∉ E) (z : ℝ) :
    Real.exp (-(L*δ/4) + L*(l x-z*x)) ≤ |weightedMark D p U q L z c l x| := by
  have hs := retained_sub _ _ _ _ hx
  have hu := aligned_retention h.space (retained_sub _ _ _ _) ha.1 ha.2.1 hx
  have hd := h.after _ hs he
  have hc : Real.exp (-(L*δ/10)) ≤ |c x| := by
    rw [Real.exp_neg,←one_div]
    refine le_trans ?_ (h.amps x hs).1
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [h.large,Real.add_one_le_exp (L*δ/10)])
  unfold weightedMark markValue
  rw [←mul_assoc,←mul_assoc,abs_mul,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul
    (mul_le_mul hu hd (Real.exp_pos _).le (abs_nonneg _)) hc (Real.exp_pos _).le
      (by positivity)) (Real.exp_pos _).le)
  rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
  linarith only [h.loss,h.large]

end KacChapterSeven
