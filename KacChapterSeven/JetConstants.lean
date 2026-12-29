import KacChapterSeven.RowOffsets

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def jetFraction : ℝ := 1/10^6
def removalFraction : ℝ := 1/10^8

theorem layer_jet_base : 1 ≤ 16*Real.exp 1*(1/4:ℝ)/jetFraction := by
  unfold jetFraction
  linarith [Real.exp_one_gt_d9]

theorem layer_jet_exponent : jetFraction*Real.log (16*Real.exp 1*(1/4:ℝ)/jetFraction)+
    9*jetFraction^2/(1/8:ℝ)+(Real.log (1+4*(1/4:ℝ))+1)*removalFraction ≤ (1/256:ℝ)/2 := by
  have h₀ : Real.log (1+4*(1/4:ℝ)) ≤ 2 := (Real.log_le_self (by norm_num)).trans (by norm_num)
  have h₁ : Real.log (16*Real.exp 1*(1/4:ℝ)/jetFraction) ≤ 24 := by
    unfold jetFraction
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    rw [show (24:ℝ) = ↑(24:ℕ)*1 by norm_num,Real.exp_nat_mul]
    apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (by linarith [Real.exp_one_gt_d9]) 24)
    linarith [Real.exp_one_lt_d9]
  unfold jetFraction removalFraction at *
  linarith only [h₀,h₁]

theorem layer_jet_loss : (Real.log (1+4*(1/4:ℝ))+1)*removalFraction+
    25*removalFraction^2/(1/8:ℝ) ≤ 1/8 := by
  unfold removalFraction
  linarith only [Real.log_le_self (by norm_num : (0:ℝ) ≤ 1+4*(1/4:ℝ))]

def jetOrder (h : ℕ) (j : Fin ⌊jetFraction*h⌋₊) := ⌈1/8*(h:ℝ)⌉₊+j.val

def jetSupport (t : ℝ) (h : ℕ) := kacOriginJetSupport t (1/32) (1/4) (h:ℝ)

def filterAffordable (E : Finset ℕ) (h : ℕ) :=
  (E.card:ℝ)*Real.log (Real.exp 1+h) ≤ removalFraction*h

theorem jet_kernel {t : ℝ} {h : ℕ} {E : Finset ℕ}
    (ht : 0 < t) (ht' : t ≤ 1/8) (hh : (10:ℝ)^9 ≤ h)
    (he : filterAffordable E h) (j : Fin ⌊jetFraction*h⌋₊) :
    LayerKernel E (jetSupport t h) t h (jetOrder h j) := by
  have h₁ : 1 ≤ Real.log (Real.exp 1+h) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  have hcard : E.card ≤ h := by
    have h₂ := (le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) E.card) h₁).trans he
    unfold removalFraction at h₂
    exact_mod_cast (show (E.card:ℝ) ≤ h by linarith)
  have hh' : 8 ≤ h := by exact_mod_cast (show (8:ℝ) ≤ h by linarith)
  obtain ⟨hR,hℓ,hs,hq,hd,hv,hc,hb⟩ := admissible_selected_derivative_normalization
    ht ht' (by norm_num : (0:ℝ)<1/8) (by norm_num : (1:ℝ)/32 ≤ 1/8)
    (by norm_num [jetFraction] : 0 < jetFraction) (by norm_num [removalFraction] : 0 < removalFraction)
    (by norm_num [jetFraction,removalFraction]) (by norm_num [jetFraction] : 8*jetFraction ≤ 1/4-1/8)
    (by norm_num [jetFraction]) layer_jet_loss hh' (by unfold jetFraction; linarith)
    (by unfold removalFraction; linarith) E he j
  exact ⟨ht,ht',hcard,hq,hd,hv,_,_,hR,hℓ,hs,hc,hb⟩

end KacChapterSeven
