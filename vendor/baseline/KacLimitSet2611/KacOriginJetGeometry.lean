import KacLimitSet2611.KacLogJetLattice
import Mathlib

/-! Integral support and interlaced nodes for the logarithmic jets near
the origin of the reciprocal Kac polynomial. -/
open Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def kacOriginJetSupport (t a b h : ℝ) : Finset ℕ :=
  Ico ⌈a*h/t⌉₊ ⌈b*h/t⌉₊

theorem mem_kacOriginJetSupport {t a b h : ℝ} (ht : 0 < t) (i : ℕ) :
    i ∈ kacOriginJetSupport t a b h ↔ a*h ≤ t*(i:ℝ) ∧ t*(i:ℝ) < b*h := by
  rw [kacOriginJetSupport,Finset.mem_Ico,Nat.ceil_le,Nat.lt_ceil]
  rw [div_le_iff₀ ht,lt_div_iff₀ ht,mul_comm (i:ℝ) t]

theorem card_kacOriginJetSupport_le {t a b h : ℝ}
    (ht : 0 < t) (hb : 0 ≤ b*h) :
    ((kacOriginJetSupport t a b h).card:ℝ) ≤ b*h/t+1 := by
  rw [kacOriginJetSupport,Nat.card_Ico]
  refine (Nat.cast_le.mpr (Nat.sub_le _ _)).trans ?_
  exact (Nat.ceil_lt_add_one (div_nonneg hb ht.le)).le

theorem kacOriginJet_lattice_scales {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1/8) :
    let s := ⌊t⁻¹⌋₊
    let m := s/2
    (0 < m ∧ 2*m ≤ s) ∧
    (1/2 ≤ t*(s:ℝ) ∧ t*(s:ℝ) ≤ 1) ∧
    1/4 ≤ t*(m:ℝ) := by
  dsimp only
  let s := ⌊t⁻¹⌋₊
  let m := s/2
  have hi := Nat.floor_le (inv_nonneg.mpr ht.le)
  have hlt := Nat.lt_floor_add_one (t⁻¹)
  have h₀ := mul_le_mul_of_nonneg_left hi ht.le
  have h₁ := mul_lt_mul_of_pos_left hlt ht
  rw [mul_inv_cancel₀ ht.ne'] at h₀ h₁
  change t*(s:ℝ) ≤ 1 at h₀
  change 1 < t*((s:ℝ)+1) at h₁
  have hm₀ : 2*m ≤ s := by dsimp [m]; omega
  have hm₁ : s≤2*m+1 := by dsimp [m]; omega
  have hmul := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr hm₁) ht.le
  push_cast at hmul
  change t*(s:ℝ) ≤ t*(2*(m:ℝ)+1) at hmul
  have hM : 1/4 ≤ t*(m:ℝ) := by nlinarith only [h₁,hmul,ht₁]
  have hm : 0 < m := by
    by_contra! h
    have hh : m=0 := by omega
    rw [hh,Nat.cast_zero,mul_zero] at hM
    norm_num at hM
  exact ⟨⟨hm,hm₀⟩,⟨by nlinarith only [h₁,ht₁],h₀⟩,hM⟩

theorem kacOriginJet_lattice_node {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1)
    {q s k d : ℕ} (hstep : t*(s:ℝ) ≤ 1) (hk : k ≤ s)
    (r : Fin k) (j : Fin d) :
    let n := kacLogJetLatticeIndex ⌈(q:ℝ)/t⌉₊ s (r,j)
    t*(n:ℝ) = t*((⌈(q:ℝ)/t⌉₊:ℕ):ℝ)+t*(r.val:ℝ)+(t*(s:ℝ))*(j.val:ℝ) ∧
    (q:ℝ) ≤ t*(n:ℝ) ∧ t*(n:ℝ) ≤ (q:ℝ)+(d:ℝ)+1 := by
  dsimp only
  let B := ⌈(q:ℝ)/t⌉₊
  have hB₁ : (q:ℝ)≤ t*(B:ℝ) := by
    have h := (div_le_iff₀ ht).mp (Nat.le_ceil ((q:ℝ)/t))
    rwa [mul_comm] at h
  have hB₂ : t*(B:ℝ) ≤ (q:ℝ)+t := by
    have h := mul_le_mul_of_nonneg_left
      (Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg q) ht.le)).le ht.le
    rw [mul_add,mul_one,mul_div_cancel₀ _ ht.ne'] at h
    exact h
  have hr : t*(r.val:ℝ) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (r.isLt.le.trans hk)) ht.le).trans hstep
  have hj : (t*(s:ℝ))*(j.val:ℝ) ≤ (j.val:ℝ) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hstep (Nat.cast_nonneg j.val)
  have hjd : (j.val:ℝ)+1≤(d:ℝ) := by exact_mod_cast j.isLt
  have he : t*((kacLogJetLatticeIndex B s (r,j)):ℝ) =
      t*(B:ℝ)+t*(r.val:ℝ)+(t*(s:ℝ))*(j.val:ℝ) := by
    simp only [kacLogJetLatticeIndex,Nat.cast_add,Nat.cast_mul]
    ring
  rw [he]
  refine ⟨rfl,?_,?_⟩
  · have h₁ : 0 ≤ t*(r.val:ℝ) := by positivity
    have h₂ : 0 ≤ t*(s:ℝ)*(j.val:ℝ) := by positivity
    linarith only [hB₁,h₁,h₂]
  · linarith only [hB₂,hr,hj,hjd,ht₁]

end KacLimitSet2611

