import Mathlib

set_option autoImplicit false

/-! Overlapping coefficient windows are charged to their largest height.
The smaller scales lie in a bounded index range, and the larger scales
carry a summable geometric weight. -/
open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem sum_le_geometric_bounded_overlap_charge_reference
    (S : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ i,0 < w i)
    {A B g : ℝ} (hA : 0 < A) (hg : 1 < g)
    (J : ℕ) (hJ : B ≤ A*g^J) (r : ℕ) (W : ℝ) (hW : 0 < W)
    (hsmall : ∀ i∈S,w i≤W)
    (hleft : ∀ i∈S,i≤r → A*g^r*W < B*g^i*W)
    (hright : ∀ i∈S,A*g^i*w i < B*g^r*W) :
    (∑ i∈S,w i) ≤ ((2*(J:ℝ)+1)+(1-g⁻¹)⁻¹)*W := by
  let U := S.filter (fun i => i≤r+J)
  let V := S.filter (fun i => ¬ i≤r+J)
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hU : U⊆Finset.Icc (r-J) (r+J) := by
    intro i hi
    have hi₀ := (Finset.mem_filter.mp hi).1
    have hi₁ := (Finset.mem_filter.mp hi).2
    by_cases hi₂ : i≤r
    swap
    · exact Finset.mem_Icc.mpr ⟨by omega,hi₁⟩
    have hPow : A*g^r < B*g^i := (mul_lt_mul_iff_of_pos_right (hW)).mp (hleft i hi₀ hi₂)
    have h₂ : B*g^i ≤ A*g^(J+i) := by
      rw [pow_add,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hJ (by positivity)
    have hR : r≤J+i := by
      by_contra! h
      have hp := pow_le_pow_right₀ hg.le h.le
      exact (not_le_of_gt (hPow.trans_le h₂)) (mul_le_mul_of_nonneg_left hp hA.le)
    exact Finset.mem_Icc.mpr ⟨by omega,hi₁⟩
  have hU' : (U.card:ℝ)≤2*(J:ℝ)+1 := by
    have hc := Finset.card_le_card hU
    rw [Nat.card_Icc] at hc
    have hh : U.card≤2*J+1 := by omega
    exact_mod_cast hh
  have hU'' : (∑ i∈U,w i)≤(2*(J:ℝ)+1)*W := by
    calc
      _ ≤ ∑ _i∈U,W := Finset.sum_le_sum (fun i hi => hsmall i (Finset.mem_filter.mp hi).1)
      _ = (U.card:ℝ)*W := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hU' (hW).le
  have hVr (i : ℕ) (hi : i∈V) : r+J < i := lt_of_not_ge (Finset.mem_filter.mp hi).2
  have hV (i : ℕ) (hi : i∈V) : w i ≤ W*(g⁻¹)^(i-(r+J)) := by
    have h : A*g^i*w i ≤ (A*g^J)*g^r*W :=
      (hright i (Finset.mem_filter.mp hi).1).le.trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ (by positivity)) (hW).le)
    have hEq : g^i=g^(r+J)*g^(i-(r+J)) := by rw [←pow_add,Nat.add_sub_of_le (hVr i hi).le]
    rw [hEq,pow_add] at h
    have h₁ : (A*g^(i-(r+J)))*w i ≤ A*W := by
      apply (mul_le_mul_iff_of_pos_left (mul_pos (pow_pos hg₀ r) (pow_pos hg₀ J))).mp
      convert h using 1 <;> ring
    calc
      _ ≤ (A*W)/(A*g^(i-(r+J))) :=
        (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using h₁)
      _ = _ := by rw [inv_pow]; field_simp [hA.ne',hg₀.ne']
  let TailIndices := V.image (fun i => i-(r+J))
  have hsumV : (∑ i∈V,(g⁻¹)^(i-(r+J)))≤(1-g⁻¹)⁻¹ := by
    have h : (∑ i∈TailIndices,(g⁻¹)^i) = ∑ i∈V,(g⁻¹)^(i-(r+J)) := by
      unfold TailIndices
      apply Finset.sum_image
      intro i hi j hj he
      change i-(r+J)=j-(r+J) at he
      have h_i := hVr i hi
      have h_j := hVr j hj
      omega
    rw [←h]
    have hInv : g⁻¹<1 := (inv_lt_one₀ hg₀).mpr hg
    have h0 : 0≤g⁻¹ := inv_nonneg.mpr hg₀.le
    rw [←tsum_geometric_of_lt_one h0 hInv]
    exact (summable_geometric_of_lt_one h0 hInv).sum_le_tsum _ (fun _ _ => by positivity)
  have hV' : (∑ i∈V,w i)≤(W)*(1-g⁻¹)⁻¹ := by
    refine (Finset.sum_le_sum hV).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsumV (hW).le
  calc
    _ = (∑ i∈U,w i)+(∑ i∈V,w i) :=
      (Finset.sum_filter_add_sum_filter_not S (fun i => i≤r+J) w).symm
    _ ≤ _ := (add_le_add hU'' hV').trans_eq (by ring)

end KacFiniteMomentLimitSet

