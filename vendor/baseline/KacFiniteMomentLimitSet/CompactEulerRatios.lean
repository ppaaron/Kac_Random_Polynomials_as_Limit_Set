import KacLimitSet2611.KacOriginDeterministicBound
import KacFiniteMomentLimitSet.FiniteExponentFilterBounds

set_option autoImplicit false

open Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem compact_choose_step_real (v k : ℕ) :
    (1+(v:ℝ)/((k:ℝ)+1))*((v+k).choose k:ℝ) = ((v+k+1).choose (k+1):ℝ) := by
  have h : ((v:ℝ)+k+1)*((v+k).choose k:ℝ) =
      ((v+k+1).choose (k+1):ℝ)*((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq (v+k) k
  field_simp
  linarith only [h]

theorem compact_prod_one_add_div_le_choose (v : ℕ) (S : Finset ℕ)
    (hS : ∀ j ∈ S, 0 < j) :
    (∏ j ∈ S, (1+(v:ℝ)/j)) ≤ ((v+S.card).choose S.card:ℝ) := by
  revert hS
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro hS
    by_cases h₀ : S.Nonempty
    · let j := S.max' h₀
      let T := S.erase j
      have hj := S.max'_mem h₀
      have hj₀ := hS j hj
      have hsub : S ⊆ Finset.Ioc 0 j := fun i hi =>
        Finset.mem_Ioc.mpr ⟨hS i hi,S.le_max' i hi⟩
      have hcard : S.card ≤ j := by simpa only [Nat.card_Ioc,Nat.sub_zero] using Finset.card_le_card hsub
      have hT : T.card+1 = S.card := by
        dsimp only [T]
        rw [card_erase_of_mem hj]
        exact Nat.sub_add_cancel (Finset.card_pos.mpr h₀)
      have hTI : T ⊂ S := Finset.erase_ssubset hj
      have ha := ih T hTI (fun i hi => hS i (Finset.mem_of_mem_erase hi))
      have hd : (T.card:ℝ)+1 ≤ j := by exact_mod_cast hT.trans_le hcard
      have hc : (1:ℝ)+(v:ℝ)/j ≤ 1+(v:ℝ)/((T.card:ℝ)+1) :=
        add_le_add_right (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hd) 1
      calc
        _ = (1+(v:ℝ)/j)*(∏ i ∈ T, (1+(v:ℝ)/i)) := (mul_prod_erase S _ hj).symm
        _ ≤ (1+(v:ℝ)/((T.card:ℝ)+1))*((v+T.card).choose T.card:ℝ) :=
          mul_le_mul hc ha (prod_nonneg (fun i _ => by positivity)) (by positivity)
        _ = _ := by
          rw [compact_choose_step_real,Nat.add_assoc,hT]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h₀]

theorem compact_euler_weight_ratio_le_choose {S : Finset ℕ} {J : ℕ}
    (hS : ∀ j ∈ S, j < J) (v : ℕ) :
    (∏ j ∈ S, (((J+v:ℕ):ℝ)-j))/(∏ j ∈ S, ((J:ℝ)-j)) ≤ ((v+S.card).choose S.card:ℝ) := by
  rw [←Finset.prod_div_distrib]
  have he : (∏ j ∈ S, ((((J+v:ℕ):ℝ)-j)/((J:ℝ)-j))) =
      ∏ j ∈ S, (1+(v:ℝ)/((J-j:ℕ):ℝ)) := by
    apply prod_congr rfl
    intro j hj
    have h := hS j hj
    have hp : (J:ℝ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
    rw [Nat.cast_sub h.le,Nat.cast_add,show (J:ℝ)+v-j = ((J:ℝ)-j)+v by ring,add_div,div_self hp]
  have hinj : Set.InjOn (fun j : ℕ => J-j) (S : Set ℕ) := by
    intro i hi j hj h
    have h₁ := hS i hi
    have h₂ := hS j hj
    change J-i=J-j at h
    omega
  rw [he, ←Finset.prod_image (f := fun i : ℕ => (1:ℝ)+(v:ℝ)/i) hinj,
    ←Finset.card_image_of_injOn hinj]
  exact compact_prod_one_add_div_le_choose v _ (fun j hj => by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Nat.sub_pos_of_lt (hS i hi))

theorem integer_anchor_distance_lower {a j : ℕ} (h : a ≠ j) : (1 : ℝ) ≤ |(a : ℝ) - (j : ℝ)| := by
  rcases lt_or_gt_of_ne h with h | h
  · have hNat : a + 1 ≤ j := by omega
    have hReal : (a : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hNat
    rw [abs_of_nonpos (by linarith only [hReal])]
    linarith only [hReal]
  · have hNat : j + 1 ≤ a := by omega
    have hReal : (j : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hNat
    rw [abs_of_nonneg (by linarith only [hReal])]
    linarith only [hReal]

theorem integer_filter_anchor_ratio (E : Finset ℕ) {a : ℕ} (ha : a ∉ E) (v : ℕ) :
    |(∏ j ∈ E, (((a + v : ℕ) : ℝ) - (j : ℝ))) /
      (∏ j ∈ E, ((a : ℝ) - (j : ℝ)))| ≤ (1 + (v : ℝ)) ^ E.card := by
  rw [abs_div, Finset.abs_prod, Finset.abs_prod, ← Finset.prod_div_distrib]
  calc
    _ ≤ ∏ _j ∈ E, (1 + (v : ℝ)) := by
      apply Finset.prod_le_prod (fun _ _ => div_nonneg (abs_nonneg _) (abs_nonneg _))
      intro j hj
      have hNe : a ≠ j := fun h => ha (h ▸ hj)
      have hDist := integer_anchor_distance_lower hNe
      have hTri : |((a + v : ℕ) : ℝ) - (j : ℝ)| ≤ |(a : ℝ) - (j : ℝ)| + (v : ℝ) := by
        rw [Nat.cast_add, show (a : ℝ) + (v : ℝ) - (j : ℝ) = ((a : ℝ) - (j : ℝ)) + (v : ℝ) by ring]
        simpa only [Nat.abs_cast] using abs_add_le ((a : ℝ) - (j : ℝ)) (v : ℝ)
      apply (div_le_iff₀ (by linarith only [hDist] : 0 < |(a : ℝ) - (j : ℝ)|)).mpr
      have hMul := mul_le_mul_of_nonneg_left hDist (Nat.cast_nonneg (α := ℝ) v)
      nlinarith only [hTri, hMul]
    _ = _ := by rw [Finset.prod_const]

end KacFiniteMomentLimitSet
