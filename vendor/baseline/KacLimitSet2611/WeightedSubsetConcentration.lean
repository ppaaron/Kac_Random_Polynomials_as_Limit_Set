import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic

/-! A weighted subset sum falling in a sufficiently narrow interval is
an antichain. An elementary recursion bounds the middle-layer mass. -/
open Finset Set
open scoped BigOperators

namespace KacLimitSet2611

private noncomputable def normalizedCentralBinomial (k : ℕ) : ℝ :=
  (k.centralBinom:ℝ)/(4:ℝ)^k

private theorem normalizedCentralBinomial_step (k : ℕ) :
    normalizedCentralBinomial (k+1) =
      ((2*(k:ℝ)+1)/(2*((k:ℝ)+1)))*normalizedCentralBinomial k := by
  have h : ((k:ℝ)+1)*((k+1).centralBinom:ℝ) =
      2*(2*(k:ℝ)+1)*(k.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold normalizedCentralBinomial
  rw [pow_succ]
  have hk : (k:ℝ)+1 ≠ 0 := by positivity
  field_simp [hk]
  linarith only [h]

private theorem normalizedCentralBinomial_step_factor_le (k : ℕ) :
    ((2*(k:ℝ)+1)/(2*((k:ℝ)+1)))^2 ≤ ((k:ℝ)+1)/((k:ℝ)+2) := by
  rw [div_pow]
  have h₁ : 0 < (2*((k:ℝ)+1))^2 := by positivity
  have h₂ : 0 < (k:ℝ)+2 := by positivity
  apply (div_le_div_iff₀ h₁ h₂).mpr
  nlinarith only [Nat.cast_nonneg (α := ℝ) k]

private theorem normalizedCentralBinomial_sq_le (k : ℕ) :
    normalizedCentralBinomial k ^ 2 ≤ 1/((k:ℝ)+1) := by
  induction k with
  | zero => norm_num [normalizedCentralBinomial,Nat.centralBinom]
  | succ k ih =>
    rw [normalizedCentralBinomial_step,mul_pow]
    calc
      _ ≤ (((k:ℝ)+1)/((k:ℝ)+2))*(1/((k:ℝ)+1)) :=
        mul_le_mul (normalizedCentralBinomial_step_factor_le k) ih (sq_nonneg _) (by positivity)
      _ = _ := by
        rw [Nat.cast_succ]
        have hk : (k:ℝ)+1 ≠ 0 := by positivity
        field_simp [hk]
        ring

theorem normalized_middleBinomial_sq_le (n : ℕ) :
    (((n.choose (n/2):ℝ)/(2:ℝ)^n))^2 ≤ 1/(((n/2:ℕ):ℝ)+1) := by
  let k := n/2
  have he : n=2*k ∨ n=2*k+1 := by unfold k; omega
  have h := normalizedCentralBinomial_sq_le k
  change (((n.choose k:ℝ)/(2:ℝ)^n))^2 ≤ 1/((k:ℝ)+1)
  rcases he with hn | hn
  · rw [hn,pow_mul,show (2:ℝ)^2=4 by norm_num]
    exact h
  · have hc : ((2*k+1).choose k:ℝ) ≤ 2*(k.centralBinom:ℝ) := by
      have hq : (k.centralBinom:ℝ)*(2*(k:ℝ)+1) =
          ((2*k+1).choose k:ℝ)*((k:ℝ)+1) := by
        have hq := Nat.choose_mul_succ_eq (2*k) k
        rw [show (2*k+1-k:ℕ)=k+1 by omega] at hq
        exact_mod_cast hq
      apply (mul_le_mul_iff_left₀ (show 0<(k:ℝ)+1 by positivity)).mp
      rw [←hq]
      nlinarith only [Nat.cast_nonneg (α := ℝ) k.centralBinom]
    have hle : ((n.choose k:ℝ)/(2:ℝ)^n) ≤ normalizedCentralBinomial k := by
      rw [hn,pow_succ,pow_mul,show (2:ℝ)^2=4 by norm_num]
      unfold normalizedCentralBinomial
      calc
        _ ≤ (2*(k.centralBinom:ℝ))/((4:ℝ)^k*2) :=
          div_le_div_of_nonneg_right hc (by positivity)
        _ = _ := by field_simp
    exact (pow_le_pow_left₀ (by positivity) hle 2).trans h

theorem card_weighted_subsets_in_short_interval_le_middleBinomial
    {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ)
    {a d : ℝ} (hd : 0≤d) (hw : ∀ i, d<w i) :
    let T := (Finset.univ : Finset α).powerset.filter (fun S =>
      (∑ i ∈ S,w i) ∈ Set.Icc a (a+d))
    T.card ≤ (Fintype.card α).choose (Fintype.card α/2) := by
  classical
  dsimp only
  let T := (Finset.univ : Finset α).powerset.filter (fun S =>
    (∑ i ∈ S,w i) ∈ Set.Icc a (a+d))
  change T.card ≤ _
  apply IsAntichain.sperner
  intro S hS U hU hSU hsub
  have hT₁ : (∑ i ∈ S,w i) ∈ Set.Icc a (a+d) := (Finset.mem_filter.mp hS).2
  have hT₂ : (∑ i ∈ U,w i) ∈ Set.Icc a (a+d) := (Finset.mem_filter.mp hU).2
  have hex : ∃ i ∈ U, i ∉ S := by
    by_contra! h
    exact hSU (Finset.Subset.antisymm hsub h)
  obtain ⟨i,hi,hni⟩ := hex
  have hsub' : insert i S ⊆ U := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hi
    · exact hsub hj
  have hj : (∑ j ∈ insert i S,w j) ≤ ∑ j ∈ U,w j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub' (fun j _ _ => hd.trans (hw j).le)
  rw [Finset.sum_insert hni] at hj
  linarith only [hT₁.1,hT₂.2,hj,hw i]

theorem normalized_card_weighted_subsets_in_short_interval_sq_le
    {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ)
    {a d : ℝ} (hd : 0≤d) (hw : ∀ i, d<w i) :
    let T := (Finset.univ : Finset α).powerset.filter (fun S =>
      (∑ i ∈ S,w i) ∈ Set.Icc a (a+d))
    (((T.card:ℝ)/(2:ℝ)^(Fintype.card α)))^2 ≤ 1/(((Fintype.card α/2:ℕ):ℝ)+1) := by
  classical
  dsimp only
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right ?_ (by positivity)) 2).trans
    (normalized_middleBinomial_sq_le _)
  exact Nat.cast_le.mpr (card_weighted_subsets_in_short_interval_le_middleBinomial w hd hw)

end KacLimitSet2611

