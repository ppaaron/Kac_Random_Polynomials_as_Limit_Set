import KacLimitSet2611.WeightedSubsetConcentration
import Mathlib.Data.Fintype.Powerset

/-! Conditioning on the choices outside the set of large weights gives
the one-dimensional Sperner concentration bound with the effective count. -/
open Finset Set
open scoped BigOperators

namespace KacLimitSet2611

theorem card_weighted_subsets_of_large_weights_le {α : Type*} [Fintype α] [DecidableEq α]
    (w : α → ℝ) (S : Finset α) {a d : ℝ} (hd : 0 ≤ d) (hw : ∀ i ∈ S, d < w i) :
    ((univ : Finset (Finset α)).filter (fun U => (∑ i ∈ U,w i)∈Icc a (a+d))).card ≤
      2^(Fintype.card α-S.card)*S.card.choose (S.card/2) := by
  classical
  let T := (univ : Finset (Finset α)).filter (fun U => (∑ i ∈ U,w i)∈Icc a (a+d))
  let f (U : Finset α) := U\S
  let g (U : Finset α) : Finset S := univ.filter (fun i : S => i.val∈U)
  let e : S ↪ α := Function.Embedding.subtype (·∈S)
  have hmap (U : Finset α) : (g U).map e=U∩S := by
    ext x
    constructor
    · intro h
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp h
      exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hy).2,y.property⟩
    · intro h
      obtain ⟨hx,hy⟩ := Finset.mem_inter.mp h
      exact Finset.mem_map.mpr ⟨⟨x,hy⟩,Finset.mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have hparts (U : Finset α) : U=f U ∪ (U∩S) := by
    ext i
    simp only [f,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    tauto
  have hsum (U : Finset α) : (∑ i ∈ U,w i) = (∑ i ∈ f U,w i)+(∑ i ∈ g U,w i.val) := by
    have he : (∑ i ∈ g U,w i.val)=(∑ i ∈ U∩S,w i) := by rw [←hmap U,Finset.sum_map]; rfl
    have hdis : Disjoint (f U) (U∩S) := Finset.disjoint_left.mpr
      (fun i h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2)
    rw [he,←Finset.sum_union hdis,←hparts U]
  let V := ((Finset.univ : Finset α)\S).powerset
  have hmem : Set.MapsTo f T V := fun U _ => mem_powerset.mpr (fun i hi =>
    mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩)
  have hcard (W : Finset α) :
      (T.filter (fun U => f U=W)).card ≤ S.card.choose (S.card/2) := by
    let b := ∑ i ∈ W,w i
    let R := (univ : Finset S).powerset.filter
      (fun U => (∑ i ∈ U,w i.val)∈Icc (a-b) (a-b+d))
    have hb (U : Finset α) (hU : U∈T.filter (fun U => f U=W)) :
        g U∈R := by
      obtain ⟨hU,hf⟩ := mem_filter.mp hU
      have h := (mem_filter.mp hU).2
      rw [hsum,hf] at h
      change b+(∑ i ∈ g U,w i.val)∈Icc a (a+d) at h
      exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
        ⟨by linarith only [h.1],by linarith only [h.2]⟩⟩
    have hinj : (↑(T.filter (fun U => f U=W)) : Set (Finset α)).InjOn g := by
      intro U hU U' hU' he
      have h₁ : f U=f U' := ((mem_filter.mp hU).2).trans ((mem_filter.mp hU').2).symm
      have h₂ : U∩S=U'∩S := by rw [←hmap,←hmap,he]
      calc
        U=f U ∪ (U∩S) := hparts U
        _=f U' ∪ (U'∩S) := by rw [h₁,h₂]
        _=U' := (hparts U').symm
    refine (Finset.card_le_card_of_injOn g hb hinj).trans ?_
    simpa only [Fintype.card_coe] using card_weighted_subsets_in_short_interval_le_middleBinomial
      (fun i : S => w i.val) (a:=a-b) hd (fun i => hw i.val i.property)
  change T.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise hmem]
  calc
    _ ≤ ∑ _ ∈ V,S.card.choose (S.card/2) := Finset.sum_le_sum (fun W _ => hcard W)
    _ = _ := by
      simp only [V,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Finset.card_powerset,
        Finset.card_sdiff_of_subset (subset_univ S),Finset.card_univ]

theorem normalized_card_weighted_subsets_of_large_weights_sq_le
    {α : Type*} [Fintype α] [DecidableEq α] (w : α → ℝ) (S : Finset α)
    {a d : ℝ} (hd : 0 ≤ d) (hw : ∀ i ∈ S, d < w i) :
    (((((univ : Finset (Finset α)).filter (fun U =>
      (∑ i ∈ U,w i)∈Icc a (a+d))).card:ℝ)/(2:ℝ)^(Fintype.card α)))^2 ≤
      1/(((S.card/2:ℕ):ℝ)+1) := by
  have h := card_weighted_subsets_of_large_weights_le w S (a:=a) hd hw
  have hc : S.card≤Fintype.card α := card_le_univ _
  have he : (2:ℝ)^(Fintype.card α)=(2:ℝ)^(Fintype.card α-S.card)*(2:ℝ)^S.card := by
    rw [←pow_add,Nat.sub_add_cancel hc]
  let T := (Finset.univ : Finset (Finset α)).filter (fun U => (∑ i ∈ U,w i)∈Icc a (a+d))
  have hcast : (T.card:ℝ) ≤ (2:ℝ)^(Fintype.card α-S.card)*(S.card.choose (S.card/2):ℝ) := by
    exact_mod_cast h
  have h' := div_le_div_of_nonneg_right hcast
    (pow_nonneg (by norm_num : (0:ℝ)≤2) (Fintype.card α))
  change ((T.card:ℝ)/(2:ℝ)^(Fintype.card α))^2 ≤ _
  rw [he] at h' ⊢
  rw [mul_div_mul_left _ _ (pow_ne_zero _ (by norm_num : (2:ℝ)≠0))] at h'
  exact (pow_le_pow_left₀ (by positivity) h' 2).trans (normalized_middleBinomial_sq_le S.card)

end KacLimitSet2611
