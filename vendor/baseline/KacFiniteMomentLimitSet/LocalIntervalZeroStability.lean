import KacLimitSet2611.FixedIntervalSignCount
import Mathlib.Topology.Order.T5

/-! Stability of distinct zero counts on a compact real interval under
small value and derivative perturbations. -/
set_option autoImplicit false

open Set Filter KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

private theorem existsUnique_zero_of_endpoint_prod_neg {f : ℝ → ℝ} {a b : ℝ}
    (hab : a≤b) (hc : ContinuousOn f (Icc a b)) (hprod : f a*f b<0)
    (hd : ∀ x ∈ Icc a b, deriv f x≠0) :
    ∃! x, x∈Icc a b ∧ f x=0 := by
  obtain ⟨x,hx,hz⟩ := exists_zero_Icc_of_endpoint_mul_neg hab hc hprod
  refine ⟨x,⟨hx,hz⟩,?_⟩
  rintro y ⟨hy,hyz⟩
  have hne {s t : ℝ} (hs : s∈Icc a b) (ht : t∈Icc a b) (hlt : s<t) : f s≠f t := by
    intro he
    have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
    obtain ⟨u,hu,hdu⟩ := exists_deriv_eq_zero hlt (hc.mono hsub) he
    exact hd u (hsub (Ioo_subset_Icc_self hu)) hdu
  rcases lt_trichotomy y x with h | h | h
  · exact (hne hy hx h (hyz.trans hz.symm)).elim
  · exact h
  · exact (hne hx hy h (hz.trans hyz.symm)).elim

private theorem ordConnectedComponent_of_compact {S : Set ℝ} (hS : IsCompact S) (x : ℝ) :
    IsCompact (ordConnectedComponent S x) := by
  let C := ordConnectedComponent S x
  by_cases hx : x∈S
  · have hxC : x∈C := self_mem_ordConnectedComponent.mpr hx
    have hsub : C⊆S := ordConnectedComponent_subset
    haveI : OrdConnected (closure C) := (inferInstance : OrdConnected C).isPreconnected.closure.ordConnected
    have hcl : closure C⊆C :=
      subset_ordConnectedComponent (subset_closure hxC) (closure_minimal hsub hS.isClosed)
    exact hS.of_isClosed_subset (isClosed_of_closure_subset hcl) hsub
  · rw [ordConnectedComponent_eq_empty.mpr hx]
    exact isCompact_empty

private theorem zero_pair_of_abs_band {f g : ℝ → ℝ} {a b δ x : ℝ}
    (hδ : 0<δ) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : δ < |f a|) (hb : δ < |f b|)
    (hval : ∀ z∈Icc a b, |f z-g z|<δ)
    (hder : ∀ z∈Icc a b, |deriv f z-deriv g z|<δ)
    (htrans : ∀ z∈Icc a b, |f z|≤δ → δ ≤ |deriv f z|)
    (hx : x∈Icc a b) (hfx : |f x|<δ) :
    let S := {z | z∈Icc a b ∧ |f z|≤δ}
    (∃! y, y∈ordConnectedComponent S x ∧ f y=0) ∧
      (∃! y, y∈ordConnectedComponent S x ∧ g y=0) := by
  dsimp only
  let S := {z | z∈Icc a b ∧ |f z|≤δ}
  let C := ordConnectedComponent S x
  have hS : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hf.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) (fun _ hz => hz.1)
  have hC := ordConnectedComponent_of_compact hS x
  have hxC : x∈C := self_mem_ordConnectedComponent.mpr ⟨hx,hfx.le⟩
  have hne : C.Nonempty := ⟨x,hxC⟩
  obtain ⟨l,hl⟩ := hC.exists_isLeast hne
  obtain ⟨r,hr⟩ := hC.exists_isGreatest hne
  have hlr : l≤r := hl.2 hr.1
  have heq : C=Icc l r := by
    refine subset_antisymm (fun _ hy => ⟨hl.2 hy,hr.2 hy⟩) ?_
    have h := (inferInstance : OrdConnected C).uIcc_subset hl.1 hr.1
    rwa [uIcc_of_le hlr] at h
  have hsub : C⊆S := ordConnectedComponent_subset
  have hins (y : ℝ) (hy : y∈C) : y∈Ioo a b := by
    have h := hsub hy
    have ha' : a≠y := fun he => (not_le_of_gt ha) (he ▸ h.2)
    have hb' : y≠b := fun he => (not_le_of_gt hb) (he ▸ h.2)
    exact ⟨lt_of_le_of_ne h.1.1 ha',lt_of_le_of_ne h.1.2 hb'⟩
  have hCnhds (y : ℝ) (hy : y∈C) (hfy : |f y|<δ) : C ∈ 𝓝 y := by
    have he : C=ordConnectedComponent S y := ordConnectedComponent_eq (mem_ordConnectedComponent.mp hy)
    rw [he,ordConnectedComponent_mem_nhds]
    have hw : {z | |f z|<δ} ∈ 𝓝 y :=
      (hf.continuousAt (Icc_mem_nhds (hins y hy).1 (hins y hy).2)).abs.preimage_mem_nhds (Iio_mem_nhds hfy)
    exact mem_of_superset (inter_mem (Icc_mem_nhds (hins y hy).1 (hins y hy).2) hw)
      (fun _ hz => ⟨hz.1,hz.2.le⟩)
  have hval_l : |f l|=δ := by
    apply le_antisymm (hsub hl.1).2
    apply le_of_not_gt
    intro hfl
    obtain ⟨u,v,hu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hCnhds l hl.1 hfl)
    obtain ⟨z,huz,hzl⟩ := exists_between hu.1
    exact (not_le_of_gt hzl) (hl.2 (hs ⟨huz,hzl.trans hu.2⟩))
  have hval_r : |f r|=δ := by
    apply le_antisymm (hsub hr.1).2
    apply le_of_not_gt
    intro hfr
    obtain ⟨u,v,hu,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hCnhds r hr.1 hfr)
    obtain ⟨z,hrz,hzv⟩ := exists_between hu.2
    exact (not_le_of_gt hrz) (hr.2 (hs ⟨hu.1.trans hrz,hzv⟩))
  have hlx : l<x := lt_of_le_of_ne (hl.2 hxC) (fun he => (not_lt_of_ge hval_l.ge) (he ▸ hfx))
  have hlt : l<r := hlx.trans_le (hr.2 hxC)
  have hbound (y : ℝ) (hy : y∈Icc l r) : δ ≤ |deriv f y| := by
    rw [←heq] at hy
    exact htrans y (hsub hy).1 (hsub hy).2
  have hfd (y : ℝ) (hy : y∈Icc l r) : deriv f y≠0 :=
    abs_pos.mp (hδ.trans_le (hbound y hy))
  have hgd (y : ℝ) (hy : y∈Icc l r) : deriv g y≠0 := by
    intro hz
    have hh := hder y (hsub (heq ▸ hy)).1
    rw [hz,sub_zero] at hh
    exact (not_lt_of_ge (hbound y hy)) hh
  have hneq : f l≠f r := by
    intro h
    obtain ⟨u,hu,hdu⟩ := exists_deriv_eq_zero hlt (hf.mono (Icc_subset_Icc (hsub hl.1).1.1 (hsub hr.1).1.2)) h
    exact hfd u (Ioo_subset_Icc_self hu) hdu
  have hopp : f l = -f r := (abs_eq_abs.mp (hval_l.trans hval_r.symm)).resolve_left hneq
  have hprod : f l*f r<0 := by
    have hn : f r≠0 := abs_pos.mp (by rw [hval_r]; exact hδ)
    rw [hopp,neg_mul,←pow_two]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hn)
  have hsign (z : ℝ) (hz : z∈C) (hfz : |f z|=δ) :
      (f z<0 ↔ g z<0) ∧ (0<f z ↔ 0<g z) :=
    sign_of_close_with_margin (abs_nonneg _) ((hval z (hsub hz).1).trans_eq hfz.symm) le_rfl
  have hsl := hsign l hl.1 hval_l
  have hsr := hsign r hr.1 hval_r
  have hprod_g : g l*g r<0 := by
    rw [mul_neg_iff,←hsl.1,←hsl.2,←hsr.1,←hsr.2]
    exact mul_neg_iff.mp hprod
  change (∃! y, y∈C ∧ f y=0) ∧ (∃! y, y∈C ∧ g y=0)
  rw [heq]
  exact ⟨existsUnique_zero_of_endpoint_prod_neg hlr (hf.mono (Icc_subset_Icc (hsub hl.1).1.1 (hsub hr.1).1.2)) hprod hfd,
    existsUnique_zero_of_endpoint_prod_neg hlr (hg.mono (Icc_subset_Icc (hsub hl.1).1.1 (hsub hr.1).1.2)) hprod_g hgd⟩

theorem local_interval_ncard_eq_of_small_value_derivative_perturbation {f g : ℝ → ℝ} {a b δ : ℝ}
    (hδ : 0<δ) (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (ha : δ < |f a|) (hb : δ < |f b|)
    (hval : ∀ z∈Icc a b, |f z-g z|<δ)
    (hder : ∀ z∈Icc a b, |deriv f z-deriv g z|<δ)
    (htrans : ∀ z∈Icc a b, |f z|≤δ → δ ≤ |deriv f z|) :
    {x | x∈Icc a b ∧ f x=0}.ncard={x | x∈Icc a b ∧ g x=0}.ncard := by
  classical
  let S := {z | z∈Icc a b ∧ |f z|≤δ}
  let F := {x | x∈Icc a b ∧ f x=0}
  let G := {x | x∈Icc a b ∧ g x=0}
  have hpair (x : ℝ) (hx : x∈Icc a b) (hfx : |f x|<δ) :
      (∃! y, y∈ordConnectedComponent S x ∧ f y=0) ∧
        (∃! y, y∈ordConnectedComponent S x ∧ g y=0) :=
    zero_pair_of_abs_band hδ hf hg ha hb hval hder htrans hx hfx
  have hF (x : F) : |f x|<δ := by rw [x.property.2,abs_zero]; exact hδ
  have hG (x : G) : |f x|<δ := by simpa only [x.property.2,sub_zero] using hval x x.property.1
  have hforward (x : F) : ∃ y : G, (y:ℝ)∈ordConnectedComponent S x := by
    obtain ⟨y,hy,_⟩ := (hpair x x.property.1 (hF x)).2
    exact ⟨⟨y,(ordConnectedComponent_subset hy.1).1,hy.2⟩,hy.1⟩
  have hbackward (x : G) : ∃ y : F, (y:ℝ)∈ordConnectedComponent S x := by
    obtain ⟨y,hy,_⟩ := (hpair x x.property.1 (hG x)).1
    exact ⟨⟨y,(ordConnectedComponent_subset hy.1).1,hy.2⟩,hy.1⟩
  choose FtoG hFG using hforward
  choose GtoF hGF using hbackward
  have hleft : Function.LeftInverse GtoF FtoG := by
    intro x
    apply Subtype.ext
    obtain ⟨z,hz,hz'⟩ := (hpair x x.property.1 (hF x)).1
    have he := ordConnectedComponent_eq (mem_ordConnectedComponent.mp (hFG x))
    have h₁ := hz' (GtoF (FtoG x)) ⟨he.symm ▸ hGF (FtoG x),(GtoF (FtoG x)).property.2⟩
    have h₂ := hz' x ⟨self_mem_ordConnectedComponent.mpr ⟨x.property.1,(hF x).le⟩,x.property.2⟩
    exact h₁.trans h₂.symm
  have hright : Function.RightInverse GtoF FtoG := by
    intro x
    apply Subtype.ext
    obtain ⟨z,hz,hz'⟩ := (hpair x x.property.1 (hG x)).2
    have he := ordConnectedComponent_eq (mem_ordConnectedComponent.mp (hGF x))
    have h₁ := hz' (FtoG (GtoF x)) ⟨he.symm ▸ hFG (GtoF x),(FtoG (GtoF x)).property.2⟩
    have h₂ := hz' x ⟨self_mem_ordConnectedComponent.mpr ⟨x.property.1,(hG x).le⟩,x.property.2⟩
    exact h₁.trans h₂.symm
  change F.ncard=G.ncard
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective FtoG ⟨hleft.injective,hright.surjective⟩)

end KacFiniteMomentLimitSet
