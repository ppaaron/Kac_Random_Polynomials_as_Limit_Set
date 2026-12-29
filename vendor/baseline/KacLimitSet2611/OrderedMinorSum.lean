import Mathlib

/-! Counting ordered principal minors, including the empty and repeated-index cases. -/

open Matrix Finset

namespace KacLimitSet2611

noncomputable def imageFiberEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (s : Finset ι) (hs : s.card = k) :
    {p : Fin k → ι // univ.image p = s} ≃ (Fin k ≃ s) := by
  classical
  let toEquiv : {p : Fin k → ι // univ.image p = s} → (Fin k ≃ s) := fun p => by
    let f : Fin k → s := fun i => ⟨p.val i, by
      have hi : p.val i ∈ univ.image p.val := mem_image.mpr ⟨i, mem_univ _, rfl⟩
      simpa only [p.property] using hi⟩
    have hf : Function.Surjective f := by
      intro j
      have hj : j.val ∈ univ.image p.val := p.property.symm ▸ j.property
      obtain ⟨i, _, hi⟩ := mem_image.mp hj
      exact ⟨i, Subtype.ext hi⟩
    exact Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr
      ⟨hf, by simpa using hs.symm⟩)
  let fromEquiv : (Fin k ≃ s) → {p : Fin k → ι // univ.image p = s} := fun e =>
    ⟨fun i => (e i).val, by
      ext j
      constructor
      · intro hj
        obtain ⟨i, _, rfl⟩ := mem_image.mp hj
        exact (e i).property
      · intro hj
        obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
        exact mem_image.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩⟩
  exact {
    toFun := toEquiv
    invFun := fromEquiv
    left_inv := by intro p; apply Subtype.ext; rfl
    right_inv := by intro e; apply Equiv.ext; intro i; apply Subtype.ext; rfl }

theorem sum_ordered_minor_fiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) (s : Finset ι) :
    (∑ p : Fin k → ι with univ.image p = s, (A.submatrix p p).det) =
      if s.card = k then (k.factorial : ℝ) *
        (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det else 0 := by
  classical
  by_cases hs : s.card = k
  · rw [if_pos hs, Finset.sum_subtype _
      (p := fun p : Fin k → ι => univ.image p = s) (by intro p; simp)]
    calc
      (∑ p : {p : Fin k → ι // univ.image p = s}, (A.submatrix p.val p.val).det) =
          ∑ _e : Fin k ≃ s, (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
        apply Fintype.sum_equiv (imageFiberEquiv k s hs)
        intro p
        exact Matrix.det_submatrix_equiv_self ((imageFiberEquiv k s hs) p)
          (A.submatrix (fun i : s => i.val) (fun i : s => i.val))
      _ = _ := by
        have hc := Fintype.card_equiv (Fintype.equivOfCardEq
          (show Fintype.card (Fin k) = Fintype.card s by simpa using hs.symm))
        simp only [Fintype.card_fin] at hc
        simp [hc]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro p hp
    have himage : univ.image p = s := (mem_filter.mp hp).2
    have hni : ¬ Function.Injective p := by
      intro hi
      apply hs
      rw [← himage, Finset.card_image_of_injective _ hi]
      simp
    obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp hni
    apply Matrix.det_zero_of_row_eq hne
    ext l
    simp [Matrix.submatrix, hij]

theorem sum_ordered_principal_minors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (k : ℕ) :
    (∑ p : Fin k → ι, (A.submatrix p p).det) = (k.factorial : ℝ) *
      ∑ s : Finset ι with s.card = k,
        (A.submatrix (fun i : s => i.val) (fun i : s => i.val)).det := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := univ) (t := univ) (g := fun p : Fin k → ι => univ.image p)
    (by intro p _; exact mem_univ _)]
  simp_rw [sum_ordered_minor_fiber]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]

end KacLimitSet2611
