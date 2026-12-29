import Mathlib

set_option autoImplicit false

open Finset Set
open scoped BigOperators

namespace KacFiniteMomentLimitSet

def finiteSubtypeValues {ι : Type*} (S : Finset ι) (W : Finset S) : Finset ι :=
  W.map ⟨Subtype.val, Subtype.val_injective⟩

theorem finiteSubtypeValues_subset {ι : Type*} (S : Finset ι) (W : Finset S) :
    finiteSubtypeValues S W ⊆ S := by
  intro i hi
  obtain ⟨r, _, rfl⟩ := Finset.mem_map.mp hi
  exact r.property

theorem iInter_finiteSubtypeValues {ι Ω : Type*} (S : Finset ι) (W : Finset S) (E : ι → Set Ω) :
    (⋂ r ∈ W, E r) = ⋂ i ∈ finiteSubtypeValues S W, E i := by
  ext ω
  simp only [Set.mem_iInter]
  constructor
  · intro h i hi
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    exact h r hr
  · intro h r hr
    exact h r (Finset.mem_map.mpr ⟨r, hr, rfl⟩)

theorem sum_finiteSubtypeValues {ι M : Type*} [AddCommMonoid M]
    (S : Finset ι) (W : Finset S) (f : ι → M) :
    (∑ i ∈ finiteSubtypeValues S W, f i) = ∑ r ∈ W, f r :=
  Finset.sum_map W ⟨Subtype.val, Subtype.val_injective⟩ f

theorem iInter_finset_subtype {ι Ω : Type*} (S : Finset ι) (E : ι → Set Ω) :
    (⋂ r : S, E r) = ⋂ i ∈ S, E i := by
  ext ω
  simp only [Set.mem_iInter]
  exact ⟨fun h i hi => h ⟨i, hi⟩, fun h r => h r r.property⟩

end KacFiniteMomentLimitSet
