import KacLimitSet2611.PolynomialPositiveComponents
import KacLimitSet2611.PolynomialCriticalCounts

/-! The bounded-below components of the nonnegative base correspond
bijectively to the rising real roots. There is at most one unbounded
component on the left. -/
open Polynomial Set

namespace KacLimitSet2611

def connectedComponentsOfSet {X : Type*} [TopologicalSpace X] (S : Set X) :
    Set (Set X) :=
  {J | ∃ x∈S, J=connectedComponentIn S x}

theorem polynomialNonnegativeComponentCount_half_error
    {p : ℝ[X]} (hp : p.Separable) :
    |((connectedComponentsOfSet (polynomialNonnegativeBase p)).ncard:ℝ)-
      (realRootCount p univ:ℝ)/2|≤3/2 := by
  classical
  let B := polynomialNonnegativeBase p
  let F := connectedComponentsOfSet B
  let L := {J∈F | BddBelow J}
  let U := {J∈F | ¬BddBelow J}
  let R := {x : ℝ | p.IsRoot x ∧ 0<p.derivative.eval x}
  let cc (x : ℝ) := connectedComponentIn B x
  have hR : R=↑(p.roots.toFinset.filter (fun x => decide (0<p.derivative.eval x)=true)) := by
    ext x
    simp only [R,mem_setOf_eq,Finset.mem_coe,Finset.mem_filter,Multiset.mem_toFinset,
      mem_roots hp.ne_zero,decide_eq_true_eq]
  have hFin : R.Finite := by rw [hR]; exact Finset.finite_toSet _
  have hRC : R.ncard=polynomialCriticalSignCount p true := by
    rw [hR,Set.ncard_coe_finset]
    rfl
  have hA {x : ℝ} (hx : x∈R) : x∈B := by
    change 0≤p.eval x
    rw [show p.eval x=0 from hx.1]
  have hMin {x : ℝ} (hx : x∈R) : IsLeast (cc x) x :=
    (polynomialNonnegativeComponent_isLeast_iff hp (hA hx)).mpr hx
  have hBij : BijOn cc R L := by
    refine ⟨?_,?_,?_⟩
    · intro x hx
      exact ⟨⟨x,hA hx,rfl⟩,⟨x,(hMin hx).2⟩⟩
    · intro x hx y hy he
      have h₁ := (hMin hx).2 (he ▸ (hMin hy).1)
      have h₂ := (hMin hy).2 (he ▸ (hMin hx).1)
      exact le_antisymm h₁ h₂
    · rintro J ⟨⟨x,hx,rfl⟩,hBelow⟩
      obtain ⟨a,ha⟩ := exists_isLeast_polynomialNonnegativeComponent hx hBelow
      have haB : a∈B := connectedComponentIn_subset B x ha.1
      have hEq : cc x=cc a := connectedComponentIn_eq ha.1
      refine ⟨a,(polynomialNonnegativeComponent_isLeast_iff hp haB).mp ?_,hEq.symm⟩
      change IsLeast (cc a) a
      rwa [←hEq]
  have hLfin : L.Finite := (hFin.image cc).subset hBij.surjOn
  have hUsub : U.Subsingleton := by
    rintro J ⟨⟨x,hx,rfl⟩,hX⟩ K ⟨⟨y,hy,rfl⟩,hY⟩
    rcases le_total x y with hxy | hyx
    · obtain ⟨z,hz,hzx⟩ := not_bddBelow_iff.mp hY x
      have hPre : IsPreconnected (cc y) := isPreconnected_connectedComponentIn
      have hInside : x∈cc y := hPre.convex.ordConnected.out hz (mem_connectedComponentIn hy)
        ⟨hzx.le,hxy⟩
      exact (connectedComponentIn_eq hInside).symm
    · obtain ⟨z,hz,hzy⟩ := not_bddBelow_iff.mp hX y
      have hPre : IsPreconnected (cc x) := isPreconnected_connectedComponentIn
      have hInside : y∈cc x := hPre.convex.ordConnected.out hz (mem_connectedComponentIn hx)
        ⟨hzy.le,hyx⟩
      exact connectedComponentIn_eq hInside
  letI : Finite ↑U := hUsub.finite.to_subtype
  have hUcard : U.ncard≤1 := Set.ncard_le_one_iff_subsingleton.mpr hUsub
  have hUnion : L ∪ U=F := by
    ext J
    change (J∈F ∧ BddBelow J) ∨ (J∈F ∧ ¬BddBelow J) ↔ J∈F
    by_cases h : BddBelow J <;> simp [h]
  have hFfin : F.Finite := hUnion ▸ hLfin.union hUsub.finite
  have hLo : (R.ncard:ℝ)≤F.ncard := by
    have h := ncard_le_ncard (show L⊆F from fun _ h => h.1) hFfin
    rw [←hBij.ncard_eq] at h
    exact_mod_cast h
  have hHi : (F.ncard:ℝ)≤R.ncard+1 := by
    have h := (ncard_union_le L U).trans (Nat.add_le_add_left hUcard _)
    rw [hUnion,←hBij.ncard_eq] at h
    exact_mod_cast h
  have hE := polynomialCriticalSignCount_half_error hp true
  rw [←hRC,abs_le] at hE
  change |(F.ncard:ℝ)-(realRootCount p univ:ℝ)/2|≤3/2
  rw [abs_le]
  constructor <;> linarith only [hLo,hHi,hE.1,hE.2]

end KacLimitSet2611
