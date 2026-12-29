import KacLimitSet2611.PolynomialNonnegativeComponentCount
import Mathlib.Topology.Connected.Clopen

/-! A second open chart can affect only the components it meets.
A finite connected cover of the overlap bounds that number. -/
open Set Topology

namespace KacLimitSet2611

private theorem open_relative_component_compl {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {K : Set X} (hK : K∈connectedComponentsOfSet U) :
    IsOpen (U\K) := by
  obtain ⟨x,hx,rfl⟩ := hK
  have hc : IsClosed (connectedComponent (⟨x,hx⟩:U)) := isClosed_connectedComponent
  obtain ⟨F,hF,he⟩ :=
    (IsInducing.subtypeVal (t:=U)).isClosed_iff.mp hc
  have hEq : connectedComponentIn U x=U∩F := by
    rw [connectedComponentIn_eq_image hx,←he,Subtype.image_preimage_coe,inter_comm]
  have h : U\connectedComponentIn U x=U∩Fᶜ := by
    rw [hEq]
    ext z
    simp only [mem_diff,mem_inter_iff,mem_compl_iff]
    tauto
  rw [h]
  exact hU.inter hF.isOpen_compl

theorem connectedComponentCount_compare_open_cover {X : Type*} [TopologicalSpace X]
    {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (hUV : U∪V=univ)
    (hFin : (connectedComponentsOfSet U).Finite)
    (hHit : ∀ x : X, ∃ y∈U, y∈connectedComponent x)
    {k : ℕ} (W : Fin k → Set X) (hW : ∀ i, IsPreconnected (W i))
    (hWU : ∀ i, W i⊆U) (hCover : U∩V⊆⋃ i, W i) :
    (connectedComponentsOfSet (univ : Set X)).ncard≤(connectedComponentsOfSet U).ncard ∧
      (connectedComponentsOfSet U).ncard≤(connectedComponentsOfSet (univ : Set X)).ncard+k := by
  classical
  let S := connectedComponentsOfSet U
  let T := connectedComponentsOfSet (univ : Set X)
  let F := {K∈S | (K∩V).Nonempty}
  let G := S\F
  have hSub {K : Set X} (hK : K∈S) : K⊆U := by
    obtain ⟨x,_,rfl⟩ := hK
    exact connectedComponentIn_subset _ _
  have hPre {K : Set X} (hK : K∈S) : IsPreconnected K := by
    obtain ⟨x,_,rfl⟩ := hK
    exact isPreconnected_connectedComponentIn
  let H (K : Set X) : Set X := if h : K.Nonempty then connectedComponent h.choose else ∅
  have hH {K : Set X} {x : X} (hK : K∈S) (hx : x∈K) : H K=connectedComponent x := by
    let h : K.Nonempty := ⟨x,hx⟩
    unfold H
    rw [dif_pos h]
    exact connectedComponent_eq ((hPre hK).subset_connectedComponent h.choose_spec hx)
  have hT : T⊆H '' S := by
    rintro C ⟨x,_,rfl⟩
    obtain ⟨y,hy,hyx⟩ := hHit x
    have hS : connectedComponentIn U y∈S := ⟨y,hy,rfl⟩
    refine ⟨connectedComponentIn U y,hS,?_⟩
    rw [hH hS (mem_connectedComponentIn hy),connectedComponentIn_univ]
    exact (connectedComponent_eq hyx).symm
  have hTF : T.Finite := (hFin.image H).subset hT
  have hUpper : T.ncard≤S.ncard := (ncard_le_ncard hT (hFin.image H)).trans
    (ncard_image_le (f:=H) hFin)
  let C (i : Fin k) : Set X :=
    if h : (W i).Nonempty then connectedComponentIn U h.choose else ∅
  have hF : F⊆range C := by
    rintro K ⟨⟨x,hx,rfl⟩,⟨y,hy,hyV⟩⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hCover ⟨connectedComponentIn_subset U x hy,hyV⟩)
    let h : (W i).Nonempty := ⟨y,hi⟩
    refine ⟨i,?_⟩
    unfold C
    rw [dif_pos h]
    have hx₀ := (hW i).subset_connectedComponentIn h.choose_spec (hWU i) hi
    exact (connectedComponentIn_eq hx₀).trans (connectedComponentIn_eq hy).symm
  have hFcard : F.ncard≤k := by
    rw [←image_univ] at hF
    exact (ncard_le_ncard hF ((finite_univ : (univ:Set (Fin k)).Finite).image C)).trans
      ((ncard_image_le (f:=C) finite_univ).trans_eq (by simp))
  have hG : G⊆T := by
    rintro K ⟨hK,hNot⟩
    have hRep := hK
    obtain ⟨x,hx,he⟩ := hRep
    have hxK : x∈K := by rw [he]; exact mem_connectedComponentIn hx
    let D := S\{K}
    have hD : D.Finite := hFin.subset diff_subset
    have hEq : K=U∩⋂ J∈D,U\J := by
      ext z
      simp only [mem_inter_iff,mem_iInter,mem_diff]
      constructor
      · intro hz
        refine ⟨hSub hK hz,fun J hJ => ⟨hSub hK hz,?_⟩⟩
        intro hzJ
        obtain ⟨y,hy,hEq⟩ := hJ.1
        apply hJ.2
        change J=K
        have hZJ : z∈connectedComponentIn U y := by simpa only [hEq] using hzJ
        have hZK : z∈connectedComponentIn U x := by simpa only [he] using hz
        exact hEq.trans ((connectedComponentIn_eq hZJ).trans
          ((connectedComponentIn_eq hZK).symm.trans he.symm))
      · rintro ⟨hz,hu⟩
        let J := connectedComponentIn U z
        by_contra hn
        have hDiff : J∈D := ⟨⟨z,hz,rfl⟩,fun heq => hn ((mem_singleton_iff.mp heq) ▸ (show z∈J from mem_connectedComponentIn hz))⟩
        exact (hu _ hDiff).2 (mem_connectedComponentIn hz)
    have hOpen : IsOpen K := by
      rw [hEq]
      apply hU.inter
      exact hD.isOpen_biInter (fun J hJ => open_relative_component_compl hU hJ.1)
    have hCompl : Kᶜ=(U\K)∪V := by
      ext z
      constructor
      · intro hz
        have hz' : z∈U∪V := hUV.symm ▸ (mem_univ z)
        exact hz'.elim (fun h => Or.inl ⟨h,hz⟩) Or.inr
      · rintro (h | h) hz
        · exact h.2 hz
        · exact hNot ⟨hK,⟨z,hz,h⟩⟩
    have hClosed : IsClosed K := isOpen_compl_iff.mp (by
      rw [hCompl]
      exact (open_relative_component_compl hU hK).union hV)
    have hCl : IsClopen K := ⟨hClosed,hOpen⟩
    refine ⟨x,mem_univ _,?_⟩
    rw [connectedComponentIn_univ]
    exact Subset.antisymm ((hPre hK).subset_connectedComponent hxK)
      (hCl.connectedComponent_subset hxK)
  have hLo : G.ncard≤T.ncard := ncard_le_ncard hG hTF
  have hSplit : G.ncard+F.ncard=S.ncard := ncard_diff_add_ncard_of_subset (fun _ h => h.1) hFin
  change T.ncard≤S.ncard ∧ S.ncard≤T.ncard+k
  exact ⟨hUpper,by omega⟩

end KacLimitSet2611
