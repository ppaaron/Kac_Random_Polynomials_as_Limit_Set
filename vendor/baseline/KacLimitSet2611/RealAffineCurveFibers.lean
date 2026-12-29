import KacLimitSet2611.PolynomialAdjacentRootSigns
import Mathlib.Topology.Connected.PathConnected

/-! Real affine points of a hyperelliptic equation. Over a path-connected
nonnegative part of the base containing a branch point, the two square
root graphs join at that point. -/
open Polynomial Set

namespace KacLimitSet2611

def realAffineCurveOver (p : ℝ[X]) (J : Set ℝ) : Set (ℝ×ℝ) :=
  {z | z.1∈J ∧ z.2^2=p.eval z.1}

def realAffineHyperellipticCurve (p : ℝ[X]) : Set (ℝ×ℝ) :=
  realAffineCurveOver p univ

theorem isPathConnected_realAffineCurveOver (p : ℝ[X]) {J : Set ℝ}
    (hJ : IsPathConnected J) (hp : ∀ x∈J,0≤p.eval x)
    {a : ℝ} (ha : a∈J) (hRoot : p.IsRoot a) :
    IsPathConnected (realAffineCurveOver p J) := by
  let U (x : ℝ) := (x,Real.sqrt (p.eval x))
  let D (x : ℝ) := (x,-Real.sqrt (p.eval x))
  have hC := Real.continuous_sqrt.comp p.continuous
  have hU : Continuous U := continuous_id.prodMk hC
  have hD : Continuous D := continuous_id.prodMk hC.neg
  have ha₀ : p.eval a=0 := hRoot
  have hJoin : (U '' J ∩ D '' J).Nonempty := by
    refine ⟨(a,0),⟨a,ha,?_⟩,⟨a,ha,?_⟩⟩ <;> simp [U,D,ha₀]
  have hEq : realAffineCurveOver p J=U '' J ∪ D '' J := by
    ext z
    constructor
    · rintro ⟨hz,hq⟩
      have hSq : z.2^2=(Real.sqrt (p.eval z.1))^2 := hq.trans (Real.sq_sqrt (hp _ hz)).symm
      have hb : (z.2-Real.sqrt (p.eval z.1))*(z.2+Real.sqrt (p.eval z.1))=0 := by
        nlinarith only [hSq]
      rcases mul_eq_zero.mp hb with hb | hb
      · exact Or.inl ⟨z.1,hz,Prod.ext rfl (sub_eq_zero.mp hb).symm⟩
      · exact Or.inr ⟨z.1,hz,Prod.ext rfl (eq_neg_of_add_eq_zero_left hb).symm⟩
    · rintro (⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩)
      · exact ⟨hx,Real.sq_sqrt (hp x hx)⟩
      · exact ⟨hx,(neg_sq _).trans (Real.sq_sqrt (hp x hx))⟩
  rw [hEq]
  exact (hJ.image hU).union (hJ.image hD) hJoin

theorem realAffineHyperellipticCurve_component_of_branch_point
    (p : ℝ[X]) {a : ℝ} (ha : p.IsRoot a) :
    connectedComponentIn (realAffineHyperellipticCurve p) (a,0) =
      realAffineCurveOver p (connectedComponentIn {x : ℝ | 0≤p.eval x} a) := by
  let B := {x : ℝ | 0≤p.eval x}
  let A := realAffineHyperellipticCurve p
  let J := connectedComponentIn B a
  have hA : (a,0)∈A := ⟨mem_univ _,by simp [show p.eval a=0 from ha]⟩
  have haB : a∈B := by simp [B,show p.eval a=0 from ha]
  have haJ : a∈J := mem_connectedComponentIn haB
  have hJB : J⊆B := connectedComponentIn_subset B a
  apply Subset.antisymm
  · let K := connectedComponentIn A (a,0)
    have hKA : K⊆A := connectedComponentIn_subset A (a,0)
    have hCurve (z : ℝ×ℝ) (hz : z∈K) : z.2^2=p.eval z.1 := (hKA hz).2
    have hπB : Prod.fst '' K⊆B := by
      rintro x ⟨z,hz,rfl⟩
      change 0≤p.eval z.1
      rw [←hCurve z hz]
      positivity
    have hKC : IsPreconnected K := isPreconnected_connectedComponentIn
    have hPC : IsPreconnected (Prod.fst '' K) := hKC.image _ continuous_fst.continuousOn
    have hπ : Prod.fst '' K⊆J := hPC.subset_connectedComponentIn
      ⟨(a,0),mem_connectedComponentIn hA,rfl⟩ hπB
    exact fun z hz => ⟨hπ ⟨z,hz,rfl⟩,hCurve z hz⟩
  · have hJC : IsPreconnected J := isPreconnected_connectedComponentIn
    have hJ := hJC.convex.isPathConnected ⟨a,haJ⟩
    have hK := isPathConnected_realAffineCurveOver p hJ (fun _ hx => hJB hx) haJ ha
    exact hK.isConnected.isPreconnected.subset_connectedComponentIn
      ⟨haJ,hA.2⟩ (fun _ hz => ⟨mem_univ _,hz.2⟩)

end KacLimitSet2611
