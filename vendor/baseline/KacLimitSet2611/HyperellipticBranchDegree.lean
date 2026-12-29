import KacLimitSet2611.RealHyperellipticInfinityChart

/-! The finite simple complex roots and the odd-degree infinity point
give the branch-count arithmetic for a double cover. -/
open Polynomial

namespace KacLimitSet2611

theorem complexRootCount_of_separable_realPolynomial {p : ℝ[X]} (hp : p.Separable) :
    (p.map Complex.ofRealHom).roots.toFinset.card=p.natDegree := by
  have hs : (p.map Complex.ofRealHom).Separable := hp.map
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hs)]
  exact IsAlgClosed.card_roots_map_eq_natDegree_of_injective p Complex.ofReal_injective

theorem hyperelliptic_branch_degree_arithmetic {p : ℝ[X]} (hp : p.Separable)
    (hD : 0<p.natDegree) :
    (p.map Complex.ofRealHom).roots.toFinset.card+p.natDegree%2 =
      2*((p.natDegree-1)/2+1) := by
  rw [complexRootCount_of_separable_realPolynomial hp]
  omega

end KacLimitSet2611
