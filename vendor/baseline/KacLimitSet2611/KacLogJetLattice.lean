import KacLimitSet2611.KacLogJetVandermonde
import KacLimitSet2611.ExponentialCoefficientLaw

/-! Interlaced coefficient indices define disjoint blocks. Injectivity
preserves their joint independence as a single finite family. -/
open MeasureTheory ProbabilityTheory

namespace KacLimitSet2611

def kacLogJetLatticeIndex {k d : ℕ} (b s : ℕ) (p : Fin k × Fin d) : ℕ :=
  b+p.1.val+s*p.2.val

theorem kacLogJetLatticeIndex_injective {k d b s : ℕ} (hs : 0 < s) (hks : k ≤ s) :
    Function.Injective (kacLogJetLatticeIndex (k:=k) (d:=d) b s) := by
  intro p q he
  change b+p.1.val+s*p.2.val=b+q.1.val+s*q.2.val at he
  have h : p.1.val+s*p.2.val=q.1.val+s*q.2.val := by omega
  have hmod := congrArg (fun t => t%s) h
  change (p.1.val+s*p.2.val)%s=(q.1.val+s*q.2.val)%s at hmod
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (p.1.isLt.trans_le hks),Nat.mod_eq_of_lt (q.1.isLt.trans_le hks)] at hmod
  have hj : s*p.2.val=s*q.2.val := by omega
  exact Prod.ext (Fin.ext hmod) (Fin.ext (Nat.mul_left_cancel hs hj))

theorem iIndepFun_kacLogJetLattice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) {k d b s : ℕ} (hs : 0 < s) (hks : k ≤ s) :
    iIndepFun (fun p : Fin k × Fin d => ξ (kacLogJetLatticeIndex b s p)) μ :=
  hξ.precomp (kacLogJetLatticeIndex_injective hs hks)

theorem kacLogJetBlock_lattice_det_ne_zero {k d b s : ℕ} (hs : 0 < s) (hb : 0 < b)
    {t : ℝ} (ht : t≠0) (q₀ : ℕ) (r : Fin k) (a : Fin d → ℝ) (ha : ∀ i, a i≠0) :
    (kacLogJetBlock t q₀ (fun j => kacLogJetLatticeIndex b s (r,j)) a).det≠0 := by
  apply kacLogJetBlock_det_ne_zero ht _ _ _ ?_ ?_ ha
  · intro i j hij
    change b+r.val+s*i.val=b+r.val+s*j.val at hij
    exact Fin.ext (Nat.mul_left_cancel hs (by omega))
  · intro i
    unfold kacLogJetLatticeIndex
    omega

end KacLimitSet2611
