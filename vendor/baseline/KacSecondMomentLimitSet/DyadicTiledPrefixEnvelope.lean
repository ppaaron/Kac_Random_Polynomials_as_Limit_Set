import KacSecondMomentLimitSet.DyadicPrefixCertificateApply

set_option autoImplicit false

open Finset KacLimitSet2611
open scoped BigOperators

namespace KacSecondMomentLimitSet

theorem dyadic_tiled_prefix_envelope {β : Bool → ℝ} {k S B : ℕ} (hS : 1 ≤ S)
    {H : ℝ} {ξ : ℕ → ℝ}
    (hEach : ∀ i : Fin B, DyadicUnitPrefixEnvelope β (k+S*i.val) S H ξ)
    {j : ℕ} (hj₀ : k ≤ j) (hj₁ : j < k+S*B) (t : Bool) (n : ℕ) (hn : n ≤ 2^j) :
    |∑ l ∈ range n, β t^(2^j+l)*ξ (2^j+l)| ≤ H*Real.sqrt (((2^j : ℕ) : ℝ)+1) := by
  have hSpos : 0 < S := by omega
  have hDiv : (j-k)/S < B := (Nat.div_lt_iff_lt_mul hSpos).mpr (by rw [Nat.mul_comm]; omega)
  have hMod : (j-k)%S < S := Nat.mod_lt _ hSpos
  have hIndex : k+S*((j-k)/S)+(j-k)%S = j := by
    have h := Nat.mod_add_div (j-k) S
    omega
  have h := hEach ⟨(j-k)/S,hDiv⟩ ((j-k)%S) hMod t n
  dsimp only [Fin.val_mk] at h
  rw [hIndex] at h
  exact h hn

theorem dyadic_tiled_prefix_certificates {β : Bool → ℝ} {k S B : ℕ} (hS : 1 ≤ S)
    {H : ℝ} {ξ : ℕ → ℝ}
    (hEach : ∀ i : Fin B, DyadicUnitPrefixCertificate β (k+S*i.val) S H
      (lagBandVector (2^(k+S*i.val)) (dyadicLagBandLength (k+S*i.val) S) ξ)) :
    ∀ j ∈ Finset.Ico k (k+S*B), ∀ t : Bool, ∀ n ≤ 2^j,
      |∑ l ∈ range n, β t^(2^j+l)*ξ (2^j+l)| ≤ H*Real.sqrt (((2^j : ℕ) : ℝ)+1) := by
  intro j hj t n hn
  exact dyadic_tiled_prefix_envelope hS (fun i => dyadic_unit_prefix_certificate_apply hS (hEach i))
    (mem_Ico.mp hj).1 (mem_Ico.mp hj).2 t n hn

end KacSecondMomentLimitSet
