import KacChapterSeven.AnnulusFamily

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def shortAnnuli (n : ℕ) (σ : Bool → ℝ) (δ ρ : ℝ) :=
  {ξ : Path | ∃ S ⊆ annulusFamily n ρ, (S.card:ℝ)*Real.log (Real.log n) ≤ δ*Real.log n ∧
    ρ*Real.log n ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount (fun d i => (σ d)^i) ξ n s:ℝ)}

theorem shortAnnuli_subset (n : ℕ) (σ : Bool → ℝ) (δ ρ : ℝ) :
    shortAnnuli n σ δ ρ ⊆ ⋃ j : Fin 1024,
      shortSet n σ (shallowMicrocellFactor j) δ (ρ/1024) (annulusFamily n ρ) := by
  rintro ξ ⟨S,hS,hsize,hcount⟩
  let α := fun (d : Bool) (i : ℕ) => (σ d)^i
  let T := Real.log n
  have hRoots := sum_log_annulus_roots_le_microcell_sums S ξ α n
  have hRootsReal : (∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)) ≤
      ∑ j : Fin 1024, ∑ s ∈ S,
        (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ) := by
    dsimp only [dyadicShallowAnnulusCount]
    exact_mod_cast hRoots
  have hSum : (∑ _j : Fin 1024, (ρ / 1024) * T) ≤
      ∑ j : Fin 1024, ∑ s ∈ S,
        (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      show (1024 : ℝ) * ((ρ / 1024) * T) = ρ * T by ring] using hcount.trans hRootsReal
  obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty : (Finset.univ : Finset (Fin 1024)).Nonempty) hSum
  exact Set.mem_iUnion.mpr ⟨j,S,hS,hsize,hj⟩

theorem short_annuli_tail {m b : Path} {L ρ D : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hr : 0 < ρ) (hd : 0 < D) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (σ : Bool → ℝ), (∀ i, |σ i| = 1) →
      (iidCoefficientMeasure (inwardLaw m b)).real (shortAnnuli n σ δ ρ) ≤ (n:ℝ)^(-D) := by
  obtain ⟨δ,hδ,ht⟩ := short_set_tail hp hL (by positivity : 0 < ρ/1024)
    (by positivity : 0 < D+1) (by norm_num : (0:ℝ) ≤ 10)
  letI := (inward_heavy hp hL).1
  refine ⟨δ,hδ,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1024] with n hn hn'
  intro σ hσ
  have h₀ : 3 ≤ n := by omega
  let E := fun j => shortSet n σ (shallowMicrocellFactor j) δ (ρ/1024) (annulusFamily n ρ)
  apply (measureReal_mono (shortAnnuli_subset n σ δ ρ)).trans
  apply (measureReal_iUnion_fintype_le E).trans
  apply (Finset.sum_le_card_nsmul _ _ ((n:ℝ)^(-(D+1)))
    (fun j _ => hn _ _ (annulus_grid h₀ hr j) (annulus_card h₀ ρ) σ hσ)).trans
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,
    show -(D+1) = -D-1 by ring,Real.rpow_sub_one (by positivity : (n:ℝ) ≠ 0)]
  have h : (1024:ℝ) ≤ n := by exact_mod_cast hn'
  rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq (mul_comm _ _)

end KacChapterSeven
