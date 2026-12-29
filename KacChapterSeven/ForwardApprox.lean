import KacChapterSeven.ForwardCellMass
import KacSecondMomentLimitSet.SecondMomentForwardCellRepresentationAE

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from SecondMomentForwardCellRepresentationAE.lean. The stage law is quantified after the constants. -/
open Polynomial MeasureTheory Filter Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_forward_cell_representation
    {V : ℝ}
    {ε δ ρ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hρ : 0 ≤ ρ) (hρSmall : ρ ≤ 1 / 2000) :
    ∃ cut p : ℝ, 0 < cut ∧ 0 < p ∧ ∀ N₀ : ℕ, ∃ m₀ : ℕ+,
      ∀ r > 0, ∀ᶠ m : ℕ in atTop,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost V ν →
      ∀ Q, CoupledToGaussian ν Q → (∀ n ≥ N₀, Q.real (signedPrefixFailure rowSign cut n) ≤ p) →
      ExceptOn (Measure.infinitePi (fun _ : ℕ => Q)) r fun sample => ∀ b ≥ m,
        ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : Bool,
          ∃ F : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))), (F.card : ℝ) ≤ δ * dyadicLogScale b ∧
            ∀ j ∉ F, ∀ z ∈ closedRealTube
              (3 * Real.log (dyadicLogScale b) + (j.val : ℝ)) (3 * Real.log (dyadicLogScale b) + (j.val : ℝ) + 1) ρ,
              ‖(Complex.cosh z)⁻¹ * (kacPolynomial (geometricOriginalPath m₀ sample) n).eval₂ Complex.ofRealHom ((rowSign σ : ℂ) * Complex.tanh z) -
                gaussianComplexSechSeries (signedKacCoefficients (rowSign σ) (geometricGaussianPath m₀ sample)) z‖ ≤ ε := by
  classical
  obtain ⟨cut,p,hcut,hp,hR⟩ := stage_common_deleted_cell_representation (V := V) rowSign rowSign_abs (by norm_num : (0 : ℝ) ≤ 10) (half_pos hε) hδ hρ
    (show ρ ≤ 1 / 4 by linarith only [hρSmall])
  refine ⟨cut,p,hcut,hp,?_⟩
  intro N₀
  obtain ⟨m₀,hRep⟩ := hR N₀
  refine ⟨m₀,?_⟩
  intro r hr
  have hr' := half_pos hr
  have hSum : Summable (fun b => Real.exp (-dyadicLogScale b) + Real.exp (-(δ / 32 * dyadicLogScale b))) := by
    have h₀ : Summable (fun b => Real.exp (-dyadicLogScale b)) := by
      simpa only [neg_one_mul] using summable_dyadicLogScale_exp (by norm_num : (0 : ℝ) < 1)
    have h₁ : Summable (fun b => Real.exp (-(δ / 32 * dyadicLogScale b))) := by
      simpa only [neg_mul] using summable_dyadicLogScale_exp (show 0 < δ / 32 by positivity)
    exact h₀.add h₁
  obtain ⟨B,hB⟩ := eventually_atTop.mp ((eventually_forward_core_geometry m₀ hρSmall).and
    (eventually_ge_atTop (1 : ℕ)))
  filter_upwards [eventually_ge_atTop B,
    exceptOn_uniform (Ω := ℕ → Path × Path) (fun _ => by positivity) hSum hr',
    gaussian_forward_dyadic_core_approximation_late (half_pos hε) _ hr'] with m hm ht hg
  intro ν _ hν Q hCouple hPrefix
  letI : IsProbabilityMeasure Q := hCouple.1
  let R := Measure.infinitePi (fun _ : ℕ => Q)
  have hG := geometricGaussianPath_preserving hCouple.2.2 m₀
  specialize hRep ν hν Q hCouple hPrefix
  have hCommon : ExceptOn R (r / 2) fun sample => ∀ b ≥ m,
      ∀ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), ∀ σ : Bool,
        ∃ F : Finset (Fin (secondMomentCoreCellCount (dyadicLogScale b))), (F.card : ℝ) ≤ δ * dyadicLogScale b ∧
          ∀ j ∉ F, ∀ z ∈ closedRealTube
            (3 * Real.log (dyadicLogScale b) + (j.val : ℝ)) (3 * Real.log (dyadicLogScale b) + (j.val : ℝ) + 1) ρ,
            ‖(Complex.cosh z)⁻¹ *
              ((kacPolynomial (geometricOriginalPath m₀ sample) n).eval₂ Complex.ofRealHom ((rowSign σ : ℂ) * Complex.tanh z) -
                (kacPolynomial (geometricGaussianPath m₀ sample) n).eval₂ Complex.ofRealHom ((rowSign σ : ℂ) * Complex.tanh z))‖ ≤ ε / 2 := by
    apply ht
    intro b hbm
    obtain ⟨hGeom,hb⟩ := hB b (hm.trans hbm)
    obtain ⟨E, _hE, hP, hGood⟩ := hRep (b + 2) (secondMomentCoreCellCount (dyadicLogScale b))
      (3 * Real.log (dyadicLogScale b)) (dyadicLogScale b) hGeom.1 (dyadic_geometric_block_budget hb) hGeom.2.1 hGeom.2.2.1
    exact ⟨E, hP, fun sample hs n hn σ => hGood sample hs n (dyadic_geometric_degree_cover m₀ hn) σ⟩
  apply (hCommon.both (hg.pull hG)).imp (by linarith)
  rintro sample ⟨hCommonSample,hGaussianSample⟩ b hb n hn σ
  have hCommonB := hCommonSample b hb
  have hGaussianB := hGaussianSample b hb
  have hGeom := (hB b (hm.trans hb)).1
  obtain ⟨F, hF, hApprox⟩ := hCommonB n hn σ
  refine ⟨F, hF, ?_⟩
  intro j hj z hz
  have hBounds := closed_real_tube_coordinate_bounds hz
  have hx : 0 ≤ z.re := by linarith only [hBounds.1, hGeom.2.1, Nat.cast_nonneg (α := ℝ) j.val]
  have hy : |z.im| ≤ 1 / 4 := hBounds.2.2.trans (by linarith only [hρSmall])
  have hIndex : (j.val : ℝ) + 1 ≤ (secondMomentCoreCellCount (dyadicLogScale b) : ℝ) := by exact_mod_cast j.isLt
  have hRight : z.re ≤ gaussianCoreRight (dyadicLogScale b) := by linarith only [hBounds.2.1, hGeom.2.2.2.1, hIndex]
  have hTail := hGaussianB n hn (rowSign σ) (rowSign_abs σ) z hx hy hRight
  have hFinite := hApprox j hj z hz
  have hIdentity (A B S : ℂ) : A - S = (A - B) - (S - B) := by ring
  rw [hIdentity _ ((Complex.cosh z)⁻¹ *
    (kacPolynomial (geometricGaussianPath m₀ sample) n).eval₂ Complex.ofRealHom ((rowSign σ : ℂ) * Complex.tanh z))]
  rw [mul_sub] at hFinite
  exact (norm_sub_le _ _).trans ((add_le_add hFinite hTail).trans_eq (by ring))

end KacChapterSeven
