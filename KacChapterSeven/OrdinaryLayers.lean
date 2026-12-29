import KacChapterSeven.RetainedPairs

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def pairRate (L : ℝ) := rho L * Real.log 2
def lastCluster (L : ℝ) := pairBlocks (pairRate L)

theorem pairRate_bounds {L : ℝ} (hL : 30 ≤ L) : 0 < pairRate L ∧ 1.998*pairRate L ≤ 1 := by
  obtain ⟨hp,hh⟩ := rho_bounds hL
  have ht : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold pairRate
  refine ⟨mul_pos hp ht,?_⟩
  linarith only [hh,mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 1 by
    linarith [Real.log_two_lt_d9]) hp.le]

theorem layer_cutoff {L : ℝ} (hL : 30 ≤ L) :
    ∀ᶠ v : ℕ in atTop, 0 < lastCluster L v ∧
      (lastCluster L v:ℝ) ≤ Real.sqrt v ∧ clusterTime L (lastCluster L v) ≤ dyadicLogScale v := by
  obtain ⟨hp,hu⟩ := pairRate_bounds hL
  filter_upwards [(pairBlocks_growth hp).eventually (eventually_ge_atTop 2000)] with v hv
  refine ⟨by unfold lastCluster; omega,?_,?_⟩
  · exact (Nat.floor_le (Real.sqrt_nonneg _)).trans (Real.sqrt_le_sqrt
      (show 1.998*pairRate L*v ≤ (v:ℝ) by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg v)))
  let H := pairBlocks (pairRate L) v
  have hh : 2000 ≤ (H:ℝ) := by exact_mod_cast hv
  have h₁ : 4.1+4*L > 0 := by linarith
  have hr : (4.1+4*L)*rho L = 1 := by
    unfold rho
    rw [add_comm (4.1:ℝ),mul_inv_cancel₀ (by linarith)]
  have h₂ : (4.1+4*L)*(H:ℝ)^2 ≤ 1.998*Real.log 2*v := by
    have hc : (4.1+4*L)*(1.998*pairRate L*v) = 1.998*Real.log 2*v := by
      unfold pairRate
      linear_combination 1.998 * Real.log 2 * (v:ℝ) * hr
    exact (mul_le_mul_of_nonneg_left (pairBlocks_estimate hp v).1 h₁.le).trans_eq hc
  rw [dyadicLogScale_eq,clusterTime]
  have h₃ : 4.1+4*L ≥ 1 := by linarith
  have h₄ : 2000*(H:ℝ) ≤ (H:ℝ)^2 := by nlinarith only [hh]
  change 4.1 + _ * (H:ℝ) * ((H:ℝ)+1) ≤ _
  linarith only [h₂,mul_le_mul_of_nonneg_left h₄ h₁.le,
    mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg H),hh]

def ReliableColumns (m : Path) (G : ℕ → Set MarkColumns) (d : ℕ) :=
  (∀ i, MeasurableSet (G i)) ∧ ColumnLocal G ∧
  ∀ k i, i ∈ retained d k → (columns m).real (G i)ᶜ ≤ 0.037 ∧
    (columns m).real (G (i+1))ᶜ ≤ 0.037

def witnesses (L : ℝ) (G : ℕ → Set MarkColumns) (d v : ℕ) (w : MarkColumns) :=
  ∑ k ∈ Finset.range (lastCluster L v), clusterWitness G (retained d k) w

theorem ordinary_layer_lower {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) {d : ℕ} {G : ℕ → Set MarkColumns} (hg : ReliableColumns m G d) :
    ∀ᵐ w ∂columns m, ∀ᶠ v : ℕ in atTop, 1.34*rho L*dyadicLogScale v ≤ witnesses L G d v w := by
  have hm := all_scales hp (by linarith)
  have hr := (pairRate_bounds hL).1
  have hi := cluster_witness_indep hm hg.1 hg.2.1 (retained_in_block d)
  have h := ordinary_witness_ae hm (H := lastCluster L) (by norm_num : (0:ℝ) < 1) hr
    (G := fun _ => G) (R := fun _ => retained d) (by
      filter_upwards [layer_cutoff hL,retained_count d hr] with v hv he
      rw [one_mul]
      refine ⟨hv.1,hv.2.1,hg.1,hi,fun k hk => ?_,he⟩
      exact ⟨(retained_bound d k).1.trans hk.le,hg.2.2 k⟩)
  filter_upwards [h] with w hw
  filter_upwards [hw] with v hv
  rw [dyadicLogScale_eq,show 1.34*rho L*((v:ℝ)*Real.log 2) =
    1.34*pairRate L*v by unfold pairRate; ring]
  exact hv

end KacChapterSeven
