import KacChapterSeven.GapBands

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem width_damped {γ : ℝ} (hg : 0 < γ) :
    Tendsto (fun k => width k ^ 2 * Real.exp (-(γ*width k))) atTop (𝓝 0) := by
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    (width_growth.const_mul_atTop hg)).div_const (γ^2)
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards with k
  dsimp only [Function.comp_def]
  field_simp

theorem band_energy_bound {L : ℝ} (hL : 30 ≤ L) (γ : ℝ) (k : ℕ) :
    bandLeft L k * (2*Real.exp (-lowerSite L γ k))^2 ≤
      8 * Real.exp (-(γ*width k))^2 := by
  apply le_trans (mul_le_mul_of_nonneg_right (bandLeft_size hL k) (sq_nonneg _))
  rw [mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul]
  have he : Real.exp (gapStart L k) * Real.exp (↑(2:ℕ) * -lowerSite L γ k) =
      Real.exp (↑(2:ℕ) * -(γ*width k)) := by
    rw [← Real.exp_add,lowerSite]
    congr 1
    push_cast
    ring
  rw [← he]
  exact le_of_eq (by ring)

theorem band_moment_bound {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (γ : ℝ) (k : ℕ) :
    (third (gapLaw m b k) + third (gaussianReal 0 1)) * (4 * Real.exp (-lowerSite L γ k)) ≤
      32 * (width k ^ 2 * Real.exp (-(γ*width k))) +
      36 * third (gaussianReal 0 1) * Real.exp (-(γ*width k)) := by
  have ht := (gapLaw_moments hp hL k).2.2.2
  apply le_trans (mul_le_mul_of_nonneg_right (add_le_add_left ht _) (by positivity))
  have he : Real.exp (gapStart L k/2) * Real.exp (-lowerSite L γ k) =
      Real.exp (-(γ*width k)) := by
    rw [← Real.exp_add,lowerSite]
    congr 1
    ring
  have hq : Real.exp (-lowerSite L γ k) ≤ Real.exp (-(γ*width k)) := by
    rw [Real.exp_le_exp,lowerSite]
    linarith only [gapStart_pos hL k]
  have := third_nonneg (gaussianReal 0 1)
  unfold gapHeight
  linear_combination 32 * width k ^ 2 * he +
    36 * third (gaussianReal 0 1) * hq

theorem gap_array_ready {m b : Path} {L γ δ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hg : 0 < γ) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ArrayReady (gapLaw m b k) (bandLeft L k) (bandRight L γ k)
      (lowerSite L γ k) (upperSite L γ k) δ := by
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp (width_growth.const_mul_atTop hg)
  have ht := ((width_damped hg).const_mul 32).add
    (he.const_mul (36*third (gaussianReal 0 1)))
  have hu := (((he.pow 2).const_mul 8).add (he.pow 2)).const_mul 2
  norm_num only [mul_zero,zero_add,zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true] at ht hu
  filter_upwards [ht.eventually (ge_mem_nhds hδ),hu.eventually (ge_mem_nhds hδ)] with k hk hv
  obtain ⟨h₁,h₂,h₃,_⟩ := gapLaw_moments hp hL k
  refine ⟨h₁,h₂,h₃,(band_moment_bound hp hL γ k).trans hk,γ*width k,?_,?_⟩
  · exact (show γ*width k ≤ Real.exp (γ*width k) by
      linarith only [Real.add_one_le_exp (γ*width k)]).trans (band_decay L γ k)
  · exact le_trans (mul_le_mul_of_nonneg_left (add_le_add_left (band_energy_bound hL γ k) _)
      (by norm_num)) hv

end KacChapterSeven
