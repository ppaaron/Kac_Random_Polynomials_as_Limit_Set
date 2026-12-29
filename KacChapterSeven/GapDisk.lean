import KacChapterSeven.BandCut

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapDisk (L γ : ℝ) (k : ℕ) := 10 * Real.exp (2*upperSite L γ k)

theorem gap_site_lower {L γ : ℝ} (hL : 30 ≤ L) (hγ : 0 < γ)
    (hg : γ < L) (k : ℕ) :
    0 < lowerSite L γ k ∧ lowerSite L γ k ≤ upperSite L γ k := by
  have := width_pos k
  have := gapStart_pos hL k
  rw [site_length]
  exact ⟨by unfold lowerSite; positivity, le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hg.le)) (width_pos k).le)⟩

theorem disk_big {L γ : ℝ} (hL : 30 ≤ L) (hγ : 0 < γ) (hg : γ < L) (k : ℕ) :
    1 < gapDisk L γ k := by
  obtain ⟨hp,hq⟩ := gap_site_lower hL hγ hg k
  unfold gapDisk
  linarith only [Real.one_le_exp (show 0 ≤ 2*upperSite L γ k by linarith)]

theorem gapDisk_envelope {m b : Path} {L γ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hγ : 0 < γ) (hg : γ < L) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ k in atTop, ∀ N, moderate (gapDisk L γ k) (byDegree b w) N := by
  letI := (inward_heavy hp hL).1
  have he := ae_coefficient_envelope (inward_heavy hp hL).2.2.1
  filter_upwards [(byDegree_preserving hp hL).quasiMeasurePreserving.ae he] with w hw
  obtain ⟨B,hB⟩ := eventually_atTop.mp hw
  have ht : Tendsto (fun k => γ*width k) atTop atTop := width_growth.const_mul_atTop hγ
  filter_upwards [ht.eventually (eventually_ge_atTop (((B:ℝ)+1)^3))] with k hk
  have hp' := gapStart_pos hL k
  have hq := (gap_site_lower hL hγ hg k).2
  unfold lowerSite at hq
  have ha := (disk_big hL hγ hg k).le
  have hb : ((B:ℝ)+1)^3 ≤ gapDisk L γ k := by
    unfold gapDisk
    linarith only [hk,hp',hq,Real.add_one_le_exp (2*upperSite L γ k),Real.exp_pos (2*upperSite L γ k)]
  intro N p _
  rcases le_total p B with h'|h'
  · apply (hB B le_rfl p (by omega)).trans
    exact hb.trans (le_mul_of_one_le_right (zero_le_one.trans ha) (one_le_pow₀ (by simp)))
  · exact (hB p h' p (by omega)).trans (le_mul_of_one_le_left (by positivity) ha)

theorem slowRadius_exp (q : ℝ) :
    slowRadius (10 * Real.exp (2*q)) = 1 - Real.exp (-2*q)/2 := by
  rw [slowRadius,neg_mul,Real.exp_neg]
  ring

theorem disk_inclusion {q u : ℝ} (hu : |u| ≤ q) :
    let r := slowRadius (10 * Real.exp (2*q))
    r ∈ Icc 0 r ∧ |Real.tanh u| ≤ r^2 := by
  dsimp only
  rw [slowRadius_exp]
  have h := abs_tanh_le_one_sub_exp hu
  exact ⟨⟨by linarith only [h,abs_nonneg (Real.tanh u)],le_rfl⟩,
    by nlinarith only [h,sq_nonneg (Real.exp (-2*q))]⟩

end KacChapterSeven
