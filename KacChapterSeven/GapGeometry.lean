import KacChapterSeven.GapSign

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapLow (m : Path) (k : ℕ) := layerPoint m (firstLayer k + (k+1))
def gapHigh (m : Path) (k : ℕ) := layerPoint m (firstLayer (k+1))
def gapAnnulus (m : Path) (k : ℕ) := {x : ℝ | |x| ∈ Ioo (gapLow m k) (gapHigh m k)}

theorem gap_subset {m : Path} (hm : ∀ i, 2 ≤ m i) (k : ℕ) :
    gapAnnulus m k ⊆ gapRegion m := by
  intro x hx
  have h : gapHigh m k ≤ 1 := by
    have hp : 0 < m (firstLayer (k+1)) := by linarith [hm (firstLayer (k+1))]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  exact ⟨hx.2.le.trans h,k,hx.1.le,hx.2.le⟩

theorem gap_disjoint {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (S : Set ℕ) : S.PairwiseDisjoint (gapAnnulus m) := by
  have he (i j : ℕ) (hij : i < j) : Disjoint (gapAnnulus m i) (gapAnnulus m j) := by
    have hu : gapHigh m i ≤ gapLow m j := layerPoint_mono hp hL
      ((first_strict.monotone hij).trans (Nat.le_add_right _ _))
    exact disjoint_left.mpr fun _ hi hj => (hi.2.trans_le hu).not_ge hj.1.le
  intro i _ j _ hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact he _ _ h
  · exact (he _ _ h).symm

theorem tanh_deficit (t : ℝ) : 1-Real.tanh t ≤ 2*Real.exp (-2*t) := by
  rw [Real.tanh_eq,sub_div' (by positivity),mul_comm (2:ℝ)]
  have hpos : 0<Real.exp t+Real.exp (-t) := by positivity
  apply (div_le_iff₀ hpos).mpr
  have he : Real.exp (-2*t)*Real.exp t=Real.exp (-t) := by
    rw [←Real.exp_add]; congr 1; ring
  nlinarith only [he,mul_nonneg (Real.exp_pos (-2*t)).le (Real.exp_pos (-t)).le]

theorem layer_deficit {m : Path} {i : ℕ} (hm : 2 ≤ m i) :
    layerPoint m i ≤ 1 - (1/m i)/2 := by
  have hpos : 0 < m i := by linarith
  rw [layerPoint,Real.exp_neg,← one_div]
  apply (one_div_le_one_div_of_le (by positivity : 0 < 1/m i + 1)
    (Real.add_one_le_exp _)).trans
  field_simp
  linarith

theorem gap_sites {m b : Path} {L γ : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (hγ : 0 < γ) :
    ∀ᶠ k in atTop, ∀ u ∈ Icc (lowerSite L γ k) (upperSite L γ k),
      Real.tanh u ∈ Icc (gapLow m k) (gapHigh m k) := by
  have ht := (width_growth.const_mul_atTop hγ).eventually (eventually_ge_atTop 2)
  filter_upwards [ht] with k hk
  intro u hu
  have hm := all_scales hp (by linarith)
  constructor
  · apply le_trans (layer_deficit (hm (firstLayer k+(k+1))))
    rw [gap_scale hp,one_div,← Real.exp_neg]
    have he : 4 * Real.exp (-2*u) ≤ Real.exp (-gapStart L k) := by
      have hh : 4 ≤ Real.exp (2*γ*width k) := by
        linarith only [hk,Real.add_one_le_exp (2*γ*width k)]
      apply le_trans (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le)
      rw [← Real.exp_add,Real.exp_le_exp]
      have hv := hu.1
      unfold lowerSite at hv
      linarith
    linarith only [he,tanh_deficit u]
  · rw [gapHigh,layerPoint,cluster_time_eq hp,one_div,← Real.exp_neg]
    apply le_trans _ (Real.one_sub_le_exp_neg _)
    have hv := hu.2
    unfold upperSite at hv
    have he : Real.exp (-clusterTime L (k+1)) ≤ Real.exp (-2*upperSite L γ k) := by
      rw [Real.exp_le_exp,upperSite]
      linarith only [hk]
    have hl : 0 ≤ u := by
      apply le_trans _ hu.1
      unfold lowerSite
      have := gapStart_pos hL k
      have := width_pos k
      positivity
    exact (le_abs_self _).trans ((abs_tanh_le_one_sub_exp
      (by rw [abs_of_nonneg hl]; exact hu.2)).trans (sub_le_sub_left he _))

end KacChapterSeven
