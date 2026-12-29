import KacChapterSeven.EndRegions

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem dyadic_span_count (s : Finset ℕ) {D : ℝ} (hd : 1 ≤ D)
    (hh : ∀ j ∈ s, ∀ k ∈ s, (2:ℝ)^j ≤ D*2^k) :
    (s.card:ℝ) ≤ 1+2*Real.log D := by
  have hl := Real.log_nonneg hd
  by_cases hs : s.Nonempty
  · let j := s.max' hs
    let k := s.min' hs
    have hu := hh j (s.max'_mem hs) k (s.min'_mem hs)
    have hv := Real.log_le_log (by positivity) hu
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hv
    have h₀ : k ≤ j := s.min'_le _ (s.max'_mem hs)
    have ha : s ⊆ Finset.Icc k j :=
      fun i hi => Finset.mem_Icc.mpr ⟨s.min'_le _ hi,s.le_max' _ hi⟩
    have hb := Finset.card_le_card ha
    rw [Nat.card_Icc] at hb
    have hc : (s.card:ℝ)+(k:ℝ) ≤ (j:ℝ)+1 := by
      exact_mod_cast (show s.card+k ≤ j+1 by omega)
    have hk : (k:ℝ) ≤ j := by exact_mod_cast h₀
    linarith only [hc,hv,mul_nonneg (sub_nonneg.mpr hk)
      (show 0 ≤ Real.log 2-1/2 by linarith only [Real.log_two_gt_d9])]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.card_empty,Nat.cast_zero]
    positivity

theorem annulus_power_le {n k : ℕ} {ρ : ℝ} (hr : 0 < ρ) (hn : 3 ≤ n)
    (hk : inAnnulusRange n k ρ) : (2:ℝ)^k ≤ n := by
  have hc : (1:ℝ) ≤ gridCap ρ n := by exact_mod_cast gridCap_pos hr hn
  have h' := Nat.ceil_le.mp hk.2.2
  push_cast at h'
  linarith only [h',hk.1,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (2:ℝ)^k)]

theorem end_card {n : ℕ} {ρ : ℝ} (hr : 0 < ρ) (hn : 3 ≤ n) (hl : 1 ≤ Real.log (Real.log n)) :
    ((endIndices n ρ).card:ℝ) ≤ 52*Real.log (Real.log n) := by
  classical
  let T := Real.log n
  have ht : 1 ≤ T := (row_depth hn).1
  let S := endIndices n ρ
  let P := fun k : ℕ => (n:ℝ) ≤ 2*T^4*2^k
  have h₁ : ((S.filter P).card:ℝ) ≤ 1+2*Real.log (2*T^4) := by
    apply dyadic_span_count _ (by linarith only [one_le_pow₀ ht (n:=4)])
    intro j hj k hk
    exact (annulus_power_le hr hn (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2.1).trans
      (Finset.mem_filter.mp hk).2
  have h₂ : ((S.filter (fun k => ¬P k)).card:ℝ) ≤ 1+2*Real.log (4*T^12) := by
    apply dyadic_span_count _ (by linarith only [one_le_pow₀ ht (n:=12)])
    intro j hj k _
    obtain ⟨hs,hp⟩ := Finset.mem_filter.mp hj
    have ha := (Finset.mem_filter.mp hs).2.2.resolve_left hp
    exact ha.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at h₁ h₂
  have he := congrArg Nat.cast (α:=ℕ) (β:=ℝ) (Finset.card_filter_add_card_filter_not (s:=S) P)
  push_cast at h₁ h₂ he
  change (S.card:ℝ) ≤ 52*Real.log T
  change 1 ≤ Real.log T at hl
  linarith only [h₁,h₂,he,hl,Real.log_le_self (by norm_num : (0:ℝ) ≤ 2),
    Real.log_le_self (by norm_num : (0:ℝ) ≤ 4)]

end KacChapterSeven
