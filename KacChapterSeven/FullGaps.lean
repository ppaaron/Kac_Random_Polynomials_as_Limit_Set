import KacChapterSeven.GapRoots

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem gap_rates {L d : ℝ} (hL : 30 ≤ L) (hd : d < 2*L*(1/π)) :
    ∃ γ ∈ Ioo (0:ℝ) L, ∃ c ∈ Ioo (0:ℝ) (1/π), d < 2*(L-γ)*c := by
  have hg : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ),
      t ∈ Ioo (0:ℝ) L ∧ (1/π - t) ∈ Ioo (0:ℝ) (1/π) ∧ d < 2*(L-t)*(1/π-t) := by
    have hc : Continuous (fun t : ℝ => 2*(L-t)*(1/π-t)) := by fun_prop
    have ht := (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
      (lt_mem_nhds (show d < 2*(L-0)*(1/π-0) by simpa using hd))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show 0 < L by linarith)),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/π by positivity)),ht] with t h₁ h₂ h₃ h
    exact ⟨⟨h₁,h₂⟩,⟨sub_pos.mpr h₃,sub_lt_self _ h₁⟩,h⟩
  obtain ⟨γ,hγ,hc,h⟩ := hg.exists
  exact ⟨γ,hγ,_,hc,h⟩

theorem full_gaps {m b : Path} {L d : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hd : d < 2*L*(1/π)) :
    ∀ᵐ w ∂tableLaw m, ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, m (firstLayer H) ≤ n →
      d * (H:ℝ)^2 ≤ (realRootCount (kacPolynomial (byDegree b w) n) (gapRegion m):ℝ) := by
  have hm := all_scales hp (by linarith)
  obtain ⟨γ,⟨hγ,hg⟩,c,⟨hc,hc'⟩,hd'⟩ := gap_rates hL hd
  obtain ⟨h,hh,a,ha,ht⟩ := gap_average hp hL hγ hg hc hc' hd'
  filter_upwards [ht,band_signs hp hL hγ hg ha] with w hw hs
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hs.and (gap_sites hp hL hγ))
  filter_upwards [hw K] with H hH
  intro n hn
  let P := kacPolynomial (byDegree b w) n
  have hr := count_many_lower (P := P) (S := Finset.Ico K H)
    (fun i _ => gap_subset hm i) (gap_disjoint hp hL _)
  apply hH.trans
  apply le_trans _ (Nat.cast_le (α := ℝ) |>.mpr hr)
  rw [Nat.cast_sum]
  apply Finset.sum_le_sum
  intro k hk
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Ico.mp hk
  obtain ⟨h₁,h₂⟩ := hK k hk₁
  have hdg := (sixty_mono hp hL (first_strict.monotone hk₂)).trans hn
  exact tally_roots (J := slots L γ h k) (h₁ n hdg) (gap_site_lower hL hγ hg k).1
    (fun _ hj => site_range hg hh hj) (sites_increasing _ _ hh _) h₂

end KacChapterSeven
