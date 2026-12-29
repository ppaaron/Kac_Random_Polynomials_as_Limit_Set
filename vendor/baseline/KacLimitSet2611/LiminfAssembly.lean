import Mathlib

/-! Deterministic lower-limit assembly. Eventual lower boundedness and the
coboundedness needed by real liminf are derived, not silently assumed. -/

open Filter
open scoped Topology

namespace KacLimitSet2611

theorem liminf_eq_of_lower_tendsto_frequent_eq {a b : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hle : ∀ᶠ n in atTop, a n ≤ b n)
    (heq : ∃ᶠ n in atTop, b n = a n) : liminf b atTop = c := by
  have hlower : ∀ᶠ n in atTop, c - 1 ≤ b n := by
    filter_upwards [ha.eventually (eventually_gt_nhds (by linarith : c - 1 < c)), hle]
      with n hn hnle
    exact hn.le.trans hnle
  have hb : IsBoundedUnder (· ≥ ·) atTop b := ⟨c - 1, hlower⟩
  have hfreq (d : ℝ) (hd : c < d) : ∃ᶠ n in atTop, b n ≤ d := by
    exact (heq.and_eventually (ha.eventually (eventually_lt_nhds hd))).mono
      (fun n hn => by rw [hn.1]; exact hn.2.le)
  have hco : IsCoboundedUnder (· ≥ ·) atTop b :=
    IsCoboundedUnder.of_frequently_le (hfreq (c + 1) (by linarith))
  apply le_antisymm
  · exact le_of_forall_gt_imp_ge_of_dense (fun d hd => liminf_le_of_frequently_le (hfreq d hd) hb)
  · apply le_of_forall_lt_imp_le_of_dense
    intro d hd
    apply le_liminf_of_le hco
    filter_upwards [ha.eventually (eventually_gt_nhds hd), hle] with n hn hnle
    exact hn.le.trans hnle

theorem frequently_eq_of_subsequence_eq {a b : ℕ → ℝ} {ν : ℕ → ℕ}
    (hν : StrictMono ν) (heq : ∀ k, b (ν k) = a (ν k)) :
    ∃ᶠ n in atTop, b n = a n := by
  apply frequently_atTop.mpr
  intro N
  exact ⟨ν N, hν.id_le N, heq N⟩

theorem liminf_eq_of_lower_tendsto_subsequence_eq {a b : ℕ → ℝ} {c : ℝ}
    (ha : Tendsto a atTop (𝓝 c)) (hle : ∀ᶠ n in atTop, a n ≤ b n)
    {ν : ℕ → ℕ} (hν : StrictMono ν) (heq : ∀ k, b (ν k) = a (ν k)) :
    liminf b atTop = c :=
  liminf_eq_of_lower_tendsto_frequent_eq ha hle (frequently_eq_of_subsequence_eq hν heq)

theorem liminf_eq_zero_of_nonneg_frequent_zero {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 ≤ b n) (hz : ∃ᶠ n in atTop, b n = 0) :
    liminf b atTop = 0 :=
  liminf_eq_of_lower_tendsto_frequent_eq tendsto_const_nhds hb hz

theorem liminf_eq_zero_of_nonneg_subsequence_zero {b : ℕ → ℝ}
    (hb : ∀ᶠ n in atTop, 0 ≤ b n) {ν : ℕ → ℕ} (hν : StrictMono ν)
    (hz : ∀ k, b (ν k) = 0) : liminf b atTop = 0 :=
  liminf_eq_zero_of_nonneg_frequent_zero hb (frequently_eq_of_subsequence_eq hν hz)

end KacLimitSet2611
