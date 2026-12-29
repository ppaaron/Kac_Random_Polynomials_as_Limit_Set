import KacChapterSeven.StageConditional
import KacSecondMomentLimitSet.SecondMomentThresholdTail
import KacSecondMomentLimitSet.SecondMomentMicrocellExcess
import KacSecondMomentLimitSet.SecondMomentMicrocellLargeCount
import KacSecondMomentLimitSet.SecondMomentAnnulusCountTail

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/- Adapted from SecondMomentThresholdTail.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_admissible_threshold_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ B ≥ 0, ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H ≥ 512,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ (S : Finset (Bool × ℕ)) (n C : ℕ) (t : Bool × ℕ → ℝ) (T : ℝ),
      4 * B + 18 ≤ T →
      (∀ s ∈ S, 0 < t s) → (∀ s ∈ S, t s ≤ T₀) →
      (∀ s ∈ S, 1 ≤ t s * (2 : ℝ) ^ s.2 ∧ t s * (2 : ℝ) ^ s.2 ≤ 2) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (C : ℝ)⌉₊ ≤ n + 1) →
      ∀ w : S → Fin (C + 1), (∀ s : S, w s = 0 ∨ H ≤ ((w s).val : ℝ)) →
      (iidCoefficientMeasure ν).real {ξ |
        (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T ∧
        (∀ s : S, (w s).val ≤ shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (t s) / 2) ∧
        (∀ s : S, 0 < (w s).val → amplitudeFilterAdmissible L ε n (w s).val (t s) ξ)} ≤
          Real.exp (-(Λ * ∑ s : S, ((w s).val : ℝ))) := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := stage_joint_shallow_root_bound_on_good_data hW α hα
  refine ⟨L, ε, hL, hε, ?_⟩
  intro B hB Λ hΛ
  obtain ⟨T₀, hT₀, H, hH, hRoot⟩ := hBackend Λ hΛ
  refine ⟨T₀, hT₀, H, hH, ?_⟩
  intro ν _ hν S n C t T hT ht htT hDyadic hScales hCut w hW
  specialize hRoot ν hν
  let F := activeThresholdRows S w
  let h := positiveThresholdHeight S w
  have hFS : F ⊆ S := activeThresholdRows_subset S w
  have hCeilMin (r : S) : w r = 0 ∨ ⌈H⌉₊ ≤ (w r).val := by
    rcases hW r with hz | hLarge
    · exact Or.inl hz
    · exact Or.inr (Nat.ceil_le.mpr hLarge)
  have hLarge (s : Bool × ℕ) (hs : s ∈ F) : H ≤ (h s : ℝ) :=
    (Nat.le_ceil H).trans (Nat.cast_le.mpr
      (positiveThresholdHeight_active_ge_baseline S w (fun _ => ⌈H⌉₊) hCeilMin hs))
  have hCut' (s : Bool × ℕ) (hs : s ∈ F) : ⌈16 * (2 : ℝ) ^ s.2 * (h s : ℝ)⌉₊ ≤ n + 1 := by
    refine (Nat.ceil_mono ?_).trans (hCut s (hFS hs))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (positiveThresholdHeight_active_le_cap S w hs)) (by positivity)
  have hCover : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt (n + 1).lt_two_pow_self
  have hBound := hRoot F h (fun _ => n) t (n + 1) (positiveThresholdHeight_positive S w) hLarge
    (fun s hs => ht s (hFS hs)) (fun s hs => htT s (hFS hs))
    (fun s hs => hDyadic s (hFS hs)) hCut' (fun _ _ => hCover)
  have hSub := amplitude_threshold_event_subset_good_data (ε := ε) (zero_lt_one.trans_le hL) hB hT S α n C t w
    ht hScales (fun s hs => (hDyadic s hs).2)
  refine (measureReal_mono hSub).trans (hBound.trans_eq ?_)
  rw [sum_positiveThresholdHeight_active S w]

/- Adapted from SecondMomentMicrocellExcess.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators Topology
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_microcell_count_excess_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ε : ℝ, 1 ≤ L ∧ 0 < ε ∧ ∀ B ≥ 0, ∀ κ > 0, ∀ Λ > 0,
      ∃ T₀ > 0, ∃ H : ℕ, 512 ≤ H ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ (S : Finset (Bool × ℕ)) (n C : ℕ) (c T : ℝ),
      1 ≤ c → c ≤ 2 → 4 * B + 18 ≤ T → κ * T ≤ (C : ℝ) → H ≤ C →
      (∀ s ∈ S, c / (2 : ℝ) ^ s.2 ≤ T₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (C : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | C + H * S.card ≤ ∑ s ∈ S,
          shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2}) ≤
        Real.exp (-(Λ / 2 * ((C / 2 : ℕ) : ℝ))) *
          ((1 - Real.exp (-(Λ / 2)))⁻¹) ^ S.card := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := stage_admissible_threshold_tail hW α hα
  refine ⟨L, ε, hL, hε, ?_⟩
  intro B hB κ hκ Λ hΛ
  obtain ⟨T₀, hT₀, Hr, hHr, hTail⟩ := hBackend B hB Λ hΛ
  obtain ⟨Hb, hHb, hLoss⟩ := ((eventually_ge_atTop Hr).and
    (eventually_amplitude_threshold_bad_mass (zero_lt_one.trans_le hL) hε hB (show 0 < κ / 2 by positivity))).exists
  let H := ⌈Hb⌉₊
  have hCastH : Hb ≤ (H : ℝ) := Nat.le_ceil Hb
  have hH : 512 ≤ H := by exact_mod_cast hHr.trans (hHb.trans hCastH)
  refine ⟨T₀, hT₀, H, hH, ?_⟩
  intro ν _ hν S n C c T hc₁ hc₂ hT hC hHC ht hScales hCut
  specialize hTail ν hν
  have hc : 0 < c := zero_lt_one.trans_le hc₁
  have hTnonneg : 0 ≤ T := by linarith only [hB, hT]
  let G : Set (ℕ → ℝ) := {ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T}
  let X (s : S) (ξ : ℕ → ℝ) := shallowLogRootCount (fun i => α s.val.1 i * ξ i) n (c / (2 : ℝ) ^ s.val.2) / 2
  let P (s : S) (k : ℕ) (ξ : ℕ → ℝ) := amplitudeFilterAdmissible L ε n k (c / (2 : ℝ) ^ s.val.2) ξ
  have hMin (w : S → Fin (C + 1)) (hw : ∀ s, w s = 0 ∨ H ≤ (w s).val) :
      ∀ s : S, w s = 0 ∨ Hb ≤ ((w s).val : ℝ) := by
    intro s
    rcases hw s with hz | hBig
    · exact Or.inl hz
    · exact Or.inr (hCastH.trans (Nat.cast_le.mpr hBig))
  have hBad (ξ : ℕ → ℝ) (hξ : ξ ∈ G) (w : S → Fin (C + 1))
      (hw : ∀ s, w s = 0 ∨ H ≤ (w s).val) :
      (∑ s ∈ (Finset.univ : Finset S).filter (fun s => ¬P s (w s).val ξ), ((w s).val : ℝ)) ≤ (C : ℝ) / 2 := by
    have h := hLoss.2 c T hc hTnonneg ξ n C S w (hMin w hw) hξ
    exact h.trans (by linarith only [hC] : κ / 2 * T ≤ (C : ℝ) / 2)
  have hJoint (w : S → Fin (C + 1)) (hw : ∀ s, w s = 0 ∨ H ≤ (w s).val) :
      (iidCoefficientMeasure ν).real {ξ | ξ ∈ G ∧ (∀ s, (w s).val ≤ X s ξ) ∧
        (∀ s, 0 < (w s).val → P s (w s).val ξ)} ≤ Real.exp (-(Λ * ∑ s, ((w s).val : ℝ))) := by
    have hW (s : S) : w s = 0 ∨ Hr ≤ ((w s).val : ℝ) := by
      rcases hMin w hw s with hz | hBig
      · exact Or.inl hz
      · exact Or.inr (hHb.trans hBig)
    have hDyadic (s : Bool × ℕ) (_hs : s ∈ S) :
        1 ≤ (c / (2 : ℝ) ^ s.2) * (2 : ℝ) ^ s.2 ∧
          (c / (2 : ℝ) ^ s.2) * (2 : ℝ) ^ s.2 ≤ 2 := by
      rw [div_mul_cancel₀ _ (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0))]
      exact ⟨hc₁, hc₂⟩
    exact hTail S n C (fun s => c / (2 : ℝ) ^ s.2) T hT
      (fun _ _ => div_pos hc (by positivity)) ht hDyadic hScales hCut w hW
  have hBound := measureReal_count_excess_le_of_admissible_thresholds
    (fun _ : S => H) (fun _ => hHC) X G P hΛ hBad hJoint
  have hX (ξ : ℕ → ℝ) : (∑ s : S, X s ξ) =
      ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2 :=
    by simpa only [X] using (Finset.sum_coe_sort S (fun s : Bool × ℕ =>
      shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2))
  simp_rw [hX] at hBound
  simpa [G, Nat.mul_comm] using hBound

/- Adapted from SecondMomentMicrocellLargeCount.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Filter Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped Topology BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_microcell_large_count_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ≥ 1, ∀ B ≥ 0, ∀ ρ > 0, ∀ D > 0,
      ∃ t₀ > 0, ∃ δ > 0, ∃ T₁ > 0,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ (S : Finset (Bool × ℕ)) (n : ℕ) (c T : ℝ),
      1 ≤ c → c ≤ 2 → T₁ ≤ T → (S.card : ℝ) ≤ δ * T →
      (∀ s ∈ S, c / (2 : ℝ) ^ s.2 ≤ t₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S,
          (shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) : ℝ)}) ≤
        Real.exp (-(D * T)) := by
  classical
  obtain ⟨L, ε, hL, hε, hBackend⟩ := stage_microcell_count_excess_tail hW α hα
  refine ⟨L, hL, ?_⟩
  intro B hB ρ hρ D hD
  let Λ := 64 * (D + 1) / ρ
  have hΛ : 0 < Λ := by dsimp only [Λ]; positivity
  have hGap : D < Λ * (ρ / 32) / 2 := by
    dsimp only [Λ]
    field_simp
    nlinarith only [hρ]
  obtain ⟨t₀, ht₀, H, hH, hTail⟩ := hBackend B hB (ρ / 8) (by positivity) Λ hΛ
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  let Q := (1 - Real.exp (-(Λ / 2)))⁻¹
  have hQ : 1 ≤ Q := by
    apply (one_le_inv₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hΛ])))).mpr
    linarith only [Real.exp_pos (-(Λ / 2))]
  obtain ⟨δe, hδe, hEntropy⟩ := exists_sublinear_threshold_entropy_budget hΛ hQ hGap
  let δ := min δe (min (ρ / (8 * H)) (ρ / 4))
  have hδ : 0 < δ := lt_min hδe (lt_min (by positivity) (by positivity))
  let T₁ := max (4 * B + 18) (max (16 / ρ) (8 * H / ρ))
  have hT₁ : 0 < T₁ := lt_of_lt_of_le (by linarith only [hB] : 0 < 4 * B + 18) (le_max_left _ _)
  refine ⟨t₀, ht₀, δ, hδ, T₁, hT₁, ?_⟩
  intro ν _ hν S n c T hc₁ hc₂ hTlarge hCard ht hScales hCut
  specialize hTail ν hν
  have hT : 4 * B + 18 ≤ T := (le_max_left _ _).trans hTlarge
  have hTnonneg : 0 ≤ T := (hT₁.trans_le hTlarge).le
  have hρT : 16 ≤ ρ * T := by
    have hh : 16 / ρ ≤ T := (le_max_left _ _).trans ((le_max_right _ _).trans hTlarge)
    have := (div_le_iff₀ hρ).mp hh
    linarith only [this]
  have hHbound : (H : ℝ) ≤ ρ * T / 8 := by
    have hh : 8 * (H : ℝ) / ρ ≤ T := (le_max_right _ _).trans ((le_max_right _ _).trans hTlarge)
    have := (div_le_iff₀ hρ).mp hh
    linarith only [this]
  have hBase : (∑ _s ∈ S, (H : ℝ)) ≤ ρ * T / 8 := by
    have hδH : δ ≤ ρ / (8 * H) := (min_le_right _ _).trans (min_le_left _ _)
    have hCard' := hCard.trans (mul_le_mul_of_nonneg_right hδH hTnonneg)
    have hh := mul_le_mul_of_nonneg_right hCard' hHpos.le
    have hId : (ρ / (8 * (H : ℝ)) * T) * H = ρ * T / 8 := by
      field_simp [ne_of_gt hHpos]
    simpa only [Finset.sum_const, nsmul_eq_mul, hId] using hh
  have hCardSmall : (S.card : ℝ) ≤ ρ * T / 4 := by
    have hδρ : δ ≤ ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hh := hCard.trans (mul_le_mul_of_nonneg_right hδρ hTnonneg)
    linarith only [hh]
  have hCardEntropy : (S.card : ℝ) ≤ δe * T :=
    hCard.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hTnonneg)
  have hCaps := ceil_linear_cap_bounds hρT
  have hHC : H ≤ ⌈ρ * T / 8⌉₊ := by
    exact_mod_cast hHbound.trans hCaps.1
  have hBound := hTail S n ⌈ρ * T / 8⌉₊ c T hc₁ hc₂ hT
    (by simpa only [div_mul_eq_mul_div] using hCaps.1) hHC ht hScales hCut
  have hSub :
      ({ξ : ℕ → ℝ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) : ℝ)}) ⊆
      ({ξ | (∑ i ∈ range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ⌈ρ * T / 8⌉₊ + H * S.card ≤
          ∑ s ∈ S, shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2) / 2}) := by
    intro ξ hξ
    have hh := count_sum_forces_half_count_excess S
      (fun s => shallowLogRootCount (fun i => α s.1 i * ξ i) n (c / (2 : ℝ) ^ s.2)) (fun _ => H)
      hCaps.2.1 hBase hCardSmall hξ.2
    exact ⟨hξ.1, by simpa [Nat.mul_comm] using hh⟩
  exact (measureReal_mono hSub).trans (hBound.trans
    (hEntropy T ((⌈ρ * T / 8⌉₊ / 2 : ℕ) : ℝ) S.card hTnonneg hCardEntropy
      (by simpa only [div_mul_eq_mul_div] using hCaps.2.2)))

/- Adapted from SecondMomentAnnulusCountTail.lean. The stage law is quantified after the constants. -/
open MeasureTheory ProbabilityTheory Finset Set KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators
open KacSecondMomentLimitSet KacFiniteMomentLimitSet

set_option maxHeartbeats 6000000 in
theorem stage_dyadic_annulus_count_tail
    {W : ℝ} (hW : 0 < W)
    (α : Bool → ℕ → ℝ) (hα : ∀ σ i, |α σ i| = 1) :
    ∃ L ≥ 1, ∀ B ≥ 0, ∀ ρ > 0, ∀ D > 0, ∃ T₀ > 0, ∃ δ > 0, ∃ T₁ > 0,
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν], StageAtMost W ν → ∀ (S : Finset (Bool × ℕ)) (n : ℕ) (T : ℝ),
      T₁ ≤ T → (S.card : ℝ) ≤ δ * T → (∀ s ∈ S, 2 / (2 : ℝ) ^ s.2 ≤ T₀) →
      (∀ s ∈ S, T ^ 3 ≤ (2 : ℝ) ^ s.2) →
      (∀ s ∈ S, ⌈16 * (2 : ℝ) ^ s.2 * (⌈ρ * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1) →
      (iidCoefficientMeasure ν).real
        ({ξ | (∑ i ∈ Finset.range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T} ∩
        {ξ | ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)}) ≤
        1024 * Real.exp (-(D * T)) := by
  classical
  obtain ⟨L, hL, hBackend⟩ := stage_microcell_large_count_tail hW α hα
  refine ⟨L, hL, ?_⟩
  intro B hB ρ hρ D hD
  obtain ⟨T₀, hT₀, δ, hδ, T₁, hT₁, hTail⟩ := hBackend B hB (ρ / 1024) (by positivity) D hD
  refine ⟨T₀, hT₀, δ, hδ, T₁, hT₁, ?_⟩
  intro ν _ hν S n T hT hCard ht hScales hCut
  specialize hTail ν hν
  have hTnonneg : 0 ≤ T := (hT₁.trans_le hT).le
  let G : Set (ℕ → ℝ) := {ξ | (∑ i ∈ Finset.range (n + 1), amplitudeCost L i (ξ i)) ≤ B * T}
  let E (j : Fin 1024) : Set (ℕ → ℝ) := G ∩
    {ξ | (ρ / 1024) * T ≤ ∑ s ∈ S,
      (shallowLogRootCount (fun i => α s.1 i * ξ i) n (shallowMicrocellScale ((2 : ℝ) ^ s.2) j) : ℝ)}
  have hEach (j : Fin 1024) : (iidCoefficientMeasure ν).real (E j) ≤ Real.exp (-(D * T)) := by
    have ht' (s : Bool × ℕ) (hs : s ∈ S) : shallowMicrocellFactor j / (2 : ℝ) ^ s.2 ≤ T₀ :=
      (div_le_div_of_nonneg_right (shallowMicrocellFactor_bounds j).2 (by positivity)).trans (ht s hs)
    have hCut' (s : Bool × ℕ) (hs : s ∈ S) :
        ⌈16 * (2 : ℝ) ^ s.2 * (⌈(ρ / 1024) * T / 8⌉₊ : ℝ)⌉₊ ≤ n + 1 := by
      refine (Nat.ceil_mono (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans (hCut s hs)
      apply Nat.cast_le.mpr
      apply Nat.ceil_mono
      nlinarith only [mul_nonneg hρ.le hTnonneg]
    exact hTail S n (shallowMicrocellFactor j) T (shallowMicrocellFactor_bounds j).1
      (shallowMicrocellFactor_bounds j).2 hT hCard ht' hScales hCut'
  have hSub : G ∩ {ξ | ρ * T ≤ ∑ s ∈ S, (dyadicShallowAnnulusCount α ξ n s : ℝ)} ⊆ ⋃ j, E j := by
    intro ξ hξ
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
        show (1024 : ℝ) * ((ρ / 1024) * T) = ρ * T by ring] using hξ.2.trans hRootsReal
    obtain ⟨j, _, hj⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty : (Finset.univ : Finset (Fin 1024)).Nonempty) hSum
    exact Set.mem_iUnion.mpr ⟨j, hξ.1, hj⟩
  exact (measureReal_mono hSub).trans ((measureReal_iUnion_fintype_le E).trans
    ((Finset.sum_le_sum (fun j _ => hEach j)).trans_eq (by simp)))

end KacChapterSeven
