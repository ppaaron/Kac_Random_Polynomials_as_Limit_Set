import KacLimitSet2611.KacShortIntervalJetGain
import KacLimitSet2611.KacOriginShortGrid

/-! Deterministic reduction from distinct roots on a short logarithmic
interval to a small box of normalized lower derivatives. -/
open Filter Set Finset
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacLogShortRootCount (ξ : ℕ → ℝ) (n : ℕ) (t : ℝ) : ℕ :=
  {u∈Icc t (t+t/64) | kacLogCoordinateEval ξ n u=0}.ncard

theorem exists_shortRootCount_subset_small_jet :
    ∃ H : ℕ, ∀ (h n : ℕ), H≤h → 0 < h → h≤n →
    ∀ (ξ : ℕ → ℝ) {t : ℝ}, 0 < t → t ≤ 1/2 →
    ∀ (F : Finset ℕ) {q₀ d : ℕ},
    (∀ j : Fin d,0<q₀+j.val ∧ 2*(q₀+j.val)≤h ∧
      kacOriginJetSupport t ((q₀+j.val:ℕ):ℝ) (((q₀+j.val:ℕ):ℝ)+1) 1 ⊆ F) →
    (∀ i≤n,|ξ i|≤(n:ℝ)+1) →
    (∀ i : Fin ((n+1)^4+1),
      |iteratedDeriv h (kacLogCoordinateEval ξ n) (intervalSampleGrid t (t+t/64) i)| ≤
        kacLogDerivativeEnvelope t h*Real.exp ((h:ℝ)/4)) →
    h≤kacLogShortRootCount ξ n t →
    ∀ j : Fin d,
      |kacNormalizedLogJet t q₀ F (Finset.range (n+1)) ξ j|≤Real.exp (-(h:ℝ)/4) := by
  obtain ⟨H,hH⟩ := eventually_atTop.mp eventually_shortIntervalJet_gain_le
  refine ⟨H,?_⟩
  intro h n hHh hh hn ξ t ht ht₁ F q₀ d horders hξ hgrid hz j
  let J := {u∈Icc t (t+t/64) | kacLogCoordinateEval ξ n u=0}
  change h≤J.ncard at hz
  have hJ := Set.finite_of_ncard_ne_zero (show J.ncard≠0 by omega)
  rw [Set.ncard_eq_toFinset_card J hJ] at hz
  obtain ⟨S,hS,hSz⟩ := Finset.exists_subset_card_eq hz
  have he (x : ℝ) (hx : x∈S) : x∈Icc t (t+t/64) ∧ kacLogCoordinateEval ξ n x=0 :=
    hJ.mem_toFinset.mp (hS hx)
  let q := q₀+j.val
  have hq : 0<q := (horders j).1
  have hq₂ : 2*q≤h := (horders j).2.1
  have hqS : q≤S.card := by omega
  let E := kacLogDerivativeEnvelope t h
  have hD (u : ℝ) (hu : u∈Icc t (t+t/64)) :
      |iteratedDeriv h (kacLogCoordinateEval ξ n) u|≤2*E*Real.exp ((h:ℝ)/4) :=
    abs_kacLogDerivative_le_on_short_interval_of_grid ξ n hh hn ht
      (ht₁.trans (by norm_num)) hξ hgrid u hu
  have hE : 0<E := kacLogDerivativeEnvelope_pos ht hh
  have hc : t≤t+t/64 := by linarith only [ht]
  have hd := abs_iteratedDeriv_kacLogCoordinateEval_le_of_roots ξ n S hc
    (fun u hu => (he u hu).1) (fun u hu => (he u hu).2) hqS
    (show 0≤2*E*Real.exp ((h:ℝ)/4) by positivity) (by simpa only [hSz] using hD)
  rw [hSz,show t+t/64-t=t/64 by ring] at hd
  rw [abs_normalizedLogJet_eq_abs_iteratedDeriv_div]
  have hscale : 0≤kacLogDerivativeScale F t q := Real.sqrt_nonneg _
  refine (div_le_div_of_nonneg_right hd hscale).trans ?_
  have hG := kacOrigin_factorial_gain ht ht₁ hq hq₂ F (horders j).2.2
  calc
    _ = (2*Real.exp ((h:ℝ)/4))*
        (E*(t/64)^(h-q)/((h-q).factorial:ℝ)/kacLogDerivativeScale F t q) := by ring
    _ ≤ (2*Real.exp ((h:ℝ)/4))*((4*Real.exp 1*Real.sqrt (h:ℝ))*((1/4:ℝ)^h)) :=
      mul_le_mul_of_nonneg_left hG (by positivity)
    _ ≤ _ := hH h hHh

end KacLimitSet2611

