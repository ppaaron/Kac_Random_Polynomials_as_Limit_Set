import KacLimitSet2611.KacCoupledEndpointCount
import KacLimitSet2611.LowerLimit

/-! Decomposition of the finite exterior count into the two main
windows, a punctured neighborhood of zero, and the endpoint regions. -/
open Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

def kacReciprocalMainWindow (a b : ℝ) : Set ℝ :=
  Icc (-Real.tanh b) (-Real.tanh a) ∪ Icc (Real.tanh a) (Real.tanh b)

noncomputable def kacReciprocalMainCount (ξ : ℕ → ℝ) (n : ℕ) (a b : ℝ) : ℕ :=
  realRootCount (kacPolynomial (reverseKacCoefficients n ξ) n) (kacReciprocalMainWindow a b)

noncomputable def kacReciprocalOriginCount (ξ : ℕ → ℝ) (n : ℕ) (a : ℝ) : ℕ :=
  realRootCount (kacPolynomial (reverseKacCoefficients n ξ) n)
    (Icc (-Real.tanh a) (Real.tanh a) \ {0})

private theorem kacReciprocalMainWindow_subset_puncturedUnit {a b : ℝ}
    (ha : 0<a) :
    kacReciprocalMainWindow a b ⊆ Ioo (-1:ℝ) 1 \ {0} := by
  have hp : 0 < Real.tanh a := by
    simpa only [Real.tanh_zero] using real_tanh_strictMono ha
  have hr := Real.tanh_lt_one b
  rintro x (hx | hx)
  · change x∈Icc (-Real.tanh b) (-Real.tanh a) at hx
    have hx₀ : x<0 := hx.2.trans_lt (by linarith only [hp])
    exact ⟨⟨(neg_lt_neg hr).trans_le hx.1,hx₀.trans zero_lt_one⟩,hx₀.ne⟩
  · change x∈Icc (Real.tanh a) (Real.tanh b) at hx
    have hx₀ : 0<x := hp.trans_le hx.1
    exact ⟨⟨neg_one_lt_zero.trans hx₀,hx.2.trans_lt hr⟩,hx₀.ne'⟩

theorem kacReciprocalMainCount_le_exterior (ξ : ℕ → ℝ) (n : ℕ) {a b : ℝ} (ha : 0<a) :
    kacReciprocalMainCount ξ n a b ≤ realRootCount (kacPolynomial ξ n) {x | 1 < |x|} := by
  rw [←realRootCount_reverse_unit_eq_exterior]
  exact realRootCount_mono _ (kacReciprocalMainWindow_subset_puncturedUnit ha)

theorem kacExterior_le_main_add_origin_add_endpoints (ξ : ℕ → ℝ) (n : ℕ) (a : ℝ) :
    realRootCount (kacPolynomial ξ n) {x | 1 < |x|} ≤
      kacReciprocalMainCount ξ n a (gaussianFiniteCoreEndpoint n) +
        (kacReciprocalOriginCount ξ n a+kacEndpointRootCount n (reverseKacCoefficients n ξ)) := by
  let b := gaussianFiniteCoreEndpoint n
  let r := Real.tanh b
  let s := Real.tanh a
  let A := kacReciprocalMainWindow a b
  let B := Icc (-s) s \ {0}
  let C := Icc r 1
  let D := Icc (-1) (-r)
  have hsub : Ioo (-1:ℝ) 1 \ {0} ⊆ A ∪ (B ∪ (C ∪ D)) := by
    rintro x ⟨hx,hx₀⟩
    by_cases h₁ : x≤ -r
    · exact Or.inr (Or.inr (Or.inr ⟨hx.1.le,h₁⟩))
    by_cases h₂ : r≤x
    · exact Or.inr (Or.inr (Or.inl ⟨h₂,hx.2.le⟩))
    by_cases h₃ : x≤ -s
    · exact Or.inl (Or.inl ⟨(lt_of_not_ge h₁).le,h₃⟩)
    by_cases h₄ : s≤x
    · exact Or.inl (Or.inr ⟨h₄,(lt_of_not_ge h₂).le⟩)
    · exact Or.inr (Or.inl ⟨⟨(lt_of_not_ge h₃).le,(lt_of_not_ge h₄).le⟩,hx₀⟩)
  rw [←realRootCount_reverse_unit_eq_exterior]
  let Q := kacPolynomial (reverseKacCoefficients n ξ) n
  have h := (realRootCount_mono Q hsub).trans ((realRootCount_union_le Q A _).trans
    (Nat.add_le_add_left ((realRootCount_union_le Q B _).trans
      (Nat.add_le_add_left (realRootCount_union_le Q C D) _)) _))
  change realRootCount Q (Ioo (-1:ℝ) 1 \ {0}) ≤
    realRootCount Q A+(realRootCount Q B+(realRootCount Q C+realRootCount Q D)) at h
  have hD : realRootCount Q D =
      kacPositiveEndpointRootCount n (alternatingKacCoefficients (reverseKacCoefficients n ξ)) :=
    realRootCount_endpoint_reflect n (reverseKacCoefficients n ξ) r
  rw [hD] at h
  exact h

theorem tendsto_kacExterior_sub_main_of_origin_and_endpoints {ξ : ℕ → ℝ} {a : ℕ → ℝ}
    (ha : ∀ᶠ n : ℕ in atTop, 0<a n)
    (hO : Tendsto (fun n : ℕ => (kacReciprocalOriginCount ξ n (a n):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0))
    (hE : Tendsto (fun n : ℕ => (kacEndpointRootCount n (reverseKacCoefficients n ξ):ℝ)/
      Real.log (n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => normalizedRootCount ξ {x | 1 < |x|} n -
      (kacReciprocalMainCount ξ n (a n) (gaussianFiniteCoreEndpoint n):ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by
  have h := hO.add hE
  rw [add_zero] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · filter_upwards [ha] with n hn
    unfold normalizedRootCount
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right
      (by exact_mod_cast kacReciprocalMainCount_le_exterior ξ n (b := gaussianFiniteCoreEndpoint n) hn)
      (Real.log_natCast_nonneg _))
  · filter_upwards with n
    unfold normalizedRootCount
    have hbound := kacExterior_le_main_add_origin_add_endpoints ξ n (a n)
    have hcast := div_le_div_of_nonneg_right (show
      (realRootCount (kacPolynomial ξ n) {x | 1 < |x|}:ℝ) ≤
        (kacReciprocalMainCount ξ n (a n) (gaussianFiniteCoreEndpoint n):ℝ) +
          ((kacReciprocalOriginCount ξ n (a n):ℝ)+(kacEndpointRootCount n (reverseKacCoefficients n ξ):ℝ))
      by exact_mod_cast hbound) (Real.log_natCast_nonneg n)
    rw [add_div,add_div] at hcast
    linarith only [hcast]

end KacLimitSet2611
