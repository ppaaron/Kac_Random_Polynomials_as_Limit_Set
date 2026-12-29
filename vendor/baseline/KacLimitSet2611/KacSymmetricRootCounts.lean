import KacLimitSet2611.TwoSignedWindowCounts
import KacLimitSet2611.KacForwardCompactCount

/-! Reflection identities and elementary covers for the forward inner interval. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

theorem realRootCount_neg_image_eq_alternating {ξ : ℕ → ℝ} {n : ℕ}
    (hP : kacPolynomial ξ n≠0) (hN : kacPolynomial (alternatingKacCoefficients ξ) n≠0) (S : Set ℝ) :
    realRootCount (kacPolynomial ξ n) ((fun x : ℝ => -x) '' S) =
      realRootCount (kacPolynomial (alternatingKacCoefficients ξ) n) S := by
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hP,realRootCount_eq_ncard_kacEval_of_ne_zero hN]
  have h : (fun x : ℝ => -x) '' {x | x∈S ∧ kacEval (alternatingKacCoefficients ξ) n x=0} =
      {x | x∈(fun y : ℝ => -y) '' S ∧ kacEval ξ n x=0} := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,hz⟩,rfl⟩
      exact ⟨⟨y,hy,rfl⟩,(kacEval_alternating ξ n y).symm.trans hz⟩
    · rintro ⟨⟨y,hy,rfl⟩,hz⟩
      exact ⟨y,⟨hy,(kacEval_alternating ξ n y).trans hz⟩,rfl⟩
  rw [←h,ncard_image_of_injective _ neg_injective]

theorem realRootCount_symmetricIcc_eq_add {ξ : ℕ → ℝ} {n : ℕ}
    (hP : kacPolynomial ξ n≠0) (hN : kacPolynomial (alternatingKacCoefficients ξ) n≠0)
    {a b : ℝ} (ha : 0 < a) :
    realRootCount (kacPolynomial ξ n) (Icc (-b) (-a) ∪ Icc a b) =
      realRootCount (kacPolynomial ξ n) (Icc a b) +
      realRootCount (kacPolynomial (alternatingKacCoefficients ξ) n) (Icc a b) := by
  rw [realRootCount_eq_ncard_kacEval_of_ne_zero hP,realRootCount_eq_ncard_kacEval_of_ne_zero hP,
    realRootCount_eq_ncard_kacEval_of_ne_zero hN]
  have hpos : {t | t∈Icc a b ∧ kacEval ξ n t=0}.Finite :=
    (Polynomial.finite_setOf_isRoot hP).subset (fun t h => (kacPolynomial_eval _ n t).trans h.2)
  have hneg : {t | t∈Icc a b ∧ kacEval (alternatingKacCoefficients ξ) n t=0}.Finite :=
    (Polynomial.finite_setOf_isRoot hN).subset (fun t h => (kacPolynomial_eval _ n t).trans h.2)
  simpa only [kacEval_alternating] using ncard_zeroSet_two_signed_intervals ha hpos
    (by simpa only [kacEval_alternating] using hneg)

theorem realRootCount_singleton_le_one (P : Polynomial ℝ) (a : ℝ) :
    realRootCount P {a} ≤ 1 := by
  by_cases hP : P=0
  · simp [hP,realRootCount_zero]
  rw [realRootCount_eq_ncard_isRoot hP]
  exact (Set.ncard_le_ncard (fun _ h => h.1) (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)

theorem tendsto_forward_compactCount_div_log_zero
    {ξ : ℕ → ℝ} (hξ : ∃ j, ξ j≠0) {A r : ℝ} (hA : 0 < A)
    (hcoeff : ∀ᶠ n : ℕ in atTop, ∀ j ≤ n, |ξ j| ≤ A*Real.log ((n:ℝ)+1))
    (hr : 0 < r) (hr₁ : r < 1) :
    Tendsto (fun n : ℕ => (realRootCount (kacPolynomial ξ n) (Icc (-r) r):ℝ)/
      Real.log (n:ℝ)) atTop (𝓝 0) := by
  let η := alternatingKacCoefficients ξ
  have hη (j : ℕ) : |η j|=|ξ j| := by
    simp only [η,alternatingKacCoefficients,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  obtain ⟨j,hj⟩ := hξ
  have hη₀ : η j≠0 := abs_pos.mp (by rw [hη]; exact abs_pos.mpr hj)
  let pos (n : ℕ) := realRootCount (kacPolynomial ξ n) (Ioc 0 r)
  let neg (n : ℕ) := realRootCount (kacPolynomial η n) (Ioc 0 r)
  have hp := tendsto_forward_positive_compactCount_div_log_zero ⟨j,hj⟩ hA hcoeff hr hr₁
  have hn := tendsto_forward_positive_compactCount_div_log_zero ⟨j,hη₀⟩ hA
    (hcoeff.mono (fun _ h k hk => by rw [hη]; exact h k hk)) hr hr₁
  have h₁ : Tendsto (fun n : ℕ => (1:ℝ)/Real.log (n:ℝ)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_apply] using tendsto_inv_atTop_zero.comp tendsto_log_natCast_atTop
  have h := (hp.add hn).add h₁
  rw [zero_add,zero_add] at h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall (fun n => div_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg n))
  · filter_upwards [eventually_ge_atTop j] with n hn
    have hP := kacPolynomial_ne_zero ⟨j,hn,hj⟩
    have hN := kacPolynomial_ne_zero ⟨j,hn,hη₀⟩
    let S := Ioc (0:ℝ) r
    let R := (fun t : ℝ => -t) '' S
    have hcover : Icc (-r) r ⊆ (S∪R) ∪ {0} := by
      intro t ht
      rcases lt_trichotomy t 0 with h | rfl | h
      · exact Or.inl (Or.inr ⟨-t,⟨neg_pos.mpr h,by linarith only [ht.1]⟩,neg_neg _⟩)
      · exact Or.inr (Set.mem_singleton _)
      · exact Or.inl (Or.inl ⟨h,ht.2⟩)
    let P := kacPolynomial ξ n
    have h := (realRootCount_mono P hcover).trans ((realRootCount_union_le P (S∪R) {0}).trans
      (Nat.add_le_add (realRootCount_union_le P S R) (realRootCount_singleton_le_one P 0)))
    change realRootCount (kacPolynomial ξ n) (Icc (-r) r) ≤
      pos n+realRootCount (kacPolynomial ξ n) ((fun t : ℝ => -t) '' S)+1 at h
    rw [realRootCount_neg_image_eq_alternating hP hN] at h
    have hh : (realRootCount (kacPolynomial ξ n) (Icc (-r) r):ℝ) ≤ (pos n:ℝ)+(neg n:ℝ)+1 := by
      exact_mod_cast h
    change _ ≤ (pos n:ℝ)/Real.log (n:ℝ)+(neg n:ℝ)/Real.log (n:ℝ)+1/Real.log (n:ℝ)
    rw [←add_div,←add_div]
    exact div_le_div_of_nonneg_right hh (Real.log_natCast_nonneg n)

theorem realRootCount_inner_le_forward_strip_add_compact_endpoint
    {ξ : ℕ → ℝ} {n : ℕ} (hP : kacPolynomial ξ n≠0)
    (hN : kacPolynomial (alternatingKacCoefficients ξ) n≠0)
    {a u : ℝ} (hu : Real.tanh (gaussianFiniteCoreEndpoint n) ≤ u) :
    realRootCount (kacPolynomial ξ n) (Icc (-1) 1) ≤
      realRootCount (kacPolynomial ξ n) (Icc (-u) (-a) ∪ Icc a u) +
      realRootCount (kacPolynomial ξ n) (Icc (-a) a) + kacEndpointRootCount n ξ := by
  let E := Icc (Real.tanh (gaussianFiniteCoreEndpoint n)) 1
  let R := (fun t : ℝ => -t) '' E
  let W := Icc (-u) (-a) ∪ Icc a u
  have hsub : Icc (-1:ℝ) 1 ⊆ (W∪Icc (-a) a) ∪ (E∪R) := by
    intro t ht
    by_cases ha : |t|≤a
    · exact Or.inl (Or.inr (abs_le.mp ha))
    by_cases he : Real.tanh (gaussianFiniteCoreEndpoint n) ≤ |t|
    · rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h] at he
        exact Or.inr (Or.inl ⟨he,ht.2⟩)
      · rw [abs_of_nonpos h] at he
        exact Or.inr (Or.inr ⟨-t,⟨he,by linarith only [ht.1]⟩,neg_neg _⟩)
    · have hh : |t|≤u := (lt_of_not_ge he).le.trans hu
      rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h] at ha hh
        exact Or.inl (Or.inl (Or.inr ⟨(lt_of_not_ge ha).le,hh⟩))
      · rw [abs_of_nonpos h] at ha hh
        exact Or.inl (Or.inl (Or.inl ⟨by linarith only [hh],by linarith only [lt_of_not_ge ha]⟩))
  let P := kacPolynomial ξ n
  have h := (realRootCount_mono P hsub).trans ((realRootCount_union_le P (W∪Icc (-a) a) (E∪R)).trans
    (Nat.add_le_add (realRootCount_union_le P W (Icc (-a) a)) (realRootCount_union_le P E R)))
  change _ ≤ realRootCount (kacPolynomial ξ n) W+realRootCount (kacPolynomial ξ n) (Icc (-a) a)+
    (realRootCount (kacPolynomial ξ n) E+realRootCount (kacPolynomial ξ n) ((fun t : ℝ => -t) '' E)) at h
  rw [realRootCount_neg_image_eq_alternating hP hN] at h
  exact h

end KacLimitSet2611
