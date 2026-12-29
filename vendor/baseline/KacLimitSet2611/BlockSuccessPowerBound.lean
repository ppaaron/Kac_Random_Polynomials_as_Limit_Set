import KacLimitSet2611.BlockLagMomentBound
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! If marginal and lagged joint probabilities have the relevant power
bounds, a whole block succeeds with a power loss depending only on the
accuracy of the marginal exponent. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem sum_power_lags_le {K : ℕ} (hK : 1 ≤ K) {J : ℝ} (hJ : 0 ≤ J) (hJ' : J < 1) :
    (∑ n ∈ Finset.Icc 1 K, (n:ℝ)^(-J)) ≤ (1+(1-J)⁻¹)*(K:ℝ)^(1-J) := by
  let f (x : ℝ) := x^(-J)
  have hmon : AntitoneOn f (Icc (↑(1 : ℕ) : ℝ) (K:ℝ)) := by
    intro a ha b _ hab
    have ha' : (1:ℝ) ≤ a := by simpa using ha.1
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha') hab (neg_nonpos.mpr hJ)
  have hi := hmon.sum_le_integral_Ico hK
  have hsplit : (∑ n ∈ Finset.Icc 1 K, f n) = 1+∑ n ∈ Finset.Ico 1 K, f ↑(n+1) := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hK,
      Finset.sum_insert (by simp : 1 ∉ Finset.Icc (1+1) K)]
    have hIm : (Finset.Ico 1 K).image (fun n => n+1) = Finset.Icc 2 K := by
      ext n
      simp only [Finset.mem_image, Finset.mem_Ico, Finset.mem_Icc]
      constructor
      · rintro ⟨i,⟨hi',hj⟩,rfl⟩
        omega
      · intro hn
        exact ⟨n-1,by omega,by omega⟩
    have he := Finset.sum_image (s := Finset.Ico 1 K) (f := fun n : ℕ => f n)
      (g := fun n : ℕ => n+1) (fun i _ j _ hij => by
        change i+1 = j+1 at hij
        omega)
    rw [hIm] at he
    simpa only [f, Nat.cast_one, Real.one_rpow] using congrArg (fun s : ℝ => 1+s) he
  have hk : 1 ≤ (K:ℝ) := by exact_mod_cast hK
  have hp := Real.one_le_rpow hk (sub_nonneg.mpr hJ'.le)
  have hInt : (∫ x in (↑(1:ℕ):ℝ)..(K:ℝ), f x) =
      (((K:ℝ)^(1-J))-1)/(1-J) := by
    dsimp only [f]
    rw [integral_rpow (Or.inl (by linarith : -1 < -J)), Nat.cast_one, Real.one_rpow,
      show -J+1 = 1-J by ring]
  calc
    _ = _ := hsplit
    _ ≤ 1+((K:ℝ)^(1-J)-1)/(1-J) := by rw [← hInt]; exact add_le_add le_rfl hi
    _ ≤ _ := by
      rw [div_eq_mul_inv, add_mul]
      have he : (0:ℝ) ≤ (1-J)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hJ'.le)
      linarith [mul_le_mul_of_nonneg_right (sub_le_self ((K:ℝ)^(1-J)) zero_le_one) he]

theorem finite_block_success_pow_lower {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : ℕ} (hK : 1 ≤ K) (E : Fin K → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) {J ε : ℝ} (hJ : 0 ≤ J) (hJ' : J < 1)
    (hlo : ∀ i, (K:ℝ)^(-J-ε) ≤ μ.real (E i))
    (hhi : ∀ i, μ.real (E i) ≤ (K:ℝ)^(-J+ε))
    (hoff : ∀ i j, i < j → μ.real (E i ∩ E j) ≤
      (K:ℝ)^(-J+ε)*((j.val-i.val:ℕ):ℝ)^(-J)) :
    (K:ℝ)^(-(3*ε))/(1+2*(1+(1-J)⁻¹)) ≤ μ.real (⋃ i, E i) := by
  let x : ℝ := K
  let C := 1+(1-J)⁻¹
  let p := x^(-J-ε)
  let u := x^(-J+ε)
  let w (n : ℕ) := (n:ℝ)^(-J)
  let T := 1+2*C
  let a := x^(1-J)
  let P := μ.real (⋃ i,E i)
  have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast hK
  have hx := zero_lt_one.trans_le hx1
  have hC : 0 ≤ C := add_nonneg zero_le_one (inv_nonneg.mpr (sub_nonneg.mpr hJ'.le))
  have hT : 0 < T := by dsimp only [T]; linarith
  have ha : 1 ≤ a := Real.one_le_rpow hx1 (sub_nonneg.mpr hJ'.le)
  have hu : 0 ≤ u := Real.rpow_nonneg hx.le _
  have hp : 0 ≤ p := Real.rpow_nonneg hx.le _
  have hraw := finite_block_lag_union_lower E hm u u p hu hp w
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) hlo hhi hoff
  have hsum : (∑ n ∈ Finset.Icc 1 K,w n) ≤ C*a := sum_power_lags_le hK hJ hJ'
  have hbr : u+2*u*∑ n ∈ Finset.Icc 1 K,w n ≤ u*T*a := by
    calc
      _ ≤ u+2*u*(C*a) := add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*u))
      _ ≤ u*a+2*u*(C*a) := add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ha hu) le_rfl
      _ = u*T*a := by dsimp only [T]; ring
  have hden : x*(u*T*a) = T*x^(2-2*J+ε) := by
    calc
      _ = T*((x^((1:ℝ)+(-J+ε)))*x^(1-J)) := by
        rw [Real.rpow_add hx, Real.rpow_one]
        dsimp only [u,a]
        ring
      _ = _ := by rw [← Real.rpow_add hx]; ring_nf
  have hnew : (x*p)^2 ≤ P*(T*x^(2-2*J+ε)) := by
    rw [← hden]
    exact hraw.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbr hx.le) measureReal_nonneg)
  have hnum : (x*p)^2 = x^(2-2*J-2*ε) := by
    calc
      _ = (x^((1:ℝ)+(-J-ε)))^2 := by rw [Real.rpow_add hx, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num; ring_nf
  have hex : x^(-(3*ε))*x^(2-2*J+ε) = x^(2-2*J-2*ε) := by
    rw [← Real.rpow_add hx]
    ring_nf
  rw [hnum, ← hex] at hnew
  rw [show (K:ℝ) = x from rfl]
  change x^(-(3*ε))/T ≤ P
  apply (div_le_iff₀ hT).mpr
  have hbound : x^(-(3*ε))*x^(2-2*J+ε) ≤ (P*T)*x^(2-2*J+ε) := by
    simpa only [mul_assoc] using hnew
  exact le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos hx _)

end KacLimitSet2611
