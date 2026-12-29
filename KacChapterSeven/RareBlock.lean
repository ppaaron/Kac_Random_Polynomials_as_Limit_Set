import KacChapterSeven.EndpointMargins
import KacLimitSet2611.BlockSuccessPowerBound

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def lagCost (J : ℝ) := 1+2*(∑' n : ℕ, (n:ℝ)^(-J))

theorem lagCost_pos (J : ℝ) : 0 < lagCost J := by
  have h : 0 ≤ ∑' n : ℕ, (n:ℝ)^(-J) := tsum_nonneg (fun n : ℕ => Real.rpow_nonneg (Nat.cast_nonneg n) (-J))
  unfold lagCost
  positivity

/- Above the critical rate the lag weights have a finite sum. -/
theorem rare_block_success {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {K : ℕ} (hK : 1 ≤ K) (E : Fin K → Set Ω)
    (hm : ∀ i, MeasurableSet (E i)) {J ε : ℝ} (hJ : 1 < J)
    (hlo : ∀ i, (K:ℝ)^(-J-ε) ≤ μ.real (E i))
    (hhi : ∀ i, μ.real (E i) ≤ (K:ℝ)^(-J+ε))
    (hoff : ∀ i j, i < j → μ.real (E i ∩ E j) ≤
      (K:ℝ)^(-J+ε)*((j.val-i.val:ℕ):ℝ)^(-J)) :
    (K:ℝ)^(1-J-3*ε)/lagCost J ≤ μ.real (⋃ i, E i) := by
  let x : ℝ := K
  let C := ∑' n : ℕ, (n:ℝ)^(-J)
  let p := x^(-J-ε)
  let u := x^(-J+ε)
  let w (n : ℕ) := (n:ℝ)^(-J)
  let T := 1+2*C
  let P := μ.real (⋃ i,E i)
  have hx1 : 1 ≤ x := by dsimp only [x]; exact_mod_cast hK
  have hx := zero_lt_one.trans_le hx1
  have hT : 0 < T := lagCost_pos J
  have hu : 0 ≤ u := Real.rpow_nonneg hx.le _
  have hp : 0 ≤ p := Real.rpow_nonneg hx.le _
  have hraw := finite_block_lag_union_lower E hm u u p hu hp w
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _) hlo hhi hoff
  have hsum : (∑ n ∈ Finset.Icc 1 K,w n) ≤ C :=
    (Real.summable_nat_rpow.mpr (show -J < -1 by linarith)).sum_le_tsum _
      (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hbr : u+2*u*∑ n ∈ Finset.Icc 1 K,w n ≤ u*T := by
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2*u))).trans_eq
    dsimp only [T]
    ring
  have hden : x*(u*T) = T*x^(1-J+ε) := by
    rw [show 1-J+ε = 1+(-J+ε) by ring,Real.rpow_add hx, Real.rpow_one]
    dsimp only [u]
    ring
  have hnew : (x*p)^2 ≤ P*(T*x^(1-J+ε)) := by
    rw [← hden]
    exact hraw.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hbr hx.le) measureReal_nonneg)
  have hnum : (x*p)^2 = x^(2-2*J-2*ε) := by
    calc
      _ = (x^((1:ℝ)+(-J-ε)))^2 := by rw [Real.rpow_add hx, Real.rpow_one]
      _ = _ := by rw [← Real.rpow_mul_natCast hx.le]; norm_num; ring_nf
  have hex : x^(1-J-3*ε)*x^(1-J+ε) = x^(2-2*J-2*ε) := by
    rw [← Real.rpow_add hx]
    ring_nf
  rw [hnum, ← hex] at hnew
  rw [show (K:ℝ) = x from rfl]
  change x^(1-J-3*ε)/T ≤ P
  apply (div_le_iff₀ hT).mpr
  have hbound : x^(1-J-3*ε)*x^(1-J+ε) ≤ (P*T)*x^(1-J+ε) := by
    simpa only [mul_assoc] using hnew
  exact le_of_mul_le_mul_right hbound (Real.rpow_pos_of_pos hx _)

end KacChapterSeven
