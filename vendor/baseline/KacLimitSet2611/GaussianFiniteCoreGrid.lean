import KacLimitSet2611.GaussianFiniteCoreScales
import KacLimitSet2611.GaussianGridWienerHopfApproximation

/-! A polynomial grid refinement leaves enough room for the sign margins
and for the inverse-separation term in the two-site estimate. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def gaussianFiniteCorePoint (n j : ℕ) : ℝ :=
  gaussianGridPoint (-gaussianFiniteCoreEndpoint n) (gaussianFiniteCoreEndpoint n)
    (gaussianFiniteCoreMesh n) j

noncomputable def gaussianFiniteCoreStep (n : ℕ) : ℝ :=
  gaussianGridStep (-gaussianFiniteCoreEndpoint n) (gaussianFiniteCoreEndpoint n)
    (gaussianFiniteCoreMesh n)

theorem gaussianFiniteCoreStep_mul_cells (n : ℕ) :
    gaussianFiniteCoreStep n*((gaussianFiniteCoreMesh n:ℝ)+1)=2*gaussianFiniteCoreEndpoint n := by
  unfold gaussianFiniteCoreStep gaussianGridStep
  rw [div_mul_cancel₀ _ (by positivity)]
  ring

theorem gaussianFiniteCorePoint_mem {n j : ℕ} (hb : 0≤gaussianFiniteCoreEndpoint n)
    (hj : j≤gaussianFiniteCoreMesh n+1) :
    gaussianFiniteCorePoint n j∈Icc (-gaussianFiniteCoreEndpoint n) (gaussianFiniteCoreEndpoint n) := by
  let b := gaussianFiniteCoreEndpoint n
  let m := gaussianFiniteCoreMesh n
  have hm := gaussianGridPoint_mono (show -b≤b by linarith) m
  exact ⟨by simpa only [gaussianFiniteCorePoint,b,m,gaussianGridPoint_zero] using hm (Nat.zero_le j),
    by simpa only [gaussianFiniteCorePoint,b,m,gaussianGridPoint_last] using hm hj⟩

set_option maxHeartbeats 600000 in
theorem eventual_gaussianFiniteCoreStep_bounds :
    ∀ᶠ n : ℕ in atTop, let N := (n:ℝ)+1
      0 < gaussianFiniteCoreStep n ∧
      gaussianFiniteCoreStep n ≤ (N^15)⁻¹ ∧
      gaussianFiniteCoreMargin n ≤ (gaussianFiniteCoreStep n)^2 := by
  filter_upwards [eventually_gaussianFiniteCoreLength_bounds,eventually_ge_atTop (1:ℕ)] with n hL hn
  dsimp only
  let N := (n:ℝ)+1
  let L := 2*gaussianFiniteCoreEndpoint n
  let m := gaussianFiniteCoreMesh n
  let δ := gaussianFiniteCoreStep n
  have hN₂ : 2≤N := by
    have h : (1:ℝ)≤n := by exact_mod_cast hn
    dsimp only [N]
    linarith
  have hN : 0<N := by linarith
  have hN₁ : 1≤N := by linarith
  have hm : (m:ℝ)=N^16 := by
    simp [m,gaussianFiniteCoreMesh,N,Nat.cast_pow]
  have hδ : δ=L/((m:ℝ)+1) := by unfold δ gaussianFiniteCoreStep gaussianGridStep L m; congr 1; ring
  have hL₁ : 1≤L := hL.1
  have hL₀ : 0<L := zero_lt_one.trans_le hL₁
  have hL' : L≤N := hL.2.trans (by
    have hn₀ : (0:ℝ)<n := Nat.cast_pos.mpr (zero_lt_one.trans_le hn)
    have hh := Real.log_le_sub_one_of_pos hn₀
    dsimp only [N]
    linarith)
  change 0<δ ∧ δ≤(N^15)⁻¹ ∧ (N^40)⁻¹≤δ^2
  refine ⟨by rw [hδ]; positivity,?_,?_⟩
  · rw [hδ,hm]
    calc
      _ ≤ N/(N^16+1) := div_le_div_of_nonneg_right hL' (by positivity)
      _ ≤ N/N^16 := div_le_div_of_nonneg_left hN.le (by positivity) (le_add_of_nonneg_right zero_le_one)
      _ = _ := by field_simp [hN.ne']
  · have hm' : (m:ℝ)+1 ≤ N^17 := by
      rw [hm,pow_succ]
      have h := one_le_pow₀ hN₁ (n := 16)
      have hh := mul_le_mul_of_nonneg_left hN₂ (pow_nonneg hN.le 16)
      linarith only [h,hh]
    have hlow : (N^17)⁻¹≤δ := by
      rw [hδ,←one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hm').trans
        (div_le_div_of_nonneg_right hL₁ (by positivity))
    calc
      _ ≤ (N^34)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hN₁ (by norm_num))
      _ = ((N^17)⁻¹)^2 := by rw [inv_pow,←pow_mul]
      _ ≤ δ^2 := pow_le_pow_left₀ (by positivity) hlow _

end KacLimitSet2611
