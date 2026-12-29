import KacLimitSet2611.KacOriginBudgetLimits

/-! A log-log height floor meets the charge requirements of every
tested band and grows more slowly than the logarithmic count target. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem eventually_originLastBand_ge {g β : ℝ} (hg : 1 < g) (hβ : 0 < β) (r : ℕ) :
    ∀ᶠ n : ℕ in atTop, r ≤ originLastBand g (kacMainWindowStart β n) := by
  have hlog : 0 < Real.log g := Real.log_pos hg
  filter_upwards [(tendsto_kacMainWindowStart_atTop hβ).eventually
    (eventually_ge_atTop ((r:ℝ)*Real.log g/2))] with n hn
  apply (Nat.cast_le (α:=ℝ)).mp
  refine (le_div_iff₀ hlog).mpr (by linarith only [hn]) |>.trans (Nat.le_ceil _)

theorem exists_originDegreeHeightFloor_data {g β δ H K A : ℝ}
    (hg : 1 < g) (hβ : 0 < β) (hβ₁ : β < 1) (hδ : 0 < δ)
    (hH : 1 ≤ H) (hK : 0 < K) :
    ∃ K' ≥ (8:ℝ), ∃ H' ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop,
      let L := Real.log ((n:ℝ)+3)
      let R := originLastBand g (kacMainWindowStart β n)
      let F := originDegreeHeightFloor K' H' n
      (0 < F ∧ F ≤ originDegreeHeightTarget δ n) ∧
      (8*Real.log L≤(F:ℝ)) ∧
      (A*Real.log ((n:ℝ)+1)≤(n:ℝ)+1 ∧ A*Real.log ((n:ℝ)+1)≤Real.exp (F:ℝ)) ∧
      (∀ r ≤ R, H+K*Real.log ((r:ℝ)+1)≤(F:ℝ)) := by
  let C := 2*(2/Real.log g+1)+1
  let K' := max K 8
  let H' := H+K*Real.log C+1
  have hlog : 0 < Real.log g := Real.log_pos hg
  have hC : 1 ≤ C := by
    unfold C
    have h : 0≤2/Real.log g := by positivity
    linarith only [h]
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  have hK' : 8≤K' := le_max_right _ _
  have hK₀ : 0≤K' := (by norm_num : (0:ℝ)≤8).trans hK'
  have hH' : 1≤H' := by
    have h := mul_nonneg hK.le (Real.log_nonneg hC)
    dsimp [H']
    linarith only [hH,h]
  have hH₀ : 0≤H' := zero_le_one.trans hH'
  refine ⟨K',hK',H',hH',?_⟩
  have hb := tendsto_originBand_heightFloor_budget hβ hβ₁ hg hK₀ hH₀
  have hT := hb.eventually (eventually_le_nhds hδ)
  have hL := tendsto_log_shifted_three_atTop.eventually (eventually_ge_atTop (max 1 A))
  have hh := tendsto_log_shifted_three_atTop.eventually
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 (1/2) (by norm_num)).eventually
      (eventually_le_nhds (by norm_num : (0:ℝ)<1)))
  filter_upwards [hT,hL,hh,eventually_originLastBand_le_pow_log_shift hβ hg,
      eventually_ge_atTop (3:ℕ)] with n hTn hLn hSq hR hn
  dsimp only
  let N := (n:ℝ)+3
  let x := Real.log N
  let R := originLastBand g (kacMainWindowStart β n)
  let F := originDegreeHeightFloor K' H' n
  have hx : 1≤x := (le_max_left _ _).trans hLn
  have hx₀ := zero_lt_one.trans_le hx
  have hxA : A ≤ x := (le_max_right _ _).trans hLn
  have hLogX : 0≤Real.log x := Real.log_nonneg hx
  have hF : H'+K'*Real.log x≤(F:ℝ) := Nat.le_ceil _
  have hF₁ : 1≤(F:ℝ) := hH'.trans
    ((le_add_of_nonneg_right (mul_nonneg hK₀ hLogX)).trans hF)
  have hF₀ : 0 < F := Nat.cast_pos.mp (zero_lt_one.trans_le hF₁)
  have h8 : 8*Real.log x≤(F:ℝ) :=
    (mul_le_mul_of_nonneg_right hK' hLogX).trans ((le_add_of_nonneg_left hH₀).trans hF)
  have hRR : (R:ℝ)+1≤C*x := by
    have hβx : x^β≤x := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx hβ₁.le
    have h₁ : x^β+1≤2*x := by linarith only [hβx,hx]
    have h₂ := hR.trans (mul_le_mul_of_nonneg_left h₁ (show 0≤2/Real.log g+1 by positivity))
    dsimp [C]
    nlinarith only [h₂,hx]
  have hBound (r : ℕ) (hr : r ≤ R) : H+K*Real.log ((r:ℝ)+1)≤(F:ℝ) := by
    have hr' := (Nat.cast_le (α:=ℝ)).mpr hr
    have hR' : (r:ℝ)+1≤C*x := (add_le_add_left hr' 1).trans hRR
    have h := Real.log_le_log (show 0<(r:ℝ)+1 by positivity) hR'
    rw [Real.log_mul hC₀.ne' hx₀.ne'] at h
    have he := mul_le_mul_of_nonneg_left h hK.le
    have hh := mul_le_mul_of_nonneg_right (le_max_left K 8) hLogX
    refine (show H+K*Real.log ((r:ℝ)+1)≤H'+K'*Real.log x by dsimp [H']; nlinarith only [he,hh]).trans hF
  have hFT : F ≤ originDegreeHeightTarget δ n := by
    apply (Nat.cast_le (α:=ℝ)).mp
    have hFR : (F:ℝ)≤((R:ℝ)+1)*(F:ℝ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (show (1:ℝ)≤(R:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg R)) (Nat.cast_nonneg (α:=ℝ) F)
    have h := (div_le_iff₀ hx₀).mp hTn
    exact hFR.trans (h.trans (Nat.le_ceil _))
  have hlogN : Real.log ((n:ℝ)+1)≤x := Real.log_le_log (by positivity) (by unfold N; linarith)
  have hAL : A*Real.log ((n:ℝ)+1)≤x^2 := by
    rw [pow_two]
    exact mul_le_mul hxA hlogN (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) hx₀.le
  have hSqN : x^2≤(n:ℝ)+1 := by
    have he : x^2*Real.exp (-x/2)≤1 := by
      change x^(2:ℝ)*Real.exp (-(1/2:ℝ)*x)≤1 at hSq
      simpa only [Real.rpow_two,show -(1/2:ℝ)*x= -x/2 by ring] using hSq
    rw [neg_div,Real.exp_neg,←div_eq_mul_inv] at he
    have h := (div_le_iff₀ (Real.exp_pos (x/2))).mp he
    refine (h.trans_eq (one_mul _)).trans ?_
    apply (sq_le_sq₀ (Real.exp_pos _).le (by positivity)).mp
    rw [pow_two (Real.exp _),←Real.exp_add,show x/2+x/2=x by ring,Real.exp_log (by unfold N; positivity)]
    have hn₃ : (3:ℝ)≤n := by exact_mod_cast hn
    dsimp [N]
    nlinarith only [hn₃,sq_nonneg (n:ℝ)]
  have hSqE : x^2≤Real.exp (F:ℝ) := by
    rw [←Real.exp_log hx₀,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    norm_num
    linarith only [h8,hLogX]
  exact ⟨⟨hF₀,hFT⟩,h8,⟨hAL.trans hSqN,hAL.trans hSqE⟩,hBound⟩

end KacLimitSet2611

