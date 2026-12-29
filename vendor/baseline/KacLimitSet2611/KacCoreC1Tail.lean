import KacLimitSet2611.KacSeriesDerivativeTail
import KacLimitSet2611.GaussianFiniteCoreScales

/-! A common value and derivative bound for discarding the infinite tail
on the finite core and on any fixed-width extension of that core. -/
open Filter
open scoped Topology BigOperators

namespace KacLimitSet2611

noncomputable def kacSechPowerSeries (ξ : ℕ → ℝ) (t : ℝ) : ℝ :=
  (Real.cosh t)⁻¹ * gaussianPowerSeries ξ (Real.tanh t)

theorem kacSechPowerSeries_value_deriv_sub_le {ξ : ℕ → ℝ} (n : ℕ) {C r t : ℝ}
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hr₁ : r < 1) (ht : |Real.tanh t| ≤ r)
    (hξ : ∀ j : ℕ, |ξ j|≤C*((j:ℝ)+1)) :
    let V := C*r^(n+1)*(((n:ℝ)+2)/(1-r)+r/(1-r)^2)
    let D := C*((n:ℝ)+2)^2*r^n*(2/(1-r)^3)
    |kacSechPowerSeries ξ t-kacSechEval ξ n t|≤V ∧
      |deriv (kacSechPowerSeries ξ) t-deriv (kacSechEval ξ n) t|≤V+D := by
  dsimp only
  let P := gaussianPowerSeries ξ
  let Q := kacEval ξ n
  let s := (Real.cosh t)⁻¹
  let w := Real.tanh t
  have hs : 0 ≤ s := (inv_pos.mpr (Real.cosh_pos _)).le
  have hs₁ : s ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh t)
  have hw : |w| ≤ 1 := ht.trans hr₁.le
  have hV := abs_powerSeries_sub_kacEval_le ξ n hC hr hr₁ ht hξ
  have hD := abs_deriv_powerSeries_sub_kacEval_le n hC hr hr₁ ht hξ
  constructor
  · change |s*P w-s*Q w|≤_
    rw [←mul_sub,abs_mul,abs_of_nonneg hs]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs₁).trans hV
  · have hP : HasDerivAt P (deriv P w) w :=
      (hasDerivAt_powerSeries_of_le_linear hC hξ (ht.trans_lt hr₁)).differentiableAt.hasDerivAt
    have hQ : HasDerivAt Q (deriv Q w) w :=
      (hasDerivAt_kacEval ξ n w).differentiableAt.hasDerivAt
    have hF := ((hasDerivAt_sech_reciprocal t).mul
      (hP.comp t (hasDerivAt_tanh_reciprocal t))).deriv
    have hG := ((hasDerivAt_sech_reciprocal t).mul
      (hQ.comp t (hasDerivAt_tanh_reciprocal t))).deriv
    change deriv (kacSechPowerSeries ξ) t = -w*s*P w+s*(deriv P w*s^2) at hF
    change deriv (kacSechEval ξ n) t = -w*s*Q w+s*(deriv Q w*s^2) at hG
    rw [hF,hG,show -w*s*P w+s*(deriv P w*s^2)-(-w*s*Q w+s*(deriv Q w*s^2)) =
      (-w)*s*(P w-Q w)+s^3*(deriv P w-deriv Q w) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg hs]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ hw hs hs₁)).trans hV
    · rw [abs_mul,abs_of_nonneg (pow_nonneg hs _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hs hs₁)).trans hD

private theorem log_succ_le_twice_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n:ℝ)+1) ≤ 2*Real.log (n:ℝ) := by
  have hN : (2:ℝ) ≤ n := by exact_mod_cast hn
  have h : (n:ℝ)+1 ≤ (n:ℝ)^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hN) (Nat.cast_nonneg (α := ℝ) n),hN]
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) h

theorem eventually_kacSechCore_value_deriv_truncation_le (M : ℕ) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ ξ : ℕ → ℝ,
      (∀ j, |ξ j|≤((n:ℝ)+1)*((j:ℝ)+1)) →
      ∀ t : ℝ, |t|≤gaussianFiniteCoreEndpoint n+c →
        |kacSechPowerSeries ξ t-kacSechEval ξ n t|≤((((n:ℝ)+1)^M)⁻¹) ∧
        |deriv (kacSechPowerSeries ξ) t-deriv (kacSechEval ξ n) t|≤((((n:ℝ)+1)^M)⁻¹) := by
  let K : ℕ := M+11
  let d := Real.exp (-2*c)
  have hd : 0 < d := Real.exp_pos _
  have hNtop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    exact tendsto_atTop_mono (fun n => by linarith : ∀ n : ℕ, (n:ℝ) ≤ (n:ℝ)+1)
      tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gaussianFiniteCoreLength_bounds,
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (2*(K:ℝ)/d)),
    hNtop.eventually (eventually_ge_atTop (Real.exp (2*c))),
    eventually_ge_atTop (3:ℕ)] with n hn hlog hNc hn₀ ξ hξ t ht
  let b := gaussianFiniteCoreEndpoint n
  let N := (n:ℝ)+1
  let u := b+c
  let v := Real.exp (-2*u)
  let r := 1-v
  have hu : 0≤u := (abs_nonneg t).trans ht
  have hv : 0<v := Real.exp_pos _
  have hr : 0≤r := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith only [hu]))
  have hr₁ : r<1 := sub_lt_self _ hv
  have hgap : 0 ≤ 1-r := sub_nonneg.mpr hr₁.le
  have hN : 0<N := by unfold N; positivity
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn₀
  have hn' : (0:ℝ) < n := by linarith only [hn3]
  have hN4 : 4≤N := by unfold N; linarith only [hn3]
  have hN₁ : 1≤N := by linarith only [hN4]
  have hL : 0<Real.log (n:ℝ) := Real.log_pos (by linarith only [hn3])
  have hx : |Real.tanh t|≤r := abs_tanh_le_one_sub_exp ht
  have hva : v*(n:ℝ)=d*(Real.log (n:ℝ))^2 := by
    unfold v u b gaussianFiniteCoreEndpoint d
    rw [show -2*(Real.log (n:ℝ)/2-Real.log (Real.log (n:ℝ))+c) =
      (-2*c)+(Real.log (Real.log (n:ℝ))+Real.log (Real.log (n:ℝ))-Real.log (n:ℝ)) by ring,
      Real.exp_add,Real.exp_sub,Real.exp_add,Real.exp_log hL,Real.exp_log hn']
    field_simp
  have hInv : (1-r)⁻¹≤N^2 := by
    rw [show 1-r=v by unfold r; ring]
    change (Real.exp (-2*u))⁻¹≤_
    rw [←Real.exp_neg,show -(-2*u)=2*c+2*b by unfold u; ring,Real.exp_add]
    have h₁ : Real.exp (2*b)≤N := (Real.exp_le_exp.mpr hn.2).trans (by
      rw [Real.exp_log hn']
      unfold N
      linarith)
    rw [pow_two]
    exact mul_le_mul hNc h₁ (Real.exp_pos _).le hN.le
  have hpow : r^n≤(N^K)⁻¹ := by
    have hm := mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp hlog) hL.le
    have hL' := mul_le_mul_of_nonneg_left (log_succ_le_twice_log (by omega : 2≤n))
      (Nat.cast_nonneg (α := ℝ) K)
    calc
      _ ≤ (Real.exp (-v))^n :=
        pow_le_pow_left₀ hr (by unfold r; linarith only [Real.add_one_le_exp (-v)]) _
      _ = Real.exp (-(v*(n:ℝ))) := by rw [←Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((K:ℝ)*Real.log N)) := by
        apply Real.exp_le_exp.mpr
        rw [hva]
        change (K:ℝ)*Real.log N≤(K:ℝ)*(2*Real.log (n:ℝ)) at hL'
        nlinarith only [hm,hL']
      _ = _ := by rw [Real.exp_neg,Real.exp_nat_mul (n := K),Real.exp_log hN]
  have hInv₂ : ((1-r)^2)⁻¹≤N^4 := by
    rw [←inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr hr₁.le)) hInv 2).trans_eq (by ring)
  have hInv₃ : ((1-r)^3)⁻¹≤N^6 := by
    rw [←inv_pow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (sub_nonneg.mpr hr₁.le)) hInv 3).trans_eq (by ring)
  let V := N*r^(n+1)*(((n:ℝ)+2)/(1-r)+r/(1-r)^2)
  let D := N*((n:ℝ)+2)^2*r^n*(2/(1-r)^3)
  have hmass : ((n:ℝ)+2)/(1-r)+r/(1-r)^2≤3*N^4 := by
    rw [div_eq_mul_inv ((n:ℝ)+2),div_eq_mul_inv r]
    have h₁ : ((n:ℝ)+2)*(1-r)⁻¹ ≤ (2*N)*N^2 :=
      mul_le_mul (by unfold N; linarith only [hn']) hInv (inv_nonneg.mpr (sub_nonneg.mpr hr₁.le))
        (by positivity)
    have h₂ : r*((1-r)^2)⁻¹≤N^4 :=
      (mul_le_of_le_one_left (inv_nonneg.mpr (sq_nonneg _)) hr₁.le).trans hInv₂
    have h₃ : N^3≤N^4 := pow_le_pow_right₀ hN₁ (by norm_num)
    nlinarith only [h₁,h₂,h₃]
  have hV : V≤3*N^9*r^n := by
    have hV' : V≤N*r^n*(3*N^4) := by
      refine mul_le_mul ?_ hmass
        (add_nonneg (div_nonneg (by positivity) hgap) (div_nonneg hr (sq_nonneg _)))
        (mul_nonneg hN.le (pow_nonneg hr _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr hr₁.le (Nat.le_succ _)) hN.le
    have hV'' : N^5≤N^9 := pow_le_pow_right₀ hN₁ (by norm_num)
    exact hV'.trans (by nlinarith only [mul_le_mul_of_nonneg_right hV'' (pow_nonneg hr n)])
  have hD : D≤8*N^9*r^n := by
    have hterm : ((n:ℝ)+2)^2 ≤ (2*N)^2 :=
      pow_le_pow_left₀ (by positivity) (by unfold N; linarith only [hn']) 2
    unfold D
    rw [div_eq_mul_inv 2]
    calc
      _ ≤ (N*(2*N)^2*r^n)*(2*N^6) := by
        exact mul_le_mul
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm hN.le) (pow_nonneg hr _))
          (mul_le_mul_of_nonneg_left hInv₃ (by norm_num))
          (mul_nonneg (by norm_num) (inv_nonneg.mpr (pow_nonneg hgap _)))
          (mul_nonneg (mul_nonneg hN.le (sq_nonneg _)) (pow_nonneg hr _))
      _ = _ := by ring
  have hsum : V+D≤(N^M)⁻¹ := by
    calc
      _ ≤ 11*N^9*r^n := by linarith only [hV,hD]
      _ ≤ 11*N^9*(N^K)⁻¹ := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (11/N^2)*(N^M)⁻¹ := by
        rw [show K=M+9+2 by unfold K; omega,pow_add,pow_add]
        field_simp
      _ ≤ _ := by
        apply mul_le_of_le_one_left (by positivity)
        exact (div_le_one (by positivity : 0<N^2)).mpr (by nlinarith only [hN4,sq_nonneg (N-4)])
  have hD₀ : 0≤D := mul_nonneg
    (mul_nonneg (mul_nonneg hN.le (sq_nonneg _)) (pow_nonneg hr _))
    (div_nonneg (by norm_num) (pow_nonneg hgap _))
  obtain ⟨hh,hd'⟩ := kacSechPowerSeries_value_deriv_sub_le n hN.le hr hr₁ hx hξ
  exact ⟨hh.trans ((le_add_of_nonneg_right hD₀).trans hsum),hd'.trans hsum⟩

end KacLimitSet2611

