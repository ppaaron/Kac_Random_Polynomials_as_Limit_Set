import Mathlib

/-! The extra coefficient window length can be paid for by the smaller
of the logarithmic scale index and the local root height. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem exists_originWindowChargeBudget
    {a b g c L : ℝ} (ha : 0 < a) (hab : a < b) (hg : 1 < g)
    (hc : 0 < c) (hL : 0 < L) :
    ∃ R > 0, ∃ H > 0, ∃ K > 0, ∀ (r : ℕ) (h : ℝ),
      R≤(r:ℝ) → 1≤h → H+K*Real.log ((r:ℝ)+1)≤h →
      ∃ J : ℕ, b*(h+(r:ℝ)+1) ≤ a*g^J*h ∧
        L*((2*(J:ℝ)+1)+(1-g⁻¹)⁻¹) ≤ c*min (r:ℝ) h := by
  have hb := ha.trans hab
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hlog : 0 < Real.log g := Real.log_pos hg
  obtain ⟨J₀,hJ₀⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hg).eventually
    (eventually_ge_atTop (3*b/a))).exists
  have hJ₀' : 3*b≤a*g^J₀ := by simpa only [mul_comm a] using (div_le_iff₀ ha).mp hJ₀
  let D := (1-g⁻¹)⁻¹
  have hD : 0 < D := inv_pos.mpr (sub_pos.mpr ((inv_lt_one₀ hg₀).mpr hg))
  let H := L*(2*(J₀:ℝ)+3+D)/c
  let K := L*(2/Real.log g)/c
  have hH : 0<H := by unfold H; positivity
  have hK : 0<K := by unfold K; positivity
  refine ⟨H,hH,H,hH,K,hK,?_⟩
  intro r h hr hh hhlog
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have hr₁ : 1≤(r:ℝ)+1 := by have h := Nat.cast_nonneg (α:=ℝ) r; linarith
  have hr₀ : 0<(r:ℝ)+1 := zero_lt_one.trans_le hr₁
  have hlogr : 0≤Real.log ((r:ℝ)+1) := Real.log_nonneg hr₁
  have hH' : c*H=L*(2*(J₀:ℝ)+3+D) := by unfold H; field_simp [hc.ne']
  have hK' : c*K=L*(2/Real.log g) := by unfold K; field_simp [hc.ne']
  by_cases hR : (r:ℝ)≤h
  · refine ⟨J₀,?_,?_⟩
    · have h₁ : h+(r:ℝ)+1≤3*h := by linarith only [hh,hR]
      refine (mul_le_mul_of_nonneg_left h₁ hb.le).trans ?_
      calc
        _ = (3*b)*h := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hJ₀' hh₀.le
    · rw [min_eq_left hR]
      have h₁ := mul_le_mul_of_nonneg_left hr hc.le
      rw [hH'] at h₁
      have h₂ : L*(2*(J₀:ℝ)+1+D)≤L*(2*(J₀:ℝ)+3+D) :=
        mul_le_mul_of_nonneg_left (by linarith) hL.le
      exact h₂.trans h₁
  · have hRh : h≤(r:ℝ) := le_of_lt (lt_of_not_ge hR)
    let Q := ⌈Real.log ((r:ℝ)+1)/Real.log g⌉₊
    have hQ : (r:ℝ)+1≤g^Q := by
      apply (Real.log_le_log_iff hr₀ (pow_pos hg₀ _)).mp
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog).mp (Nat.le_ceil _)
    have hQc : (Q:ℝ)≤Real.log ((r:ℝ)+1)/Real.log g+1 :=
      (Nat.ceil_lt_add_one (div_nonneg hlogr hlog.le)).le
    refine ⟨J₀+Q,?_,?_⟩
    · have h₁ : h+(r:ℝ)+1 ≤ (3*h)*((r:ℝ)+1) := by
        have hR₀ := Nat.cast_nonneg (α:=ℝ) r
        nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hh) hR₀,hR₀]
      refine (mul_le_mul_of_nonneg_left h₁ hb.le).trans ?_
      have h₂ := mul_le_mul hJ₀' hQ hr₀.le (by positivity : 0≤a*g^J₀)
      rw [pow_add]
      have h₃ := mul_le_mul_of_nonneg_right h₂ hh₀.le
      convert h₃ using 1 <;> ring
    · rw [min_eq_right hRh,Nat.cast_add]
      have h₁ := mul_le_mul_of_nonneg_left hhlog hc.le
      rw [mul_add,hH',←mul_assoc,hK'] at h₁
      have h₂ : 2*((J₀:ℝ)+(Q:ℝ))+1+D≤
          (2*(J₀:ℝ)+3+D)+(2/Real.log g)*Real.log ((r:ℝ)+1) := by
        rw [show (2/Real.log g)*Real.log ((r:ℝ)+1)=2*(Real.log ((r:ℝ)+1)/Real.log g) by ring]
        linarith only [hQc]
      exact (mul_le_mul_of_nonneg_left h₂ hL.le).trans
        (by simpa only [mul_add,mul_assoc] using h₁)

end KacLimitSet2611

