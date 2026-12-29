import Mathlib

/-! Remove the integer floor from the scalar concentration constant, and
extend a uniform short-interval bound by an elementary finite cover. -/
open MeasureTheory Set
open scoped BigOperators

namespace KacLimitSet2611

theorem exp_add_integer_count_inv_sqrt_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-(x/4))+(Real.sqrt (((⌊x/4⌋₊/2:ℕ):ℝ)+1))⁻¹ ≤ 5/Real.sqrt x := by
  let q := x/4
  let m := ⌊q⌋₊
  let N := ((m/2:ℕ):ℝ)+1
  have hq : 0 < q := by unfold q; positivity
  have hN : 0 < N := by unfold N; positivity
  have hsx := Real.sqrt_pos.mpr hx
  have hsN := Real.sqrt_pos.mpr hN
  have h₁ : Real.exp (-q)≤2/Real.sqrt x := by
    have hs : Real.sqrt q≤1+q := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith only [hq])).mp
      rw [Real.sq_sqrt hq.le]
      nlinarith only [sq_nonneg q,hq]
    have hS : Real.sqrt x=2*Real.sqrt q := by
      rw [show x=4*q by unfold q; ring,Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]]
    have he := hs.trans (by linarith only [Real.add_one_le_exp q] : 1+q≤Real.exp q)
    apply (le_div_iff₀ hsx).mpr
    rw [hS,Real.exp_neg]
    calc
      _ ≤ (Real.exp q)⁻¹*(2*Real.exp q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (by norm_num)) (by positivity)
      _ = _ := by field_simp [Real.exp_ne_zero q]
  have h₂ : (Real.sqrt N)⁻¹≤3/Real.sqrt x := by
    have hm : m+1 ≤ 2*(m/2+1) := by omega
    have hm' : (m:ℝ)+1≤2*N := by unfold N; exact_mod_cast hm
    have hfloor : q < (m:ℝ)+1 := Nat.lt_floor_add_one q
    have hqN : x≤9*N := by
      change x/4 < (m:ℝ)+1 at hfloor
      linarith only [hm',hfloor,hN]
    have hs : Real.sqrt x≤3*Real.sqrt N := by
      apply (sq_le_sq₀ hsx.le (by positivity)).mp
      rw [mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt hN.le]
      nlinarith only [hqN]
    apply (le_div_iff₀ hsx).mpr
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hsN.le)).trans_eq (by field_simp [hsN.ne'])
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem measureReal_mem_Icc_le_of_shortInterval_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (X : Ω → ℝ)
    {d C : ℝ} (hd : 0 < d) (hC : 0≤C)
    (h : ∀ a : ℝ, μ.real {ω | X ω∈Icc a (a+d)}≤C) (a w : ℝ) (hw : 0≤w) :
    μ.real {ω | X ω∈Icc a (a+w)} ≤ (1+w/d)*C := by
  let m := ⌊w/d⌋₊+1
  let E (i : Fin m) : Set Ω := {ω | X ω∈Icc (a+(i.val:ℝ)*d) (a+(i.val:ℝ)*d+d)}
  have hsub : {ω | X ω∈Icc a (a+w)} ⊆ ⋃ i, E i := by
    intro ω hω
    let z := (X ω-a)/d
    have hz : 0≤z := div_nonneg (sub_nonneg.mpr hω.1) hd.le
    have hzd : z≤w/d := div_le_div_of_nonneg_right (by linarith only [hω.2]) hd.le
    let j := ⌊z⌋₊
    have hj : j < m := Nat.lt_succ_of_le (Nat.floor_le_floor hzd)
    refine mem_iUnion.mpr ⟨⟨j,hj⟩,?_⟩
    have hl := (le_div_iff₀ hd).mp (Nat.floor_le hz)
    have hu := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one z)
    change (j:ℝ)*d≤X ω-a at hl
    change X ω-a<((j:ℝ)+1)*d at hu
    exact ⟨by linarith only [hl],by nlinarith only [hu]⟩
  have hm : (m:ℝ)≤1+w/d := by
    have hf := Nat.floor_le (div_nonneg hw hd.le)
    unfold m
    push_cast
    linarith only [hf]
  calc
    _ ≤ μ.real (⋃ i, E i) := measureReal_mono hsub
    _ ≤ ∑ i, μ.real (E i) := measureReal_iUnion_fintype_le E
    _ ≤ ∑ _ : Fin m, C := Finset.sum_le_sum (fun i _ => h _)
    _ = (m:ℝ)*C := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hm hC

end KacLimitSet2611
