import KacLimitSet2611.LowRankCorrectionBound

/-! Uniform mesh bounds for the determinant on the interval endpoint indices. -/
open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

theorem abs_matrix_mul_entry_le {ι κ τ : Type*} [Fintype κ]
    (A : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) {a b : ℝ} (ha : 0≤a)
    (hA : ∀ i j, |A i j|≤a) (hB : ∀ i j, |B i j|≤b) (i : ι) (j : τ) :
    |(A*B) i j| ≤ (Fintype.card κ:ℝ)*(a*b) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ l : κ, |A i l*B l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : κ, a*b := by
      apply Finset.sum_le_sum
      intro l _
      rw [abs_mul]
      exact mul_le_mul (hA i l) (hB l j) (abs_nonneg _) ha
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

noncomputable def blockCorrectionConstant (k : ℕ) (C : ℝ) : ℝ :=
  ((k+k).factorial:ℝ)*(1+((k:ℝ)+1)*C^5+C^2)^(k+k)

theorem blockCorrectionConstant_pos (k : ℕ) {C : ℝ} (hC : 1≤C) :
    0 < blockCorrectionConstant k C := by
  unfold blockCorrectionConstant
  have h₀ : 0≤C := zero_le_one.trans hC
  positivity

theorem abs_det_block_correction_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R B Q : Matrix ι ι ℝ) (U X : Matrix ι κ ℝ) (F : Matrix κ κ ℝ) (Y : Matrix κ ι ℝ)
    {L δ C : ℝ} (hδ : 0≤δ) (hC : 1≤C) (hlen : δ*(Fintype.card ι:ℝ)=L)
    (hB : ∀ i j, |B i j|≤C*δ^2) (hX : ∀ i j, |X i j|≤C*δ)
    (hY : ∀ i j, |Y i j|≤C*δ) (hU : ∀ i j, |U i j|≤C)
    (hF : ∀ i j, |F i j|≤C) (hQ : ∀ i j, |Q i j|≤C)
    (hR : ∀ v, euclideanVectorNorm (R⁻¹ *ᵥ v)≤C*euclideanVectorNorm v) :
    let Z := F*U.transpose+Y*Q
    let U₁ := fromCols X (-(B*U))
    let U₂ := fromCols (0 : Matrix ι κ ℝ) U
    let V₁ := fromRows U.transpose Z
    let V₂ := fromRows (0 : Matrix κ ι ℝ) (-Y)
    |(1+V₁*R⁻¹*U₁+V₂*U₂).det| ≤
      blockCorrectionConstant (Fintype.card κ) C*(1+L)^(3*(Fintype.card κ+Fintype.card κ)) := by
  dsimp only
  let k : ℝ := Fintype.card κ
  let a := C^2*(1+L)
  let b := (k+1)*a
  let Z := F*U.transpose+Y*Q
  let U₁ := fromCols X (-(B*U))
  let U₂ := fromCols (0 : Matrix ι κ ℝ) U
  let V₁ := fromRows U.transpose Z
  let V₂ := fromRows (0 : Matrix κ ι ℝ) (-Y)
  have hk : 0≤k := Nat.cast_nonneg _
  have hL : 0≤L := by rw [←hlen]; positivity
  have h₀ : 0≤C := zero_le_one.trans hC
  have hCa : C≤a := by
    have hC₂ : C≤C^2 := by nlinarith [mul_nonneg h₀ (sub_nonneg.mpr hC)]
    dsimp only [a]
    nlinarith [mul_nonneg (sq_nonneg C) hL]
  have ha : 0≤a := h₀.trans hCa
  have hab : a≤b := by
    dsimp only [b]
    nlinarith [mul_nonneg hk ha]
  have hb : 0≤b := ha.trans hab
  have hU₁ (i : ι) (j : κ ⊕ κ) : |U₁ i j|≤a*δ := by
    rcases j with j | j
    · exact (hX i j).trans (mul_le_mul_of_nonneg_right hCa hδ)
    · change |-(B*U) i j|≤_
      rw [abs_neg]
      have h := abs_matrix_mul_entry_le B U (mul_nonneg h₀ (sq_nonneg δ)) hB hU i j
      calc
        _ ≤ (Fintype.card ι:ℝ)*(C*δ^2*C) := h
        _ = (C^2*L)*δ := by rw [←hlen]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by
          dsimp only [a]
          nlinarith [sq_nonneg C]) hδ
  have hU₂ (i : ι) (j : κ ⊕ κ) : |U₂ i j|≤C := by
    rcases j with j | j
    · change |(0:ℝ)|≤C
      rwa [abs_zero]
    · exact hU i j
  have hV₁ (i : κ ⊕ κ) (j : ι) : |V₁ i j|≤b := by
    rcases i with i | i
    · exact (hU j i).trans (hCa.trans hab)
    · change |Z i j|≤b
      have h₁ := abs_matrix_mul_entry_le F U.transpose h₀ hF (fun i j => hU j i) i j
      have h₂ := abs_matrix_mul_entry_le Y Q (mul_nonneg h₀ hδ) hY hQ i j
      dsimp only [Z,Matrix.add_apply]
      calc
        _ ≤ (Fintype.card κ:ℝ)*(C*C)+(Fintype.card ι:ℝ)*(C*δ*C) :=
          (abs_add_le _ _).trans (add_le_add h₁ h₂)
        _ = k*C^2+C^2*L := by rw [←hlen]; simp only [k]; ring
        _ ≤ b := by
          dsimp only [b,a]
          nlinarith [mul_nonneg (sq_nonneg C) (add_nonneg (by norm_num : 0≤(1:ℝ)) (mul_nonneg hk hL))]
  have hV₂ (i : κ ⊕ κ) (j : ι) : |V₂ i j|≤C*δ := by
    rcases i with i | i
    · change |(0:ℝ)|≤C*δ
      rw [abs_zero]
      exact mul_nonneg h₀ hδ
    · change |-(Y i j)|≤C*δ
      simpa only [abs_neg] using hY i j
  have h := abs_det_low_rank_correction_le R U₁ U₂ V₁ V₂ hδ hlen ha hb h₀ h₀ hU₁ hU₂ hV₁ hV₂ hR
  apply h.trans
  let K := 1+(k+1)*C^5+C^2
  have he : C*a*b=(k+1)*C^5*(1+L)^2 := by dsimp only [a,b]; ring
  have hK : 1+(C*a*b+C*C)*L ≤ K*(1+L)^3 := by
    rw [he]
    have hbase : 1≤1+L := le_add_of_nonneg_right hL
    have hbase₁ : 1≤(1+L)^3 := one_le_pow₀ hbase
    have hbase₂ : L≤(1+L)^3 := by
      exact (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1)).trans (le_self_pow₀ hbase (by norm_num))
    have hbase₃ : (1+L)^2*L≤(1+L)^3 := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by norm_num)) (sq_nonneg _)
    have hA : 0≤(k+1)*C^5 := by positivity
    calc
      _ = 1+((k+1)*C^5)*((1+L)^2*L)+C^2*L := by ring
      _ ≤ (1+L)^3+((k+1)*C^5)*(1+L)^3+C^2*(1+L)^3 :=
        add_le_add (add_le_add hbase₁ (mul_le_mul_of_nonneg_left hbase₃ hA))
          (mul_le_mul_of_nonneg_left hbase₂ (sq_nonneg C))
      _ = _ := by dsimp only [K]; ring
  rw [Fintype.card_sum]
  calc
    _ ≤ (((Fintype.card κ+Fintype.card κ).factorial):ℝ)*
        (K*(1+L)^3)^(Fintype.card κ+Fintype.card κ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact pow_le_pow_left₀ (by positivity) hK _
    _ = _ := by
      rw [mul_pow,←pow_mul,←mul_assoc]
      rfl

end KacLimitSet2611
