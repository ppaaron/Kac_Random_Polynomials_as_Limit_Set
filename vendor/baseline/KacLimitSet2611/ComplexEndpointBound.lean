import KacLimitSet2611.EndpointFactorOverRing
import KacLimitSet2611.ComplexMatrixSpectral

/-! A polynomial bound for the two-dimensional correction at complex tilts. -/
open Matrix
open scoped Matrix BigOperators

namespace KacLimitSet2611

noncomputable def complexEndpointConstant (P : ℝ) : ℝ :=
  2*(1+4*(1+P)^3+(1+P))^2

theorem norm_complexEndpointCorrection_det_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ℂ) (P L δ : ℝ) (hp : ‖p‖ ≤ P) (hδ : 0 ≤ δ) (hlen : δ*(Fintype.card ι:ℝ) = L)
    (R : Matrix ι ι ℂ) (S : Matrix ι ι ℝ) (g h : ι → ℝ)
    (hg : ∀ i, |g i| ≤ δ) (hh : ∀ i, |h i| ≤ δ) (hS : ∀ i j, |S i j| ≤ 1)
    (hR : ∀ a b : ι → ℝ, ‖(fun i => (a i:ℂ)) ⬝ᵥ R⁻¹ *ᵥ (fun i => (b i:ℂ))‖ ≤
      2*(euclideanVectorNorm a*euclideanVectorNorm b)) :
    let gC := fun i => (g i:ℂ)
    let hC := fun i => (h i:ℂ)
    ‖(1+EndpointFactor.updateV₁ p gC (S.map Complex.ofReal)*R⁻¹*
      EndpointFactor.updateU₁ p gC hC+EndpointFactor.updateV₂ gC*EndpointFactor.updateU₂ p).det‖ ≤
      complexEndpointConstant P*(1+L)^4 := by
  dsimp only
  let gC := fun i => (g i:ℂ)
  let hC := fun i => (h i:ℂ)
  let V := EndpointFactor.updateV₁ p gC (S.map Complex.ofReal)
  let U := EndpointFactor.updateU₁ p gC hC
  let V₂ := EndpointFactor.updateV₂ gC
  let U₂ := EndpointFactor.updateU₂ (ι := ι) p
  let t := 1+P
  let K := 1+4*t^3+t
  have hP : 0 ≤ P := (norm_nonneg _).trans hp
  have ht : 1 ≤ t := by dsimp only [t]; linarith
  have hL : 0 ≤ L := hlen ▸ mul_nonneg hδ (Nat.cast_nonneg _)
  have hp' : ‖p‖ ≤ t := hp.trans (by dsimp only [t]; linarith)
  have hpm : ‖p-1‖ ≤ t := by
    have h := norm_sub_le p 1
    rw [norm_one] at h
    dsimp only [t]
    linarith
  let a (i : Fin 2) : ι → ℝ := if i=0 then fun _ => 1 else g ᵥ* S
  let c (i : Fin 2) : ℂ := if i=0 then 1 else -(p-1)
  let u (j : Fin 2) : ℂ := if j=0 then -p^2 else p^2
  let v (j : Fin 2) : ℂ := if j=0 then -p*(p-1) else -p^2
  have hc (i : Fin 2) : ‖c i‖ ≤ t := by
    by_cases hi : i=0
    · simpa only [c,hi,if_true,norm_one] using ht
    · simpa only [c,hi,if_false,norm_neg] using hpm
  have hu (j : Fin 2) : ‖u j‖ ≤ t^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg p) hp' 2
    by_cases hj : j=0 <;> simpa [u,hj,norm_pow] using h
  have hv (j : Fin 2) : ‖v j‖ ≤ t^2 := by
    by_cases hj : j=0
    · simp only [v,hj,if_true,norm_mul,norm_neg]
      exact (mul_le_mul hp' hpm (norm_nonneg _) (zero_le_one.trans ht)).trans_eq
        ((pow_two t).symm)
    · simp only [v,hj,if_false,norm_neg,norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hp' 2
  have hcast (l : ι) : (gC ᵥ* S.map Complex.ofReal) l = ((g ᵥ* S) l : ℂ) := by
    simp only [gC,vecMul,dotProduct,map_apply,Complex.ofReal_sum,Complex.ofReal_mul]
  have hV (i : Fin 2) : (fun l => V i l) = c i • (fun l => (a i l:ℂ)) := by
    funext l
    by_cases hi : i=0 <;>
      simp [V,EndpointFactor.updateV₁,c,a,hi,Pi.smul_apply,smul_eq_mul,hcast]
  have hU (j : Fin 2) : (fun l => U l j) = u j • gC+v j • hC := by
    funext l
    by_cases hj : j=0 <;>
      (simp [U,EndpointFactor.updateU₁,u,v,gC,hC,hj,Pi.smul_apply,smul_eq_mul,sub_eq_add_neg]
       <;> try ring)
  have ha (i : Fin 2) (l : ι) : |a i l| ≤ 1+L := by
    by_cases hi : i=0
    · simp [a,hi,hL]
    · simp only [a,hi,if_false,vecMul,dotProduct]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ _ : ι, δ := by
          apply Finset.sum_le_sum
          intro k _
          rw [abs_mul]
          exact (mul_le_mul (hg k) (hS k l) (abs_nonneg _) hδ).trans_eq (mul_one _)
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
          rw [mul_comm,hlen]
          linarith
  let B (a b : ι → ℝ) := (fun l => (a l:ℂ)) ⬝ᵥ R⁻¹ *ᵥ (fun l => (b l:ℂ))
  have hB (i : Fin 2) (j : ι → ℝ) (hj : ∀ l, |j l| ≤ δ) :
      ‖B (a i) j‖ ≤ 2*L*(1+L) := by
    have ha' := euclideanVectorNorm_le_of_entries (a i) (by linarith : 0 ≤ 1+L) (ha i)
    have hb' := euclideanVectorNorm_le_of_entries j hδ hj
    calc
      _ ≤ 2*(euclideanVectorNorm (a i)*euclideanVectorNorm j) := hR _ _
      _ ≤ 2*((Real.sqrt (Fintype.card ι)*(1+L))*(Real.sqrt (Fintype.card ι)*δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul ha' hb' (euclideanVectorNorm_nonneg _)
          (by positivity)) (by norm_num)
      _ = _ := by
        rw [show 2*((Real.sqrt (Fintype.card ι)*(1+L))*(Real.sqrt (Fintype.card ι)*δ)) =
          2*(δ*(Real.sqrt (Fintype.card ι))^2)*(1+L) by ring,Real.sq_sqrt (Nat.cast_nonneg _),hlen]
  have hentry (i j : Fin 2) :
      (V*R⁻¹*U) i j = c i*(u j*B (a i) g+v j*B (a i) h) := by
    rw [Matrix.mul_assoc]
    change (fun l => V i l) ⬝ᵥ R⁻¹ *ᵥ (fun l => U l j) = _
    rw [hV,hU,Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_smul,
      smul_dotProduct,dotProduct_add,dotProduct_smul,dotProduct_smul]
    rfl
  have hprod (i j : Fin 2) : ‖(V*R⁻¹*U) i j‖ ≤ 4*t^3*L*(1+L) := by
    rw [hentry,norm_mul]
    have hg' := hB i g hg
    have hh' := hB i h hh
    have h₁ : ‖u j*B (a i) g‖ ≤ t^2*(2*L*(1+L)) := by
      rw [norm_mul]
      exact mul_le_mul (hu j) hg' (norm_nonneg _) (sq_nonneg _)
    have h₂ : ‖v j*B (a i) h‖ ≤ t^2*(2*L*(1+L)) := by
      rw [norm_mul]
      exact mul_le_mul (hv j) hh' (norm_nonneg _) (sq_nonneg _)
    have ha' := (norm_add_le (u j*B (a i) g) (v j*B (a i) h)).trans (add_le_add h₁ h₂)
    exact (mul_le_mul (hc i) ha' (norm_nonneg _) (zero_le_one.trans ht)).trans_eq (by ring)
  have hV₂ (i : Fin 2) (l : ι) : ‖V₂ i l‖ ≤ δ := by
    by_cases hi : i=0
    · simpa [V₂,EndpointFactor.updateV₂,hi] using hδ
    · simpa [V₂,EndpointFactor.updateV₂,hi,gC,Complex.norm_real,Real.norm_eq_abs] using hg l
  have hU₂ (l : ι) (j : Fin 2) : ‖U₂ l j‖ ≤ t := by
    by_cases hj : j=0
    · simpa [U₂,EndpointFactor.updateU₂,hj] using zero_le_one.trans ht
    · simpa [U₂,EndpointFactor.updateU₂,hj] using hp'
  have hprod₂ (i j : Fin 2) : ‖(V₂*U₂) i j‖ ≤ t*L := by
    rw [Matrix.mul_apply]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : ι, δ*t := Finset.sum_le_sum (fun l _ => by
        rw [norm_mul]
        exact mul_le_mul (hV₂ i l) (hU₂ l j) (norm_nonneg _) hδ)
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [show (Fintype.card ι:ℝ)*(δ*t) = t*(δ*(Fintype.card ι:ℝ)) by ring,hlen]
  let M : Matrix (Fin 2) (Fin 2) ℂ := 1+V*R⁻¹*U+V₂*U₂
  have hM (i j : Fin 2) : ‖M i j‖ ≤ K*(1+L)^2 := by
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ) i j‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split <;> simp
    have hb : 1+4*t^3*L*(1+L)+t*L ≤ K*(1+L)^2 := by
      have ht0 : 0 ≤ t := zero_le_one.trans ht
      have h4 : 0 ≤ 4*t^3 := by positivity
      have hle : L*(1+L) ≤ (1+L)^2 := by nlinarith [sq_nonneg L]
      have hle' : L ≤ (1+L)^2 := by nlinarith [sq_nonneg L]
      dsimp only [K]
      nlinarith [mul_le_mul_of_nonneg_left hle h4,mul_le_mul_of_nonneg_left hle' ht0,sq_nonneg L]
    simp only [M,Matrix.add_apply]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h1 (hprod i j))) (hprod₂ i j))).trans hb
  change ‖M.det‖ ≤ _
  rw [Matrix.det_fin_two]
  apply (norm_sub_le _ _).trans
  have hK : 0 ≤ K*(1+L)^2 := by
    have ht0 : 0 ≤ t := zero_le_one.trans ht
    dsimp only [K]
    positivity
  simp only [norm_mul]
  refine (add_le_add
    (mul_le_mul (hM 0 0) (hM 1 1) (norm_nonneg _) hK)
    (mul_le_mul (hM 0 1) (hM 1 0) (norm_nonneg _) hK)).trans_eq ?_
  dsimp only [complexEndpointConstant,K,t]
  ring

end KacLimitSet2611
