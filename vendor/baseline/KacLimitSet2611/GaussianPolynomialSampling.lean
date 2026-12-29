import KacLimitSet2611.ProjectedGramDeterminant
import KacLimitSet2611.GaussianFiniteForm
import KacLimitSet2611.ReciprocalCoreRootCounts

/-! Project the Gaussian coefficient vector onto averages of disjoint
consecutive blocks. The projected sampling matrix is a scaled Vandermonde. -/
open Matrix MeasureTheory Set
open scoped BigOperators Matrix

namespace KacLimitSet2611

private def samplingBlockEmbedding {m h N : ℕ} (hfits : m*h ≤ N) (j : Fin m) :
    Fin h ↪ Fin N where
  toFun l := ⟨j.val*h+l.val, lt_of_lt_of_le (by
    rw [Nat.succ_mul]
    exact Nat.add_lt_add_left l.isLt _) ((Nat.mul_le_mul_right h j.isLt).trans hfits)⟩
  inj' := fun _ _ he => Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))

private def samplingBlock {m h N : ℕ} (hfits : m*h ≤ N) (j : Fin m) : Finset (Fin N) :=
  Finset.univ.map (samplingBlockEmbedding hfits j)

private theorem samplingBlock_disjoint {m h N : ℕ} (hfits : m*h ≤ N) {i j : Fin m}
    (hij : i ≠ j) : Disjoint (samplingBlock hfits i) (samplingBlock hfits j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  obtain ⟨l,_,hl⟩ := Finset.mem_map.mp hxi
  obtain ⟨k,_,hk⟩ := Finset.mem_map.mp hxj
  have he : i.val*h+l.val=j.val*h+k.val := (congrArg Fin.val hl).trans (congrArg Fin.val hk).symm
  rcases lt_or_gt_of_ne hij with h₁ | h₂
  · have hlt : i.val*h+l.val < (i.val+1)*h := by rw [Nat.add_mul,one_mul]; omega
    have hle : (i.val+1)*h ≤ j.val*h := Nat.mul_le_mul_right h h₁
    omega
  · have hlt : j.val*h+k.val < (j.val+1)*h := by rw [Nat.add_mul,one_mul]; omega
    have hle : (j.val+1)*h ≤ i.val*h := Nat.mul_le_mul_right h h₂
    omega

private noncomputable def samplingProjection {m h N : ℕ} (hfits : m*h ≤ N) :
    Matrix (Fin N) (Fin m) ℝ :=
  fun l j => if l ∈ samplingBlock hfits j then (Real.sqrt h)⁻¹ else 0

private theorem samplingProjection_orthonormal {m h N : ℕ}
    (hfits : m*h ≤ N) (hh : 0 < h) :
    (samplingProjection hfits).transpose*samplingProjection hfits=1 := by
  ext i j
  by_cases he : i=j
  · subst j
    simp only [Matrix.mul_apply,transpose_apply,Matrix.one_apply_eq]
    have term (l : Fin N) : samplingProjection hfits l i*samplingProjection hfits l i =
        if l∈samplingBlock hfits i then ((Real.sqrt h)⁻¹)^2 else 0 := by
      unfold samplingProjection
      split_ifs <;> simp [pow_two]
    simp_rw [term,Finset.sum_ite_mem,Finset.univ_inter,Finset.sum_const, nsmul_eq_mul,
      samplingBlock,Finset.card_map,Finset.card_univ,Fintype.card_fin,inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg h)]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hh.ne')
  · have hdis := (Finset.disjoint_left.mp (samplingBlock_disjoint hfits he))
    have term (l : Fin N) : samplingProjection hfits l i*samplingProjection hfits l j=0 := by
      unfold samplingProjection
      split_ifs with hi hj
      · exact (hdis hi hj).elim
      · simp
      · simp
      · simp
    simp only [Matrix.mul_apply,transpose_apply,term,Finset.sum_const_zero,Matrix.one_apply_ne he]

private noncomputable def polynomialSamplingMatrix {m : ℕ} (N : ℕ) (y : Fin m → ℝ) :
    Matrix (Fin m) (Fin N) ℝ :=
  fun i l => (y i)^l.val/(Real.sqrt (N:ℝ))

private theorem polynomialSamplingMatrix_mul_projection {m h N : ℕ} (hfits : m*h ≤ N)
    (y : Fin m → ℝ) :
    polynomialSamplingMatrix N y * samplingProjection hfits =
      diagonal (fun i => ∑ l : Fin h, (y i)^l.val/(Real.sqrt (N:ℝ)*Real.sqrt (h:ℝ))) *
        Matrix.vandermonde (fun i => (y i)^h) := by
  ext i j
  rw [Matrix.mul_apply,diagonal_mul]
  have hterm (l : Fin N) : polynomialSamplingMatrix N y i l*samplingProjection hfits l j =
      if l∈samplingBlock hfits j then (y i)^l.val/(Real.sqrt (N:ℝ)*Real.sqrt (h:ℝ)) else 0 := by
    unfold polynomialSamplingMatrix samplingProjection
    split_ifs <;> simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  simp_rw [hterm,Finset.sum_ite_mem,Finset.univ_inter]
  rw [samplingBlock,Finset.sum_map,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  change (y i)^(j.val*h+l.val)/(Real.sqrt (N:ℝ)*Real.sqrt (h:ℝ)) =
    (y i)^l.val/(Real.sqrt (N:ℝ)*Real.sqrt (h:ℝ))*((y i)^h)^j.val
  rw [pow_add,←pow_mul,Nat.mul_comm h]
  ring

private theorem half_le_pow_of_near_one {h k : ℕ} {s y : ℝ}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hsh : (h:ℝ)*s ≤ 1/2) (hy : 1-s ≤ y) (hk : k ≤ h) :
    1/2 ≤ y^k := by
  have hb := one_add_mul_le_pow (a := -s) (by linarith) k
  have hk' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) hs
  calc
    _ ≤ 1+(k:ℝ)*(-s) := by linarith only [hsh,hk']
    _ ≤ (1+ -s)^k := hb
    _ ≤ y^k := pow_le_pow_left₀ (by linarith) (by linarith) _

private theorem pow_sub_lower_of_near_one {h : ℕ} {x y s : ℝ}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hsh : (h:ℝ)*s ≤ 1/2)
    (hx : 1-s ≤ x) (hxy : x < y) :
    ((h:ℝ)/2)*(y-x) ≤ y^h-x^h := by
  have hd : ∀ z : ℝ, HasDerivAt (fun z : ℝ => z^h) ((h:ℝ)*z^(h-1)) z := fun z => hasDerivAt_pow h z
  obtain ⟨z,hz,hder⟩ := exists_hasDerivAt_eq_slope (fun z : ℝ => z^h)
    (fun z => (h:ℝ)*z^(h-1)) hxy
    ((continuous_id.pow h).continuousOn) (fun z _ => hd z)
  have hpow := half_le_pow_of_near_one hs hs₁ hsh (hx.trans hz.1.le) (Nat.sub_le h 1)
  have hbound : (h:ℝ)/2 ≤ (h:ℝ)*z^(h-1) := by
    simpa only [mul_one_div,mul_one] using mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg h)
  rw [hder] at hbound
  exact (le_div_iff₀ (sub_pos.mpr hxy)).mp hbound

theorem gaussianPolynomial_samples_small_le {n m h : ℕ} {s δ ε : ℝ} (hm : 0 < m) (hh : 0 < h)
    (hfits : m*h ≤ n+1) (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hsh : (h:ℝ)*s ≤ 1/2)
    (hδ : 0 < δ) (hδ₁ : (h:ℝ)*δ/2 ≤ 1) (hε : 0 ≤ ε)
    (y : Fin m → ℝ) (hy : ∀ i, y i ∈ Icc (1-s) 1)
    (hgap : ∀ i j, i < j → δ ≤ y j-y i) :
    gaussianCoefficientMeasure.real
      {ξ | ∀ i, |kacEval ξ n (y i)/Real.sqrt ((n:ℝ)+1)| ≤ ε} ≤
      (((h:ℝ)/(2*((n:ℝ)+1)))^m*(((h:ℝ)*δ/2)^(m*m)))⁻¹*(2*ε)^m := by
  let N := n+1
  let A := polynomialSamplingMatrix N y
  let W := samplingProjection hfits
  let a (i : Fin m) := ∑ l : Fin h, (y i)^l.val/(Real.sqrt (N:ℝ)*Real.sqrt (h:ℝ))
  let z (i : Fin m) := (y i)^h
  let c := (h:ℝ)/(2*(N:ℝ))
  let d := (h:ℝ)*δ/2
  let D := c^m*d^(m*m)
  have hc : 0 < c := by unfold c N; positivity
  have hd : 0 < d := by unfold d; positivity
  have hD : 0 < D := mul_pos (pow_pos hc _) (pow_pos hd _)
  have hN : 0 < (N:ℝ) := by unfold N; positivity
  have hhh : 0 < (h:ℝ) := Nat.cast_pos.mpr hh
  have hhN : (h:ℝ) ≤ N := by
    exact_mod_cast (show h ≤ N from (Nat.le_mul_of_pos_left _ hm).trans hfits)
  have ha (i : Fin m) : c ≤ |a i| := by
    have hden : Real.sqrt (N:ℝ)*Real.sqrt (h:ℝ) ≤ N := by
      exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhN) (Real.sqrt_nonneg _)).trans_eq
        (by rw [←pow_two,Real.sq_sqrt hN.le])
    have hb (l : Fin h) : 1/(2*(N:ℝ)) ≤ (y i)^l.val/(Real.sqrt (N:ℝ)*Real.sqrt (h:ℝ)) := by
      calc
        _ = (1/2)/(N:ℝ) := by ring
        _ ≤ (1/2)/(Real.sqrt (N:ℝ)*Real.sqrt (h:ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
        _ ≤ _ := div_le_div_of_nonneg_right
          (half_le_pow_of_near_one hs hs₁ hsh (hy i).1 l.isLt.le) (by positivity)
    apply le_trans _ (le_abs_self (a i))
    calc
      _ = ∑ _ : Fin h, 1/(2*(N:ℝ)) := by simp [c,nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := Finset.sum_le_sum (fun l _ => hb l)
  have hz (i j : Fin m) (hij : i < j) : d ≤ |z j-z i| := by
    have hdiff := hgap i j hij
    have hxy : y i < y j := sub_pos.mp (hδ.trans_le hdiff)
    have hb := pow_sub_lower_of_near_one hs hs₁ hsh (hy i).1 hxy
    calc
      d = ((h:ℝ)/2)*δ := by unfold d; ring
      _ ≤ _ := ((mul_le_mul_of_nonneg_left hdiff (by positivity : (0:ℝ)≤(h:ℝ)/2)).trans hb).trans
        (le_abs_self (z j-z i))
  have hAW : A*W=diagonal a*Matrix.vandermonde z :=
    polynomialSamplingMatrix_mul_projection hfits y
  have hv : D ≤ |(A*W).det| := by
    rw [hAW]
    exact abs_det_scaled_vandermonde_ge a z hc.le hd.le hδ₁ ha hz
  have hS : (A*A.transpose).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose A
  have hdet : D^2 ≤ (A*A.transpose).det := by
    have hd' := det_ge_square_of_gram_sub_posSemidef (A*A.transpose) (A*W) hS
      (gram_projection_difference_posSemidef A W (samplingProjection_orthonormal hfits hh))
    exact (by simpa only [sq_abs] using pow_le_pow_left₀ hD.le hv 2 : D^2 ≤ (A*W).det^2).trans hd'
  have hPD : (A*A.transpose).PosDef := (hS.posDef_iff_det_ne_zero).mpr
    (lt_of_lt_of_le (pow_pos hD 2) hdet).ne'
  have he (ξ : ℕ → ℝ) (i : Fin m) :
      gaussianFiniteForm (A i) ξ=kacEval ξ n (y i)/Real.sqrt ((n:ℝ)+1) := by
    unfold gaussianFiniteForm kacEval
    rw [Finset.sum_div,←Fin.sum_univ_eq_sum_range _ (n+1)]
    apply Finset.sum_congr rfl
    intro j _
    change ((y i)^j.val/Real.sqrt (N:ℝ))*ξ j=ξ j*(y i)^j.val/Real.sqrt ((n:ℝ)+1)
    simp only [N,Nat.cast_add,Nat.cast_one]
    ring
  simpa only [he,D,c,d,N,Nat.cast_add,Nat.cast_one] using
    gaussianFiniteMatrix_small_box_le A hPD hD hdet hε

end KacLimitSet2611
