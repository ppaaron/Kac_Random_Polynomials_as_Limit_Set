import KacLimitSet2611.GaussianFiniteCoreEvents
import KacLimitSet2611.FixedIntervalSignCount

/-! On a good grid the finite section has a simple zero exactly in the
cells where the full Gaussian series changes sign. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology

namespace KacLimitSet2611

theorem gaussianFiniteCore_count_eq_of_good (n : ℕ) (ξ : ℕ → ℝ)
    (hb : 0 < gaussianFiniteCoreEndpoint n)
    (hδ : 0 < gaussianFiniteCoreStep n)
    (hξ : ∀ j, |ξ j|≤((n:ℝ)+1)*((j:ℝ)+1))
    (hsimple : ∀ t, gaussianRegularProcess t ξ=0 →
      deriv (fun u => gaussianRegularProcess u ξ) t≠0)
    (hgood : ξ∉gaussianFiniteCoreBad n)
    (hGridNonzero : ∀ j, gaussianRegularProcess (gaussianFiniteCorePoint n j) ξ ≠ 0)
    (hclose : ∀ t∈Icc (-gaussianFiniteCoreEndpoint n) (gaussianFiniteCoreEndpoint n),
      |gaussianRegularProcess t ξ-(Real.cosh t)⁻¹*kacEval ξ n (Real.tanh t)|≤(gaussianFiniteCoreStep n)^2) :
    {y | y∈Icc (-Real.tanh (gaussianFiniteCoreEndpoint n)) (Real.tanh (gaussianFiniteCoreEndpoint n))
      ∧ kacEval ξ n y=0}.ncard =
      gaussianIntervalZeroCount (-gaussianFiniteCoreEndpoint n) (gaussianFiniteCoreEndpoint n) ξ := by
  let b := gaussianFiniteCoreEndpoint n
  let m := gaussianFiniteCoreMesh n
  let δ := gaussianFiniteCoreStep n
  let M := ((n:ℝ)+1)^5
  let x := gaussianFiniteCorePoint n
  let y (j : ℕ) := Real.tanh (x j)
  let P := kacEval ξ n
  let F (j : ℕ) := gaussianRegularProcess (x j) ξ
  let T (j : ℕ) := (Real.cosh (x j))⁻¹*P (y j)
  have hb' : -b≤b := by linarith
  have hx : Monotone x := gaussianGridPoint_mono hb' m
  have hy : Monotone y := real_tanh_strictMono.monotone.comp hx
  have hw (j : ℕ) : x (j+1)-x j=δ := gaussianGridPoint_succ_sub _ _ _ _
  have hyw (j : ℕ) : y (j+1)-y j≤δ := by
    have hh := real_tanh_le_one_mul_distance (x j) (x (j+1))
    change |y (j+1)-y j|≤|x (j+1)-x j| at hh
    rwa [hw,abs_of_pos hδ,abs_of_nonneg (sub_nonneg.mpr (hy (Nat.le_succ j)))] at hh
  have hnodes : ξ∉gaussianFiniteCoreSmallNodes n := fun h => hgood (Or.inl (Or.inl h))
  have hrep : ξ∉gaussianFiniteCoreRepeatedCells n := fun h => hgood (Or.inl (Or.inr h))
  have hpairs : ξ∉gaussianFiniteCoreSmallPairs n := fun h => hgood (Or.inr h)
  have hmargin (j : ℕ) (hj : j ≤ m+1) : δ^2 < |F j| := by
    apply lt_of_not_ge
    intro hh
    exact hnodes (mem_iUnion.mpr ⟨⟨j,by omega⟩,hh⟩)
  have hClose (j : ℕ) (hj : j ≤ m+1) : |F j-T j|≤δ^2 :=
    hclose (x j) (gaussianFiniteCorePoint_mem hb.le hj)
  have hSign (j : ℕ) (hj : j ≤ m+1) : (F j<0 ↔ P (y j)<0) ∧ (0<F j ↔ 0<P (y j)) := by
    have h := sign_of_close_with_margin (sq_nonneg δ) (hmargin j hj) (hClose j hj)
    have hp : 0 < (Real.cosh (x j))⁻¹ := inv_pos.mpr (Real.cosh_pos _)
    simpa only [T,mul_neg_iff,mul_pos_iff,hp,not_lt_of_ge hp.le,false_and,true_and,or_false] using h
  have hne (j : ℕ) (hj : j ≤ m+1) : P (y j)≠0 := by
    have h := hmargin j hj
    have hF : F j≠0 := abs_pos.mp ((sq_nonneg δ).trans_lt h)
    rcases lt_or_gt_of_ne hF with hl | hr
    · exact ((hSign j hj).1.mp hl).ne
    · exact ((hSign j hj).2.mp hr).ne'
  have hNoBad (j : ℕ) (hj : j < m+1) :
      ¬ ((∃ z∈Icc (y j) (y (j+1)), P z=0 ∧ deriv P z=0) ∨
        ¬ {z | z∈Icc (y j) (y (j+1)) ∧ P z=0}.Subsingleton) := by
    intro hbad
    have hdiff : ContDiff ℝ 2 P := contDiff_kacEval ξ n
    obtain ⟨z,w,hz,hw',hz₀,hw₀⟩ := exists_zero_and_critical_of_bad_zero_cell hdiff.continuous hbad
    have hcoeff (i : ℕ) (hi : i≤n) : |ξ i|≤((n:ℝ)+1)^2 := by
      have h : (i:ℝ)+1≤(n:ℝ)+1 := add_le_add (Nat.cast_le.mpr hi) le_rfl
      exact (hξ i).trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_left h (by positivity))
    have hderiv (t : ℝ) (ht : t∈Icc (y j) (y (j+1))) : ‖deriv (deriv P) t‖≤M := by
      have ht₁ : |t|≤1 := abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le.trans ht.1,
        ht.2.trans (Real.tanh_lt_one _).le⟩
      have h := norm_second_deriv_kacEval_le ξ n (sq_nonneg ((n:ℝ)+1)) hcoeff ht₁
      simpa only [M,←pow_add,show (2:ℕ)+3=5 by norm_num] using h
    have hP (k : ℕ) (hk : y k∈Icc (y j) (y (j+1))) : |P (y k)|≤M*δ^2 := by
      have h := norm_le_quadratic_of_zero_and_critical hdiff hz hw' hk (by positivity : 0≤M)
        hderiv hz₀ hw₀
      rw [Real.norm_eq_abs] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sub_nonneg.mpr (hy (Nat.le_succ j))) (hyw j) 2) (by positivity))
    have hS (k : ℕ) (hk : k ≤ m+1) (hk' : y k∈Icc (y j) (y (j+1))) : |F k|≤(M+1)*δ^2 := by
      have he : F k=(F k-T k)+T k := by ring
      rw [he]
      have hh : |T k|≤M*δ^2 := by
        change |(Real.cosh (x k))⁻¹*P (y k)|≤_
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos _).le)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (Real.one_le_cosh _))).trans (hP _ hk')
      exact (abs_add_le _ _).trans ((add_le_add (hClose k hk) hh).trans (by ring_nf; rfl))
    exact hpairs (mem_iUnion.mpr ⟨⟨j,hj⟩,
      hS j hj.le ⟨le_rfl,hy (Nat.le_succ j)⟩,
      hS (j+1) (Nat.succ_le_of_lt hj) ⟨hy (Nat.le_succ j),le_rfl⟩⟩)
  have hfin : {t | t∈Icc (y 0) (y (m+1)) ∧ P t=0}.Finite := by
    have hp : kacPolynomial ξ n≠0 := by
      intro h
      exact hne 0 (Nat.zero_le _) (by
        change kacEval ξ n (y 0) = 0
        rw [←kacPolynomial_eval,h,Polynomial.eval_zero])
    apply (Polynomial.finite_setOf_isRoot hp).subset
    intro t ht
    change (kacPolynomial ξ n).eval t=0
    rw [kacPolynomial_eval]
    exact ht.2
  have hPcount := interval_ncard_eq_sum_sign_grid (contDiff_kacEval ξ n).continuous y hy (m+1)
    hfin hne
    (fun j hj => not_not.mp fun h => hNoBad j hj (Or.inr h))
    (fun j hj t ht h₀ hd => hNoBad j hj (Or.inl ⟨t,ht,h₀,hd⟩))
  have hFcount := gaussianGridSignCount_eq_zeroCount_of_cell_le_one hb' m ξ
    hGridNonzero
    hsimple (fun j hj => by
      change gaussianIntervalZeroCount (x j) (x (j+1)) ξ ≤ 1
      have hh : ¬2≤gaussianIntervalZeroCount (x j) (x (j+1)) ξ := fun h =>
        hrep (mem_iUnion.mpr ⟨⟨j,hj⟩,h⟩)
      omega)
  have hEq : (∑ j ∈ Finset.range (m+1), if P (y j)*P (y (j+1))<0 then (1:ℕ) else 0)=
      gaussianGridSignCount (-b) b m ξ := by
    unfold gaussianGridSignCount
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h₁ := hSign j hj'.le
    have h₂ := hSign (j+1) (Nat.succ_le_of_lt hj')
    change (if P (y j)*P (y (j+1))<0 then (1:ℕ) else 0) =
      (if F j*F (j+1)<0 then (1:ℕ) else 0)
    simp only [mul_neg_iff,h₁.1,h₁.2,h₂.1,h₂.2]
  have hleft : y 0= -Real.tanh b := by
    change Real.tanh (gaussianGridPoint (-b) b m 0)=_
    rw [gaussianGridPoint_zero,Real.tanh_neg]
  have hright : y (m+1)=Real.tanh b := by
    change Real.tanh (gaussianGridPoint (-b) b m (m+1))=_
    rw [gaussianGridPoint_last]
  rw [hleft,hright] at hPcount
  exact hPcount.trans (hEq.trans hFcount)

theorem ae_gaussianFiniteCore_count_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ξ : ℕ → Ω → ℕ → ℝ)
    (hξ : ∀ n, MeasurePreserving (ξ n) μ gaussianCoefficientMeasure) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop,
      {y | y∈Icc (-Real.tanh (gaussianFiniteCoreEndpoint n)) (Real.tanh (gaussianFiniteCoreEndpoint n))
        ∧ kacEval (ξ n ω) n y=0}.ncard =
        gaussianIntervalZeroCount (-gaussianFiniteCoreEndpoint n) (gaussianFiniteCoreEndpoint n) (ξ n ω) := by
  have hb := ae_eventually_notMem_of_summable_measureReal (μ := μ)
    (E := fun n => ξ n ⁻¹' gaussianFiniteCoreBad n) (by
      simpa only [fun n => (hξ n).measureReal_preimage
        (measurableSet_gaussianFiniteCoreBad n).nullMeasurableSet] using summable_gaussianFiniteCoreBad)
  have ha := ae_eventually_notMem_of_summable_measureReal (μ := μ)
    (E := fun n => ξ n ⁻¹' gaussianFiniteCoefficientEnvelopeBad n) (by
      simpa only [fun n => (hξ n).measureReal_preimage
        (measurableSet_gaussianFiniteCoefficientEnvelopeBad n).nullMeasurableSet] using
        summable_gaussianFiniteCoefficientEnvelopeBad)
  have hP := ae_all_iff.mpr (fun n : ℕ =>
    (hξ n).quasiMeasurePreserving.ae gaussianRegularProcess_powerSeries_ae)
  have hs := ae_all_iff.mpr (fun n : ℕ =>
    (hξ n).quasiMeasurePreserving.ae gaussianRegularProcess_simple_zeros_ae)
  have hnz := ae_all_iff.mpr (fun n : ℕ =>
    (hξ n).quasiMeasurePreserving.ae
      (gaussianGrid_no_endpoint_zero_ae (-gaussianFiniteCoreEndpoint n) (gaussianFiniteCoreEndpoint n)))
  filter_upwards [hb,ha,hP,hs,hnz] with ω hωB hωA hωP hωS hωN
  filter_upwards [hωB,hωA,eventually_gaussianFiniteCoreLength_bounds,eventual_gaussianFiniteCoreStep_bounds,
    eventually_gaussianFiniteCore_truncation_error] with n hnB hnA hlen hstep ht
  dsimp only at hstep
  have henv (j : ℕ) : |ξ n ω j|≤((n:ℝ)+1)*((j:ℝ)+1) := by
    apply le_of_not_gt
    intro h
    exact hnA ⟨j,h⟩
  apply gaussianFiniteCore_count_eq_of_good n (ξ n ω) (by linarith [hlen.1]) hstep.1 henv
    (hωS n) hnB (hωN n (gaussianFiniteCoreMesh n))
  intro u hu
  rw [hωP n u]
  exact (ht (ξ n ω) henv u (abs_le.mpr hu)).trans hstep.2.2

end KacLimitSet2611
