import KacLimitSet2611.KacEndpointRootBounds

/-! Square-root prefix envelopes control analytic disks at their
natural scale. Many real roots then make the normalized values small. -/
open Set Metric
open scoped BigOperators

namespace KacLimitSet2611

private theorem finiteGeom_le_inv_sub {r : ℝ} (hr : 0≤r) (hr₁ : r<1) (n : ℕ) :
    (∑ j ∈ Finset.range n, r^j) ≤ (1-r)⁻¹ := by
  rw [←tsum_geometric_of_lt_one hr hr₁]
  exact (summable_geometric_of_lt_one hr hr₁).sum_le_tsum _ (fun _ _ => pow_nonneg hr _)

private theorem sqrtWeight_pow_bound {r : ℝ} (hr : 0≤r) (hr₁ : r<1) (j : ℕ) :
    Real.sqrt (1-r)*(Real.sqrt r)^j*Real.sqrt ((j:ℝ)+2) ≤ 2 := by
  let w := Real.sqrt (1-r)*(Real.sqrt r)^j*Real.sqrt ((j:ℝ)+2)
  have hδ := sub_pos.mpr hr₁
  have h := finiteGeom_le_inv_sub hr hr₁ (j+1)
  have h₁ : ((j:ℝ)+2)*r^j ≤ 2*(∑ i ∈ Finset.range (j+1), r^i) := by
    calc
      _ ≤ (2*((j:ℝ)+1))*r^j :=
        mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) j]) (pow_nonneg hr _)
      _ = 2*(∑ _ ∈ Finset.range (j+1),r^j) := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i hi =>
        pow_le_pow_of_le_one hr hr₁.le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))) (by norm_num)
  have hp : ((Real.sqrt r)^j)^2=r^j := by rw [←pow_mul,Nat.mul_comm j 2,pow_mul,Real.sq_sqrt hr]
  have h₂ : w^2≤2 := by
    unfold w
    rw [mul_pow,mul_pow,Real.sq_sqrt hδ.le,hp,Real.sq_sqrt (by positivity : 0≤(j:ℝ)+2)]
    calc
      _ = (1-r)*(((j:ℝ)+2)*r^j) := by ring
      _ ≤ (1-r)*(2*(1-r)⁻¹) :=
        mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h (by norm_num))) hδ.le
      _ = _ := by field_simp
  change w≤2
  by_contra! hcontr
  nlinarith only [h₂,mul_pos (sub_pos.mpr hcontr) (show 0<w+2 by linarith)]

private theorem sqrtWeight_geom_sum_bound {r : ℝ} (hr : 0≤r) (hr₁ : r<1) (n : ℕ) :
    Real.sqrt (1-r)*(∑ j ∈ Finset.range n,r^j*Real.sqrt ((j:ℝ)+2)) ≤ 4/(1-r) := by
  let q := Real.sqrt r
  have hq : 0≤q := Real.sqrt_nonneg _
  have hq₂ : q^2=r := Real.sq_sqrt hr
  have hq₁ : q<1 := by
    by_contra! h
    have h' := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) h 2
    linarith only [hq₂,h',hr₁]
  have hq' (j : ℕ) : q^j*q^j=r^j := by rw [←sq,←pow_mul,Nat.mul_comm j 2,pow_mul,hq₂]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range n,2*q^j := by
      apply Finset.sum_le_sum
      intro j _
      rw [←hq' j,show Real.sqrt (1-r)*(q^j*q^j*Real.sqrt ((j:ℝ)+2)) =
        (Real.sqrt (1-r)*q^j*Real.sqrt ((j:ℝ)+2))*q^j by ring]
      exact mul_le_mul_of_nonneg_right (sqrtWeight_pow_bound hr hr₁ j) (pow_nonneg hq _)
    _ = 2*(∑ j ∈ Finset.range n,q^j) := (Finset.mul_sum _ _ _).symm
    _ ≤ 2*(1-q)⁻¹ := mul_le_mul_of_nonneg_left (finiteGeom_le_inv_sub hq hq₁ _) (by norm_num)
    _ ≤ _ := by
      rw [←div_eq_mul_inv]
      apply (div_le_div_iff₀ (sub_pos.mpr hq₁) (sub_pos.mpr hr₁)).mpr
      nlinarith only [hq₂,sq_nonneg (q-1)]

theorem sqrt_mul_norm_kacLocalDisk_le_of_sqrt_prefix {ξ : ℕ → ℝ} {n : ℕ} {s H : ℝ}
    (hs : 0< s) (hs₁ : s≤1) (hH : 0≤H)
    (hpartial : ∀ k ≤ n+1, |∑ j ∈ Finset.range k, ξ j| ≤ H*Real.sqrt ((k:ℝ)+1))
    {z : ℂ} (hz : ‖z‖≤ s/2) :
    Real.sqrt s*‖kacComplexEval ξ n ((↑(1-s):ℂ)+z)‖ ≤ 28*H := by
  let q : ℂ := (↑(1-s):ℂ)+z
  let r := 1-s/2
  have hr : 0≤r := by unfold r; linarith only [hs₁]
  have hr₁ : r<1 := by unfold r; linarith only [hs]
  have hq : ‖q‖≤r := by
    have h := norm_add_le (↑(1-s):ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs₁)] at h
    unfold r q
    linarith only [h,hz]
  have hq' : ‖q-1‖≤3*(1-r) := by
    have he : q-1=(↑(-s):ℂ)+z := by simp only [q,Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_neg]; ring
    rw [he]
    have h := norm_add_le (↑(-s):ℂ) z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos hs] at h
    unfold r
    linarith only [h,hz]
  let S (k : ℕ) : ℂ := ∑ j ∈ Finset.range k, (ξ j:ℂ)
  have hS (k : ℕ) (hk : k≤n+1) : ‖S k‖≤H*Real.sqrt ((k:ℝ)+1) := by
    simpa only [S,←Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs] using hpartial k hk
  have he : kacComplexEval ξ n q =
      q^n*S (n+1)-(∑ j ∈ Finset.range n, (q^j*(q-1))*S (j+1)) := by
    unfold kacComplexEval
    rw [show (∑ j ∈ Finset.range (n+1), (ξ j:ℂ)*q^j)=
      ∑ j ∈ Finset.range (n+1), q^j • (ξ j:ℂ) by simp only [smul_eq_mul,mul_comm],
      Finset.sum_range_by_parts]
    simp only [Nat.add_sub_cancel,smul_eq_mul,pow_succ,mul_sub,mul_one,S]
  let T (j : ℕ) := r^j*Real.sqrt ((j:ℝ)+2)
  have hT₀ (j : ℕ) : 0≤T j := mul_nonneg (pow_nonneg hr _) (Real.sqrt_nonneg _)
  have hM : ‖kacComplexEval ξ n q‖≤H*(T n+‖q-1‖*(∑ j ∈ Finset.range n,T j)) := by
    rw [he]
    apply (norm_sub_le _ _).trans
    have hh (j : ℕ) (hj : j+1≤n+1) : ‖q‖^j*‖S (j+1)‖≤H*T j := by
      have hs' : ‖S (j+1)‖≤H*Real.sqrt ((j:ℝ)+2) := by
        simpa only [Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] using hS _ hj
      calc
        _ ≤ r^j*(H*Real.sqrt ((j:ℝ)+2)) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hq _) hs' (norm_nonneg _) (pow_nonneg hr _)
        _ = _ := by unfold T; ring
    calc
      _ ≤ H*T n+(∑ j ∈ Finset.range n, (H*‖q-1‖)*T j) := by
        apply add_le_add
        · simpa only [norm_mul,norm_pow] using hh n le_rfl
        · apply (norm_sum_le _ _).trans
          apply Finset.sum_le_sum
          intro j hj
          have hA := mul_le_mul_of_nonneg_left
            (hh j (Nat.succ_le_succ (Finset.mem_range.mp hj).le)) (norm_nonneg (q-1))
          simp only [norm_mul,norm_pow]
          exact ((show ‖q‖^j*‖q-1‖*‖S (j+1)‖=‖q-1‖*(‖q‖^j*‖S (j+1)‖) by ring).trans_le hA).trans_eq (by ring)
      _ = _ := by rw [←Finset.mul_sum]; ring
  have hB : Real.sqrt (1-r)*T n≤2 := by
    have hsq : (Real.sqrt r)^n*(Real.sqrt r)^n=r^n := by
      rw [←sq,←pow_mul,Nat.mul_comm n 2,pow_mul,Real.sq_sqrt hr]
    have hq₀ : (Real.sqrt r)^n≤1 := pow_le_one₀ (Real.sqrt_nonneg _) ((Real.sqrt_le_iff).mpr
      ⟨by norm_num,by simpa using hr₁.le⟩)
    unfold T
    rw [←hsq]
    calc
      _ = (Real.sqrt r)^n*(Real.sqrt (1-r)*(Real.sqrt r)^n*Real.sqrt ((n:ℝ)+2)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (sqrtWeight_pow_bound hr hr₁ n) (pow_nonneg (Real.sqrt_nonneg _) _)).trans
        (by linarith only [hq₀])
  have hD : Real.sqrt (1-r)*(∑ j ∈ Finset.range n,T j)≤4/(1-r) :=
    sqrtWeight_geom_sum_bound hr hr₁ n
  have hW : ‖q-1‖*(Real.sqrt (1-r)*(∑ j ∈ Finset.range n,T j))≤12 := by
    have h₀ : 0 ≤ Real.sqrt (1-r)*(∑ j ∈ Finset.range n,T j) :=
      mul_nonneg (Real.sqrt_nonneg (1-r)) (Finset.sum_nonneg (fun j _ => hT₀ j))
    refine (mul_le_mul hq' hD h₀ (by linarith only [hr₁])).trans_eq ?_
    field_simp [(sub_pos.mpr hr₁).ne']; norm_num
  have hQ : Real.sqrt (1-r)*‖kacComplexEval ξ n q‖≤14*H := by
    refine (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _)).trans ?_
    rw [show Real.sqrt (1-r)*(H*(T n+‖q-1‖*(∑ j ∈ Finset.range n,T j))) =
      H*(Real.sqrt (1-r)*T n+‖q-1‖*(Real.sqrt (1-r)*(∑ j ∈ Finset.range n,T j))) by ring]
    have hE : Real.sqrt (1-r)*T n+‖q-1‖*(Real.sqrt (1-r)*(∑ j ∈ Finset.range n,T j))≤14 :=
      (add_le_add hB hW).trans (by norm_num)
    exact (mul_le_mul_of_nonneg_left hE hH).trans_eq (mul_comm H 14)
  have hsq : Real.sqrt s=Real.sqrt 2*Real.sqrt (1-r) := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2),show 2*(1-r)=s by unfold r; ring]
  change Real.sqrt s*‖kacComplexEval ξ n q‖≤28*H
  rw [hsq,mul_assoc]
  have htwo : Real.sqrt (2:ℝ)≤2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  exact (mul_le_mul_of_nonneg_left hQ (Real.sqrt_nonneg _)).trans
    ((mul_le_mul_of_nonneg_right htwo (by positivity : 0≤14*H)).trans_eq (by ring))

theorem sqrt_mul_abs_kacEval_le_by_local_rootCount {ξ : ℕ → ℝ} {n k : ℕ} {s H : ℝ}
    (hs : 0< s) (hs₁ : s≤1) (hH : 0≤H) (hP : kacPolynomial ξ n≠0)
    (hpartial : ∀ j ≤ n+1, |∑ i ∈ Finset.range j, ξ i| ≤ H*Real.sqrt ((j:ℝ)+1))
    (hk : k ≤ realRootCount (kacPolynomial ξ n) (Icc (1-s) (1-s+s/4)))
    {y : ℝ} (hy : y∈Icc (1-s) (1-s+s/4)) :
    Real.sqrt s*|kacEval ξ n y| ≤ (28*H)*(1/2:ℝ)^k := by
  classical
  let a := 1-s
  let P (z : ℂ) := (Real.sqrt s:ℂ)*kacComplexEval ξ n ((a:ℂ)+z)
  let S := {x | x∈Icc a (a+s/4) ∧ kacEval ξ n x=0}
  have hS : S.Finite := (Polynomial.finite_setOf_isRoot hP).subset
    (fun x hx => (kacPolynomial_eval ξ n x).trans hx.2)
  have hcard : k≤hS.toFinset.card := by
    rwa [realRootCount_eq_ncard_kacEval_of_ne_zero hP,Set.ncard_eq_toFinset_card _ hS] at hk
  obtain ⟨U,hU,hlen⟩ := Finset.exists_subset_card_eq hcard
  let L := (U.sort (· ≤ ·)).map (fun x => x-a)
  have hL : L.Nodup := (U.sort_nodup _).map (fun _ _ h => by linarith)
  have hsites (x : ℝ) (hx : x∈L) : x∈Icc 0 (s/4) ∧ P (x:ℂ)=0 := by
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    have h := hS.mem_toFinset.mp (hU ((Finset.mem_sort _).mp hu))
    have he : (a:ℂ)+((u-a:ℝ):ℂ)=(u:ℂ) := by push_cast; ring
    exact ⟨⟨sub_nonneg.mpr h.1.1,by linarith only [h.1.2]⟩,by
      simp only [P,he,kacComplexEval_ofReal,h.2,Complex.ofReal_zero,mul_zero]⟩
  have ha : AnalyticOnNhd ℂ P (closedBall 0 (s/2)) := by
    intro z _
    unfold P kacComplexEval
    exact analyticAt_const.mul (Finset.analyticAt_fun_sum _
      (fun j _ => analyticAt_const.mul ((analyticAt_const.add analyticAt_id).pow j)))
  have hm (z : ℂ) (hz : z∈sphere 0 (s/2)) : ‖P z‖≤28*H := by
    change ‖(Real.sqrt s:ℂ)*kacComplexEval ξ n ((a:ℂ)+z)‖≤28*H
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_mul_norm_kacLocalDisk_le_of_sqrt_prefix hs hs₁ hH hpartial
      (by simpa only [dist_zero_right] using (mem_sphere.mp hz).le)
  have hy' : y-a∈Icc 0 (s/4) := ⟨sub_nonneg.mpr hy.1,by linarith only [hy.2]⟩
  have hf := analytic_disk_real_zero_list_bound (show 0≤ s/4 by positivity)
    (show s/4 < s/2 by linarith) ha hm hL hsites hy'
  have he : (a:ℂ)+((y-a:ℝ):ℂ)=(y:ℂ) := by push_cast; ring
  have hlen' : L.length=k := by simp [L,hlen]
  have hratio : (s/4)/(s/2)=(1/2:ℝ) := by field_simp [hs.ne']; norm_num
  simpa only [P,he,kacComplexEval_ofReal,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),hlen',hratio] using hf

end KacLimitSet2611

