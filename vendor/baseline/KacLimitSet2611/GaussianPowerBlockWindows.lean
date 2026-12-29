import KacLimitSet2611.GaussianPowerBlocks

/-! The block window fits inside each sufficiently late exterior
window, while retaining any strict fraction below its limiting length. -/
open Filter
open scoped Topology

namespace KacLimitSet2611

theorem eventually_gaussianPowerBlock_candidates {P : ℕ → Prop} (p : ℕ)
    (h : ∀ᶠ n in atTop, P n) :
    ∀ᶠ j in atTop, ∀ i : Fin (gaussianPowerBlockSize p j), P (gaussianPowerBlockCandidate p j i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [(tendsto_gaussianPowerBlockStart_atTop p).eventually (eventually_ge_atTop N)]
    with j hj i
  exact hN _ (hj.trans (gaussianPowerBlockStart_le_candidate p j i))

theorem gaussianPowerBlockCandidate_log_pos (p j : ℕ) (i : Fin (gaussianPowerBlockSize p j)) :
    0 < Real.log (gaussianPowerBlockCandidate p j i:ℝ) := by
  apply Real.log_pos
  have h : 0 < (j+1)^(p+1) := pow_pos (Nat.succ_pos _) _
  have hk := gaussianPowerBlockSize_pos p j
  exact_mod_cast (show 1 < gaussianPowerBlockCandidate p j i by
    unfold gaussianPowerBlockCandidate gaussianPowerBlockStart
    omega)

theorem eventually_gaussianPowerBlockWindow_le_outer (p : ℕ) {b : ℕ → ℝ}
    (hb : Tendsto (fun n => b n/Real.log (n:ℝ)) atTop (𝓝 (1/2))) :
    ∀ᶠ j in atTop, ∀ i : Fin (gaussianPowerBlockSize p j),
      gaussianBlockWindow (gaussianPowerBlockSize p j)/2 ≤ b (gaussianPowerBlockCandidate p j i) := by
  let r : ℝ := (p:ℝ)/((p:ℝ)+1)
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hr' : r < 1 := (div_lt_one (by positivity : 0 < (p:ℝ)+1)).mpr (by linarith)
  have h2 : Tendsto (fun n => (2*b n)/Real.log (n:ℝ)) atTop (𝓝 1) := by
    have h := hb.const_mul 2
    norm_num at h
    simpa only [←mul_div_assoc] using h
  filter_upwards [eventually_gaussianPowerBlock_candidates p ((tendsto_order.mp h2).1 r hr')]
    with j hj i
  let n := gaussianPowerBlockCandidate p j i
  let x := Real.log ((j+1:ℕ):ℝ)
  have hlog := (log_gaussianPowerBlockCandidate_bounds p j i).1
  have hcut := (lt_div_iff₀ (gaussianPowerBlockCandidate_log_pos p j i)).mp (hj i)
  have hw : gaussianBlockWindow (gaussianPowerBlockSize p j) ≤ (p:ℝ)*x := by
    rw [gaussianBlockWindow,log_gaussianPowerBlockSize]
    exact sub_le_self _ (Real.sqrt_nonneg _)
  have hl : (p:ℝ)*x ≤ r*Real.log (n:ℝ) := by
    calc
      _ = r*(((p:ℝ)+1)*x) := by
        unfold r
        field_simp [show (p:ℝ)+1≠0 by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog hr
  linarith only [hw,hl,hcut]

theorem eventually_gaussianPowerBlockWindow_level {p : ℕ} (hp : 0 < p) {c d : ℝ}
    (hc : 0 ≤ c) (hpos : c*((p:ℝ)+1) < d*(p:ℝ)) :
    ∀ᶠ j in atTop, ∀ i : Fin (gaussianPowerBlockSize p j),
      c*Real.log (gaussianPowerBlockCandidate p j i:ℝ) ≤
        d*gaussianBlockWindow (gaussianPowerBlockSize p j) := by
  let x (j : ℕ) := Real.log ((j+1:ℕ):ℝ)
  let L (j : ℕ) := gaussianBlockWindow (gaussianPowerBlockSize p j)
  have hX : Tendsto x atTop atTop :=
    tendsto_log_natCast_atTop.comp (tendsto_atTop_mono (fun j : ℕ => Nat.le_succ j) tendsto_id)
  have hconst : Tendsto (fun j => Real.log 4/x j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hX
  have ht := ((tendsto_gaussianPowerBlockWindow_div_log hp).const_mul d).sub
    ((hconst.const_add ((p:ℝ)+1)).const_mul c)
  rw [add_zero] at ht
  have hev := (tendsto_order.mp ht).1 0 (sub_pos.mpr hpos)
  filter_upwards [hX.eventually (eventually_gt_atTop 0),hev] with j hx he i
  have hm := mul_pos he hx
  change 0 < (d*(L j/x j)-c*(((p:ℝ)+1)+Real.log 4/x j))*x j at hm
  rw [sub_mul,mul_assoc d,div_mul_cancel₀ _ hx.ne',mul_assoc c,add_mul,
    div_mul_cancel₀ _ hx.ne'] at hm
  exact (mul_le_mul_of_nonneg_left (log_gaussianPowerBlockCandidate_bounds p j i).2 hc).trans
    (sub_pos.mp hm).le

end KacLimitSet2611
