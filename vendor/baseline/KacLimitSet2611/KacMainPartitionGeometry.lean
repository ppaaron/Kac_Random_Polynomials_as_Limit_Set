import KacLimitSet2611.KacMainWindowScales

/-! The main interval has a deterministic partition with comparable
cell lengths and a uniform gap between nonadjacent cells. -/
open Filter Set
open scoped Topology

namespace KacLimitSet2611

noncomputable def kacMainPartitionCount (β : ℝ) (n : ℕ) : ℕ :=
  ⌈8*(gaussianFiniteCoreEndpoint n-kacMainWindowStart β n)⌉₊

noncomputable def kacMainPartitionPoint (β : ℝ) (n j : ℕ) : ℝ :=
  kacMainWindowStart β n+
    ((gaussianFiniteCoreEndpoint n-kacMainWindowStart β n)/(kacMainPartitionCount β n:ℝ))*j

theorem eventually_kacMainPartition_spec {β : ℝ} (hβ : β<1) :
    ∀ᶠ n : ℕ in atTop,
      let m := kacMainPartitionCount β n
      let x := kacMainPartitionPoint β n
      0 < m ∧ m ≤ n+1 ∧ (m:ℝ) ≤ 5*Real.log (n:ℝ) ∧ Monotone x ∧ x 0=kacMainWindowStart β n ∧
        x m=gaussianFiniteCoreEndpoint n ∧
        ∀ j : ℕ, 1/16≤x (j+1)-x j ∧ x (j+1)-x j≤1/8 := by
  let d (n : ℕ) := gaussianFiniteCoreEndpoint n-kacMainWindowStart β n
  have hd : Tendsto (fun n : ℕ => d n/Real.log (n:ℝ)) atTop (𝓝 (1/2)) := by
    simpa only [d,sub_div,sub_zero] using
      tendsto_gaussianFiniteCoreEndpoint_div_log.sub (tendsto_kacMainWindowStart_div_log hβ)
  have hlog : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
      simpa only [pow_one,one_mul,add_zero] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp tendsto_natCast_atTop_atTop
  filter_upwards [hd.eventually (eventually_ge_nhds (show (1/4:ℝ)<1/2 by norm_num)),
    tendsto_log_natCast_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    hlog.eventually (eventually_le_nhds (show (0:ℝ)<1/8 by norm_num)),
    eventually_gaussianFiniteCoreLength_bounds, eventually_ge_atTop (1:ℕ)] with n hdn hl hn hB hn₁
  let m := kacMainPartitionCount β n
  let a := kacMainWindowStart β n
  let b := gaussianFiniteCoreEndpoint n
  let x := kacMainPartitionPoint β n
  let s := d n/(m:ℝ)
  have ha : 0 ≤ a := Real.rpow_nonneg (Real.log_natCast_nonneg n) _
  have hlog₀ : 0<Real.log (n:ℝ) := zero_lt_one.trans_le hl
  have hsmall : 1/8≤d n := by
    have h := (le_div_iff₀ hlog₀).mp hdn
    linarith only [h,hl]
  have hd₀ : 0 ≤ d n := by linarith only [hsmall]
  have hmlo : 8*d n≤(m:ℝ) := Nat.le_ceil _
  have hmhi : (m:ℝ)<8*d n+1 := Nat.ceil_lt_add_one (by positivity)
  have hm : 0 < m := Nat.cast_pos.mp (calc 0 < 8*d n := mul_pos (by norm_num) (by linarith only [hsmall])
    _ ≤ (m:ℝ) := hmlo)
  have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
  have hslo : 1/16 ≤ s := by
    unfold s
    apply (le_div_iff₀ hm').mpr
    linarith only [hmhi,hsmall]
  have hshi : s≤1/8 := by
    unfold s
    apply (div_le_iff₀ hm').mpr
    linarith only [hmlo]
  have he (j : ℕ) : x j=a+s*j := rfl
  have h₁ : (m:ℝ)≤4*Real.log (n:ℝ)+1 := by
    have hb : 2*b≤Real.log (n:ℝ) := hB.2
    change (m:ℝ)<8*(b-a)+1 at hmhi
    linarith only [hb,hmhi,ha]
  have hmmax : m ≤ n+1 := by
    have h₂ := (div_le_iff₀ (Nat.cast_pos.mpr (show 0 < n from hn₁))).mp hn
    have h₃ : (m:ℝ)≤((n+1:ℕ):ℝ) := by
      push_cast
      linarith only [h₁,h₂,Nat.cast_nonneg (α := ℝ) n]
    exact Nat.cast_le.mp h₃
  change 0 < m ∧ m ≤ n+1 ∧ (m:ℝ) ≤ 5*Real.log (n:ℝ) ∧ Monotone x ∧
    x 0=a ∧ x m=b ∧ ∀ j : ℕ, 1/16 ≤ x (j+1)-x j ∧ x (j+1)-x j ≤ 1/8
  refine ⟨hm,hmmax,by linarith only [h₁,hl],?_,?_,?_,?_⟩
  · intro i j hij
    rw [he,he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hij) (by linarith only [hslo])) _
  · rw [he,Nat.cast_zero,mul_zero,add_zero]
  · rw [he,show s*(m:ℝ)=d n from div_mul_cancel₀ _ hm'.ne']
    unfold a b d
    ring
  · intro j
    rw [he,he,show (a+s*((j+1:ℕ):ℝ))-(a+s*j)=s by push_cast; ring]
    exact ⟨hslo,hshi⟩

theorem eventually_kacMainPartition_geometry {β : ℝ} (hβ : β<1) :
    ∀ᶠ n : ℕ in atTop, ∀ j : Fin (kacMainPartitionCount β n),
      let x := kacMainPartitionPoint β n
      kacMainWindowStart β n≤x j.val ∧ x (j.val+1)≤gaussianFiniteCoreEndpoint n ∧
        1/16≤x (j.val+1)-x j.val ∧ x (j.val+1)-x j.val≤1/8 := by
  filter_upwards [eventually_kacMainPartition_spec hβ] with n hn j
  obtain ⟨_,_,_,hmon,h0,hend,hstep⟩ := hn
  exact ⟨h0 ▸ hmon (Nat.zero_le j.val),hend ▸ hmon (Nat.succ_le_of_lt j.isLt),hstep j.val⟩

end KacLimitSet2611

