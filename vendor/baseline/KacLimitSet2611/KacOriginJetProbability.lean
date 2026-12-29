import KacLimitSet2611.KacOriginJetSmallBox
import KacLimitSet2611.KacOriginJetGeometry
import KacLimitSet2611.KacOriginJetInverseAsymptotic
import KacLimitSet2611.KacLogJetSquareNormLower
import KacLimitSet2611.OriginSmallBallScale

/-! Explicit origin-jet concentration, uniform in the lattice scale
and in the additional independent coefficients of the larger support. -/
open MeasureTheory ProbabilityTheory Set Matrix Finset
open scoped BigOperators Matrix

namespace KacLimitSet2611

set_option maxHeartbeats 800000 in
theorem measureReal_kacOriginLogJet_box_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → ℝ} (hξ : iIndepFun ξ μ) (hξm : ∀ i,Measurable (ξ i))
    {r p t h a a₁ b η γ : ℝ} (hr : 0 < r) (hp : 0 < p) (hp₁ : p ≤ 1)
    (hν : ∀ i z, (μ.map (ξ i)).real (Icc (z-r) (z+r)) ≤ 1-p)
    (ht : 0 < t) (ht₁ : t ≤ 1/8) (hh : 1 ≤ h)
    (ha₁ : 0 < a₁) (ha : a ≤ a₁) (hη : 0 < η) (hhη : 4 ≤ η*h)
    (hgeom : a₁*h+η*h+2 < b*h)
    (hbase : 1 ≤ 16*Real.exp 1*b/η)
    (hexp : η*Real.log (16*Real.exp 1*b/η)+9*η^2/a₁ ≤ γ/2)
    (D : Finset ℕ) (hD : kacOriginJetSupport t a b h ⊆ D) :
    let F := kacOriginJetSupport t a b h
    let d := ⌊η*h⌋₊
    let q := ⌈a₁*h⌉₊
    ∀ z : Fin d → ℝ,
      μ.real {ω | ∀ j, |kacNormalizedLogJet t q F D (fun i => ξ i ω) j-z j| ≤ Real.exp (-γ*h)} ≤ Real.exp (1/2)*
        ((40/((1-Real.exp (-(1/4:ℝ)))*Real.sqrt p))*
          (Real.sqrt t+((Real.sqrt (η*h)*Real.sqrt (η*(b+1)))*h*Real.exp (-γ*h/2))/r))^d := by
  dsimp only
  let F := kacOriginJetSupport t a b h
  let d := ⌊η*h⌋₊
  let q := ⌈a₁*h⌉₊
  let s := ⌊t⁻¹⌋₊
  let m := s/2
  let v := kacLogJetLatticeIndex (k:=2*m) (d:=d) ⌈(q:ℝ)/t⌉₊ s
  let R := b*h
  let H := (d:ℝ)+1
  let step := t*(s:ℝ)
  let E := Real.sqrt (d:ℝ)*kacLogJetInverseBound F q d R step H
  intro z
  have hh₀ : 0 < h := zero_lt_one.trans_le hh
  have ht₂ : t ≤ 1 := ht₁.trans (by norm_num)
  obtain ⟨⟨hm,hm₁⟩,⟨hstep,hstep₁⟩,hm₂⟩ := kacOriginJet_lattice_scales ht ht₁
  change 0 < m at hm
  change 2*m ≤ s at hm₁
  change 1/2 ≤ step at hstep
  change step ≤ 1 at hstep₁
  change 1/4 ≤ t*(m:ℝ) at hm₂
  have hs₀ : 0 < s := by omega
  have hstep₀ : 0 < step := (by norm_num : (0:ℝ) < 1/2).trans_le hstep
  have hd₁ : (d:ℝ) ≤ η*h := Nat.floor_le (mul_nonneg hη.le hh₀.le)
  have hd₂ : η*h < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : 2 ≤ d := by
    by_contra! hf
    have hf' : (d:ℝ) < 2 := by exact_mod_cast hf
    linarith only [hd₂,hhη,hf']
  have hd₀ : 0 < d := by omega
  have hd₃ : η*h/2 ≤ ((d-1:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    linarith only [hd₂,hhη]
  have hq₁ : a₁*h ≤ (q:ℝ) := Nat.le_ceil _
  have hq₂ : (q:ℝ) < a₁*h+1 := Nat.ceil_lt_add_one (mul_nonneg ha₁.le hh₀.le)
  have hq : 0 < q := Nat.cast_pos.mp ((mul_pos ha₁ hh₀).trans_le hq₁ : (0:ℝ) < (q:ℝ))
  have hR₀ : 0 < R := by change 0 < b*h; nlinarith only [hgeom,mul_pos ha₁ hh₀,mul_pos hη hh₀]
  have hb : 0 < b := pos_of_mul_pos_left hR₀ hh₀.le
  have hH₁ : H ≤ 3*η*h := by dsimp [H]; linarith only [hd₁,hhη]
  have hR₁ : (q:ℝ)+H < R := by dsimp [R,H]; linarith only [hd₁,hq₂,hgeom]
  have hR₂ : (q:ℝ)+(d:ℝ)+1 < R := by simpa only [H,←add_assoc] using hR₁
  have hnodes (i : Fin (2*m)) (j : Fin d) :=
    kacOriginJet_lattice_node (q:=q) (s:=s) ht ht₂ hstep₁ hm₁ i j
  have hvF (i : Fin (2*m)) (j : Fin d) : v (i,j)∈F := by
    apply (mem_kacOriginJetSupport ht _).mpr
    have h₁ : a*h ≤ (q:ℝ) := (mul_le_mul_of_nonneg_right ha hh₀.le).trans hq₁
    exact ⟨h₁.trans (hnodes i j).2.1,(hnodes i j).2.2.trans_lt hR₂⟩
  have hv : Function.Injective v := kacLogJetLatticeIndex_injective hs₀ hm₁
  let i₀ : Fin (2*m) := ⟨0,by omega⟩
  let j₀ : Fin d := ⟨0,hd₀⟩
  have hj₀ : 0 < v (i₀,j₀) := by
    by_contra! hZ
    have he : v (i₀,j₀)=0 := by omega
    have h := (hnodes i₀ j₀).2.1
    change (q:ℝ) ≤ t*(v (i₀,j₀):ℝ) at h
    rw [he,Nat.cast_zero,mul_zero] at h
    exact not_le_of_gt (Nat.cast_pos.mpr hq) h
  have hF : ∃ j∈F,0 < j := ⟨v (i₀,j₀),hvF i₀ j₀,hj₀⟩
  have hFpos : 0 < (F.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨_,hvF i₀ j₀⟩)
  have hE : 0 < E := by unfold E kacLogJetInverseBound; positivity
  have hcard : (F.card:ℝ) ≤ (b+1)*h/t := by
    have h := card_kacOriginJetSupport_le (a:=a) ht hR₀.le
    refine h.trans ?_
    apply (le_div_iff₀ ht).mpr
    rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul]
    nlinarith only [hh,ht₂]
  have hInv := sqrt_dim_mul_logJetInverseBound_le_of_scales hd F ht hh₀ hη ha₁
    (show 0 ≤ b+1 by positivity) hR₀.le hstep (show 0 ≤ H by positivity) hd₁ hd₃ hq₁ hcard
    (show R ≤ b*h from le_rfl) hH₁ hbase hexp
  have hNorm (i : Fin (2*m)) (x : Fin d → ℝ) :
      E⁻¹^2*(∑ j : Fin d,(x j)^2) ≤ ∑ j : Fin d,
        ((kacLogJetBlock t q (fun l => v (i,l)) (fun l : Fin d => kacLogDerivativeScale F t (q+l.val)) *ᵥ x) j)^2 := by
    apply kacLogJetBlock_sqNorm_lower hd₀ hq ht F hF (fun l => v (i,l))
      (fun j k he => congrArg Prod.snd (hv he)) hstep₀
    · exact fun j => (hnodes i j).1
    · intro j
      exact ⟨(hnodes i j).2.1,by simpa only [H,add_assoc] using (hnodes i j).2.2,
        (hnodes i j).2.2.trans hR₂.le⟩
    · intro j
      rw [Nat.cast_add]
      have hj : (j.val:ℝ) ≤ (d:ℝ) := Nat.cast_le.mpr j.isLt.le
      dsimp [H] at hR₁
      linarith only [hj,hR₁]
  have hProb := measureReal_kacNormalizedLogJet_box_le hm hd₀ hξ hξm v hv F D
    (fun i j => hD (hvF i j)) t q (inv_pos.mpr hE) hr hp hp₁
    (Real.exp_pos (-γ*h)) hNorm hν z
  refine hProb.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ ?_ d) (Real.exp_pos _).le)
  · have hden : 0 < 1-Real.exp (-(1/4:ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    have hs : 0 < E⁻¹ := inv_pos.mpr hE
    have hm' : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    positivity
  · have hρ : 0 ≤ Real.sqrt (d:ℝ)*Real.exp (-γ*h) := by positivity
    refine (matrixSmallBallBase_le_of_inverse_scale (inv_pos.mpr hE) hr hp hρ ht hm₂
      (show (E⁻¹)⁻¹ ≤ E by rw [inv_inv])).trans ?_
    have hden : 0 < 1-Real.exp (-(1/4:ℝ)) :=
      sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ 40/((1-Real.exp (-(1/4:ℝ)))*Real.sqrt p) by positivity)
    apply add_le_add_right
    exact div_le_div_of_nonneg_right (sqrt_mul_radius_mul_inverse_scale ht hd₁ hE.le (by simpa only [div_mul_eq_mul_div] using hInv)) hr.le

end KacLimitSet2611

