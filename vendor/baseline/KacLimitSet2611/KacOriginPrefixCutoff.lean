import KacLimitSet2611.KacOriginDeterministicSuffix
import KacLimitSet2611.KacOriginGeometricBands
import KacLimitSet2611.KacOriginJetMinRate
import KacLimitSet2611.KacOriginJetSmallBox

/-! A large-index coefficient cutoff changes each small log-jet
coordinate by an exponentially small deterministic amount. -/
open Set Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def originBandUpperIndex (g : ℝ) (r : ℕ) (h : ℝ) : ℕ :=
  ⌈16*g^r*(h+(r:ℝ)+1)⌉₊

theorem exists_originPrefixCutoff_tail
    {g : ℝ} (hg : 1 < g) (hg₁ : g≤Real.exp 1) :
    ∃ H ≥ (8:ℝ), ∀ (r : ℕ) (h : ℝ), H≤h →
    let t := originBandParameter g r
    t ≤ 1/2 →
    ∀ (F D : Finset ℕ) (q : ℕ), (q:ℝ) ≤ h/2 →
      kacOriginJetSupport t (q:ℝ) ((q:ℝ)+1) 1 ⊆ F →
    ∀ ξ : ℕ → ℝ, (∀ i∈D,|ξ i|≤Real.exp h) →
      |∑ i∈D\Finset.range (originBandUpperIndex g r h),
        (kacLogDerivativeWeight t q i/kacLogDerivativeScale F t q)*ξ i|≤Real.exp (-h/4) := by
  let K := 12*Real.sqrt 2*Real.exp 1
  let H := max 8 (4*Real.log K/3)
  have hK : 0 < K := by unfold K; positivity
  have hg₀ : 0 < g := zero_lt_one.trans hg
  refine ⟨H,le_max_left _ _,?_⟩
  intro r h hh t ht₁ F D q hq hF ξ hξ
  have hgR : 0 < g^r := pow_pos hg₀ _
  have ht : 0 < t := inv_pos.mpr hgR
  have hh' : 0 < h := lt_of_lt_of_le (by norm_num : (0:ℝ)<8) ((le_max_left _ _).trans hh)
  let R := 16*(h+(r:ℝ)+1)
  let A := D\Finset.range (originBandUpperIndex g r h)
  have hD (i : ℕ) (hi : i∈A) : R ≤ t*(i:ℝ) := by
    have hi₁ : originBandUpperIndex g r h ≤ i := by
      apply le_of_not_gt
      intro hi'
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_range.mpr hi')
    have hi₂ : 16*g^r*(h+(r:ℝ)+1)≤(i:ℝ) := Nat.ceil_le.mp hi₁
    have he := mul_le_mul_of_nonneg_left hi₂ ht.le
    change R ≤ t*(i:ℝ)
    refine (le_of_eq ?_).trans he
    dsimp [R,originBandParameter,t]
    field_simp [hgR.ne']
  have hR : 4*(q:ℝ)≤R := by
    unfold R
    linarith only [hq,hh',Nat.cast_nonneg (α:=ℝ) r]
  have hTail := abs_normalizedLogDerivative_suffix_le ht ht₁ hR F A hF hD ξ
    (Real.exp_pos _).le (fun i hi => hξ i (Finset.mem_sdiff.mp hi).1)
  refine hTail.trans ?_
  change K*(Real.exp h/Real.sqrt t)*Real.exp (-R/8)≤_
  have hS : (Real.sqrt t)⁻¹≤Real.exp ((r:ℝ)/2) := by
    change (Real.sqrt ((g^r)⁻¹))⁻¹≤_
    rw [sqrt_inv_pow_eq_originRate hg₀,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    have hLg : Real.log g≤1 := by
      simpa only [Real.log_exp] using Real.log_le_log hg₀ hg₁
    nlinarith only [mul_le_mul_of_nonneg_right hLg (Nat.cast_nonneg (α:=ℝ) r)]
  have hK' : K≤Real.exp (3*h/4) := by
    rw [←Real.exp_log hK]
    apply Real.exp_le_exp.mpr
    have h := (le_max_right (8:ℝ) _).trans hh
    linarith only [h]
  calc
    _ ≤ K*(Real.exp h*Real.exp ((r:ℝ)/2))*Real.exp (-R/8) := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le) hK.le)
        (Real.exp_pos _).le
    _ = K*Real.exp (h+(r:ℝ)/2-R/8) := by
      rw [mul_assoc,←Real.exp_add,←Real.exp_add]
      congr 1
      apply congrArg Real.exp
      ring
    _ ≤ Real.exp (3*h/4)*Real.exp (-h) := by
      exact mul_le_mul hK' (Real.exp_le_exp.mpr
        (by unfold R; linarith only [Nat.cast_nonneg (α:=ℝ) r]))
        (Real.exp_pos _).le (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; apply congrArg Real.exp; ring

theorem abs_normalizedLogJet_cutoff_le_of_tail {d q : ℕ}
    {t h : ℝ} (hh : 8≤h) (F A D : Finset ℕ) (hAD : A⊆D)
    (ξ : ℕ → ℝ) (j : Fin d)
    (hFull : |kacNormalizedLogJet t q F D ξ j|≤Real.exp (-h/4))
    (hTail : |kacNormalizedLogJet t q F (D\A) ξ j|≤Real.exp (-h/4)) :
    |kacNormalizedLogJet t q F A ξ j|≤Real.exp (-h/8) := by
  let V (S : Finset ℕ) := kacNormalizedLogJet t q F S ξ j
  have hSum : V (D\A)+V A=V D := Finset.sum_sdiff hAD
  have hDiff : V A=V D-V (D\A) := by linarith only [hSum]
  change |V A|≤_
  rw [hDiff]
  refine (abs_sub _ _).trans ((add_le_add hFull hTail).trans ?_)
  have hE : 2≤Real.exp (h/8) := by linarith only [Real.add_one_le_exp (h/8),hh]
  calc
    _ = 2*Real.exp (-h/4) := by ring
    _ ≤ Real.exp (h/8)*Real.exp (-h/4) := mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le
    _ = _ := by rw [←Real.exp_add]; apply congrArg Real.exp; ring

end KacLimitSet2611

