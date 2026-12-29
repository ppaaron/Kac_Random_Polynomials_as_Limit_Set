import Mathlib

/-! Geometric bands in the logarithmic coordinate used for the
reciprocal-origin root count. -/
open Set Finset
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def originBandParameter (g : ℝ) (r : ℕ) : ℝ := (g^r)⁻¹

theorem originBandParameter_pos {g : ℝ} (hg : 0 < g) (r : ℕ) :
    0 < originBandParameter g r := inv_pos.mpr (pow_pos hg _)

theorem originBandParameter_succ (g : ℝ) (hg : 0 < g) (r : ℕ) :
    originBandParameter g r = g*originBandParameter g (r+1) := by
  unfold originBandParameter
  rw [pow_succ]
  field_simp [hg.ne',(pow_pos hg r).ne']

theorem originBandParameter_antitone {g : ℝ} (hg : 1 ≤ g) :
    Antitone (originBandParameter g) := by
  intro r s hrs
  exact (inv_le_inv₀ (pow_pos (zero_lt_one.trans_le hg) s)
    (pow_pos (zero_lt_one.trans_le hg) r)).mpr (pow_le_pow_right₀ hg hrs)

theorem Ico_subset_iUnion_originBands {g : ℝ} (hg : 1 ≤ g) (hg₁ : g ≤ 1+1/64)
    {r₀ R : ℕ} (hR : r₀ ≤ R) :
    Ico (originBandParameter g R) (originBandParameter g r₀) ⊆
      ⋃ r∈Finset.Ioc r₀ R,
        Icc (originBandParameter g r) (originBandParameter g r+originBandParameter g r/64) := by
  induction R with
  | zero =>
      have h : r₀=0 := by omega
      subst r₀
      simp
  | succ R ih =>
      intro x hx
      by_cases hR₀ : r₀ ≤ R
      · by_cases h : originBandParameter g R≤x
        · have hp := ih hR₀ (show x∈Ico (originBandParameter g R) (originBandParameter g r₀) from ⟨h,hx.2⟩)
          obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hp
          obtain ⟨hmem,hrx⟩ := Set.mem_iUnion.mp hr
          have hmem' : r∈Finset.Ioc r₀ (R+1) :=
            Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hmem).1,(Finset.mem_Ioc.mp hmem).2.trans (Nat.le_succ _)⟩
          exact Set.mem_iUnion.mpr ⟨r,Set.mem_iUnion.mpr ⟨hmem',hrx⟩⟩
        · have he := originBandParameter_succ g (zero_lt_one.trans_le hg) R
          have hpos := originBandParameter_pos (zero_lt_one.trans_le hg) (R+1)
          have hU : originBandParameter g R≤
              originBandParameter g (R+1)+originBandParameter g (R+1)/64 := by
            have h' := mul_le_mul_of_nonneg_right hg₁ hpos.le
            nlinarith only [h',he]
          have hr : R+1∈Finset.Ioc r₀ (R+1) := Finset.mem_Ioc.mpr ⟨Nat.lt_succ_of_le hR₀,le_rfl⟩
          exact Set.mem_iUnion.mpr ⟨R+1,Set.mem_iUnion.mpr ⟨hr,hx.1,(le_of_not_ge h).trans hU⟩⟩
      · have he : r₀=R+1 := by omega
        have hh : originBandParameter g (R+1) ≤ x := hx.1
        have hx' := hx.2
        rw [he] at hx'
        exact (not_lt_of_ge hh hx').elim

noncomputable def originLastBand (g a : ℝ) : ℕ := ⌈2*a/Real.log g⌉₊

theorem originBandParameter_last_le_exp {g a : ℝ} (hg : 1 < g) :
    originBandParameter g (originLastBand g a)≤Real.exp (-2*a) := by
  have hg₀ : 0 < g := zero_lt_one.trans hg
  have hLog : 0 < Real.log g := Real.log_pos hg
  have hR := (div_le_iff₀ hLog).mp (Nat.le_ceil (2*a/Real.log g))
  change 2*a≤((originLastBand g a):ℝ)*Real.log g at hR
  rw [originBandParameter,←Real.exp_log (inv_pos.mpr (pow_pos hg₀ _)),Real.log_inv,Real.log_pow]
  exact Real.exp_le_exp.mpr (by linarith only [hR])

end KacLimitSet2611

