import KacChapterSeven.CoreEnvelope

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem tapered_prefix_close {n j : ℕ} {x g : Path} {U E β : ℝ} (hn : 0 < n)
    (he : 0 ≤ E) (h : SignedIntervals n U E x g) (hb : |β| ≤ 1) (hj : j ≤ n) :
    |∑ i ∈ Finset.range j, (tiltedPath n β x i - tapered n g i)| ≤
      3*(U + E * Real.sqrt j + 1) := by
  let y : Path := fun k => x k + β - g k
  have hv (i : ℕ) : tiltedPath n β x i - tapered n g i =
      tapered n y i := by simp only [tiltedPath,tapered,y,mul_sub]
  simp_rw [hv]
  let H := U+E*Real.sqrt j+1
  have hy (i : ℕ) (hi : i ≤ j) :
      |∑ k ∈ Finset.range i, (-1:ℝ)^k * y k| ≤ H := by
    apply (h.prefix (hi.trans hj) hb).trans
    unfold H
    gcongr
  have hH : 0 ≤ H := (abs_nonneg _).trans (hy _ le_rfl)
  have hd := taper_approx (x:=y) (m:=j) hy n
  have hu : 2*(j:ℝ)*H/n ≤ 2*H := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn)]
    linarith only [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hj) hH]
  have hw := abs_sub_abs_le_abs_sub (∑ i ∈ Finset.range j, tapered n y i)
    (∑ i ∈ Finset.range j, (-1:ℝ)^i*y i)
  change _ ≤ 3*H
  linarith only [hw,hd,hu,hy j le_rfl]

theorem core_prefix_close {n : ℕ} {x g : Path} {U β : ℝ} (hn : 2 ≤ n)
    (ht : 2 ≤ logHorizon n) (hm : 2 ≤ coreCut n)
    (h : SignedIntervals n U (2*(logHorizon n^12)⁻¹) x g) (hb : |β| ≤ 1)
    (hg : RootPrefix n (alternatingKacCoefficients g)) :
    ∀ j ≤ coreCut n + 1, |∑ i ∈ Finset.range j,
      (tiltedPath n β x i - alternatingKacCoefficients g i)| ≤
      3*(U+1) + 30*(logHorizon n ^ 11)⁻¹ * Real.sqrt ((j:ℝ)+1) := by
  intro j hj
  let T := logHorizon n
  have hp : 0 < T := horizon_pos n
  have ht' : 2 ≤ T := ht
  obtain ⟨hm₁,hm₂⟩ := coreCut_upper ht
  have hmn : coreCut n * 2 ≤ n := by exact_mod_cast hm₂
  have hjn : j ≤ n := by omega
  have hj' : (j:ℝ) ≤ 2*coreCut n := by exact_mod_cast (show j ≤ 2*coreCut n by omega)
  let H := 6*T*Real.sqrt ((j:ℝ)+1)
  have hg' (i : ℕ) (hi : i ≤ j) :
      |∑ k ∈ Finset.range i, (-1:ℝ)^k * g k| ≤ H := by
    apply (hg i (by omega)).trans
    unfold H T
    gcongr
  have hq : 2*(j:ℝ)*H/n ≤ 24*(T^11)⁻¹ * Real.sqrt ((j:ℝ)+1) := by
    have hv : j*T^12 ≤ 2*(n:ℝ) := by
      linarith only [mul_le_mul_of_nonneg_right hj' (pow_nonneg hp.le 12),hm₁]
    unfold H
    have hh : 0 < (n:ℝ) := by positivity
    field_simp
    linarith only [hv]
  have hd := (taper_approx (x:=g) (m:=j) hg' n).trans hq
  have hw := tapered_prefix_close (by omega : 0 < n) (by positivity) h hb hjn
  rw [Finset.sum_sub_distrib] at hw ⊢
  apply (abs_sub_le _ (∑ i ∈ Finset.range j, tapered n g i) _).trans
  apply (add_le_add hw hd).trans
  have hi : (T^12)⁻¹ * Real.sqrt j ≤ (T^11)⁻¹ * Real.sqrt ((j:ℝ)+1) := by
    apply mul_le_mul (inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ T) (by decide)))
      (Real.sqrt_le_sqrt (by linarith)) (by positivity) (by positivity)
  linarith only [hi]

end KacChapterSeven
