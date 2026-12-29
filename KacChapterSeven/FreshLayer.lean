import KacChapterSeven.TruncatedNoise

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def freshLayer (m : Path) (T x : ℝ) := layerCut m (x/T^6) - 1

def freshLoss (L T : ℝ) := Real.exp ((1+3*Real.log T)*(L+1))

theorem fresh_cut {m b : Path} {L T x : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (ht : 3 ≤ T) (hx : T^12 ≤ x) :
    layerCut m (x/T^6) = freshLayer m T x + 1 := by
  have h₁ : m 0 ≤ x/T^6 := by
    rw [hp.1,le_div_iff₀ (by positivity)]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) ht 6
    apply le_trans _ hx
    rw [show (12:ℕ)=6+6 by norm_num,pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith [q_le]) (by positivity)
  have h₂ := (lt_layerCut hp hL).mpr h₁
  unfold freshLayer
  omega

theorem fresh_scale {m b : Path} {L T x : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (ht : 3 ≤ T) (hx : T^12 ≤ x) :
    m (freshLayer m T x) ≤ x/T^6 := by
  apply (lt_layerCut hp hL).mp
  conv_rhs => rw [fresh_cut hp hL ht hx]
  omega

theorem fresh_mass {m b : Path} {L T x : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (ht : 3 ≤ T) (hx : T^12 ≤ x) :
    T^6 ≤ x * (1/m (freshLayer m T x)) := by
  have hm : 0 < m (freshLayer m T x) := by linarith [all_scales hp (by linarith) (freshLayer m T x)]
  rw [←mul_div_assoc,mul_one,le_div_iff₀ hm,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (fresh_scale hp hL ht hx)

theorem fresh_sd {m b : Path} {L T x : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (ht : 3 ≤ T) (hx : T^12 ≤ x) :
    scaleSD m b x ≤ scaleSD m b (x/T^6)*freshLoss L T := by
  have h₁ : 1 ≤ T^6 := one_le_pow₀ (by linarith)
  have h₂ : 0 < x := lt_of_lt_of_le (by positivity) hx
  have h₃ := scaleSD_growth hp hL (by positivity : 0 < x/T^6)
    (div_le_self h₂.le h₁)
  rw [Real.log_div h₂.ne' (by positivity),Real.log_pow,show (1:ℝ)+(Real.log x-
    (Real.log x-↑(6:ℕ)*Real.log T))/2 = 1+3*Real.log T by push_cast; ring] at h₃
  exact h₃

theorem fresh_amplitude {m b : Path} {L T x : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (ht : 3 ≤ T) (hx : T^12 ≤ x) :
    scaleSD m b x ≤
      |b (freshLayer m T x)| * √(1/m (freshLayer m T x)) * (2*freshLoss L T) := by
  let i := freshLayer m T x
  have hi : 0 < m i := by linarith [all_scales hp (by linarith) i]
  have h := (amplitude_after hp hL i).2
  have hs : scaleSD m b (x/T^6) ≤ |b i| * √(1/m i) * 2 := by
    rw [scaleSD,fresh_cut hp hL ht hx,one_div,Real.sqrt_inv]
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hi)
    rw [show |b i| * (√(m i))⁻¹ * 2 * √(m i) = |b i| * 2 by
      have := Real.sqrt_pos.2 hi
      field_simp]
    exact h
  rw [←mul_assoc]
  exact (fresh_sd hp hL ht hx).trans (mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le)

end KacChapterSeven
