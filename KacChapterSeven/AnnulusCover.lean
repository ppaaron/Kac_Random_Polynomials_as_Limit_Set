import KacChapterSeven.EndpointTransport

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def annulusZone (k : ℕ) :=
  (fun u : ℝ => Real.exp (-u)) '' Icc (1/(2:ℝ)^k) (2/(2:ℝ)^k)

def coreZone (n : ℕ) := Icc 0 (originRadius (Real.log (Real.log n)))

def rimRate (ρ : ℝ) := 131072*ρ

theorem annulus_geometry {U w : ℝ} (hu : 3 ≤ U) (hw : 0 < w) (hh : w ≤ 3*originWidth U) :
    ∃ k : ℕ, 16 ≤ (2:ℝ)^k ∧ 2*U ≤ (2:ℝ)^k ∧ 1 ≤ w*2^k ∧ w*2^k ≤ 2 := by
  rw [originWidth,mul_div_assoc',le_div_iff₀ (by positivity)] at hh
  have h₁ : 1 ≤ 1/w := by
    rw [le_div_iff₀ hw]
    nlinarith only [hh,hu,hw]
  obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near h₁ (by norm_num : (1:ℝ)<2)
  rw [le_div_iff₀ hw] at hj
  rw [div_lt_iff₀ hw] at hj'
  have h₂ : 16 ≤ (2:ℝ)^(j+1) := by
    apply le_of_mul_le_mul_right _ hw
    nlinarith only [hh,hu,hw,hj']
  have h₃ : 2*U ≤ (2:ℝ)^(j+1) := by
    apply le_of_mul_le_mul_right _ hw
    linarith only [hh,hj']
  exact ⟨j+1,h₂,h₃,by linarith only [hj'],by rw [pow_succ]; linarith only [hj]⟩

theorem annulus_fits {ρ w : ℝ} {n k : ℕ} (hn : 3 ≤ n) (hr : 0 < ρ)
    (hh : 16 ≤ ρ*Real.log n) (hw : endpointTime (rimRate ρ) n/1024 ≤ w)
    (hk : w*2^k ≤ 2) :
    ⌈16*(2:ℝ)^k*(gridCap ρ n:ℝ)⌉₊ ≤ n+1 := by
  have hc : (gridCap ρ n:ℝ) ≤ ρ*Real.log n := by
    have ht := (row_depth hn).1
    exact (Nat.ceil_lt_add_one (show 0 ≤ ρ*Real.log n/8 by positivity)).le.trans (by linarith)
  have hu : 131072*(gridCap ρ n:ℝ) ≤ endpointHeight (rimRate ρ) n :=
    le_trans (by unfold rimRate; linarith only [hc]) (Nat.le_ceil _)
  have hv := (mul_le_mul_of_nonneg_right hw (show 0 ≤ (2:ℝ)^k by positivity)).trans hk
  unfold endpointTime at hv
  field_simp at hv
  rw [Nat.ceil_le]
  push_cast
  linarith only [hv,mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (2:ℝ)^k)]

end KacChapterSeven
