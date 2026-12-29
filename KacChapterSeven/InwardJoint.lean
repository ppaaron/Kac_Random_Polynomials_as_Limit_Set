import KacChapterSeven.ClusterCost
import KacChapterSeven.InwardLower
import KacChapterSeven.ExampleOne
import KacChapterSeven.ExampleThree

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def InwardJoint (L : ℝ) (ν : Measure ℝ) :=
  ∀ θ ∈ Ioc (0:ℝ) 3, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, JointCounts L θ ε ν n

theorem two_power_absorb {p q r : ℝ} (hp : p < r) (hq : q < r) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^p + 2*(n:ℝ)^q ≤ (n:ℝ)^r := by
  filter_upwards [nat_power_small (sub_neg.mpr hp) (by norm_num : (0:ℝ)<1/3),
    nat_power_small (sub_neg.mpr hq) (by norm_num : (0:ℝ)<1/3),eventually_gt_atTop 0]
    with n h₁ h₂ hn
  have h : (0:ℝ)<n := by positivity
  rw [Real.rpow_sub h,div_le_iff₀ (by positivity)] at h₁ h₂
  linarith only [h₁,h₂]

theorem chernoff_of_joint {L : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hL : 30 ≤ L) (h : InwardJoint L ν) : InwardChernoff L ν := by
  intro u hu θ ht p hp he
  have ht' : 0 < 1+θ := by linarith only [ht.1]
  let ε := (p-exponentI L u θ)/(1+θ)/2
  have he' : 0 < ε := half_pos (div_pos (sub_pos.mpr he) ht')
  have hv : exponentI L u θ+(1+θ)*ε < p := by
    unfold ε
    rw [←mul_div_assoc,mul_div_cancel₀ _ ht'.ne']
    linarith only [he]
  filter_upwards [joint_chernoff (ν:=ν) hL ht he' hu.2,h θ ht ε he',
    two_power_absorb hp hv] with n hn hn' hq
  exact (hn hn').trans hq

theorem example_two_of_joint (h : ∀ᶠ L : ℝ in atTop, ∀ m b,
    InwardParameters L m b → InwardJoint L (inwardLaw m b)) : ExampleTwo := by
  apply example_two_of_chernoff
  filter_upwards [h,eventually_ge_atTop 30] with L h' hL m b hp
  letI := (inward_heavy hp hL).1
  exact chernoff_of_joint hL (h' m b hp)

theorem theorem_1_4_of_joint (h : ∀ᶠ L : ℝ in atTop, ∀ m b,
    InwardParameters L m b → InwardJoint L (inwardLaw m b)) : Theorem14 :=
  ⟨example_one_verified,example_two_of_joint h,example_three_verified⟩

end KacChapterSeven
