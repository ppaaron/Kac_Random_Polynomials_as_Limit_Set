import KacChapterSeven.SharedMass
import KacChapterSeven.OutwardSpike

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacSecondMomentLimitSet

def ModelApproximation :=
  ∀ δ : ℝ, 0 < δ → ∃ᶠ K in atTop, ∃ w e : ℝ, ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
    ClockWeight K w ∧ 2*K*e ≤ δ ∧ BackgroundLaw K shift ν ∧
      SharedMass (simulated w shift ν) outwardLaw e

theorem upper_local (c ε : ℝ) (K : ℕ) : DependsBefore (2*K) (upWindow K c ε) := by
  intro x y h
  have he (n : ℕ) (hn : (n:ℝ) < 2*K) : kacPolynomial x n = kacPolynomial y n := by
    have hn' : n < 2*K := by exact_mod_cast hn
    unfold kacPolynomial
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [h i (by omega)]
  constructor
  · rintro ⟨n,hn,hu,hx⟩
    exact ⟨n,hn,hu,by rwa [←he n hu]⟩
  · rintro ⟨n,hn,hu,hy⟩
    exact ⟨n,hn,hu,by rwa [he n hu]⟩

theorem upper_of_model (h : ModelApproximation) : UpperWindowEstimate := by
  letI := outward_heavy.1
  letI := outP_probability
  intro c hc hr ε he
  refine ⟨0.00000005,by norm_num,?_⟩
  intro S B hB
  let C := cylinder (α:=fun _ => ℝ) S B
  have hC : MeasurableSet C := hB.cylinder _
  apply frequently_atTop.mpr
  intro L
  by_cases hp : outP.real C = 0
  · exact ⟨L,le_rfl,by change 0.00000005*outP.real C ≤ _; rw [hp,mul_zero]; exact measureReal_nonneg⟩
  let δ := 0.000000001*outP.real C
  have hd : 0 < δ := mul_pos (by norm_num) (lt_of_le_of_ne measureReal_nonneg (Ne.symm hp))
  have hδ : δ ≤ 0.00000001 := by
    unfold δ
    linarith only [measureReal_le_one (μ:=outP) (s:=C)]
  have ha : ∀ᶠ K : ℕ in atTop, ∀ i ∈ S, i < K :=
    (S.eventually_all).mpr fun i _ => eventually_gt_atTop _
  have hu : ∀ᶠ K : ℕ in atTop, S.card*(K:ℝ)^(-clockExponent) ≤ δ := by
    have hv := pad_small (by linarith only [clockExponent_bounds.1] : -clockExponent < 0)
      hd 0 S.card
    simpa using hv
  obtain ⟨K,⟨w,e,ν,hν,hw,he',hy,hρ⟩,hK,hs,hw',hl⟩ := ((h δ hd).and_eventually
    ((simulated_window hc hr he hd shift S B hB).and
      (ha.and (hu.and (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop L)))))).exists
  refine ⟨K,hl,?_⟩
  have hloc : DependsBefore (2*K) C := by
    intro x y hh
    have ht : S.restrict x = S.restrict y := by
      ext i
      exact hh i (by have := hs i i.2; omega)
    simp only [C,mem_cylinder,ht]
  have hl' : DependsBefore (2*K) (C ∩ upWindow K c ε) :=
    fun x y hh => and_congr (hloc x y hh) (upper_local c ε K x y hh)
  have hs' := (mul_le_mul_of_nonneg_left hw.2 (Nat.cast_nonneg (α:=ℝ) S.card)).trans hw'
  have h₁ := hK w hw (hs'.trans hδ) ν hy
  have h₂ := hρ.prefix (hC.inter (upWindow_meas _ _ _)) hl'
  have hρ' : SharedMass outwardLaw (simulated w shift ν) e := by
    obtain ⟨ρ,h₁',h₂',h₃'⟩ := hρ
    exact ⟨ρ,h₂',h₁',h₃'⟩
  have h₃ := hρ'.prefix hC hloc
  push_cast at h₂ h₃
  dsimp only [δ,C,outP] at hs' h₁ h₂ h₃ he' ⊢
  linarith only [hs',h₁,h₂,h₃,he',show 0 ≤ (iidCoefficientMeasure outwardLaw).real
    (cylinder S B) from measureReal_nonneg]

end KacChapterSeven
