import KacChapterSeven.InjectedRace

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem injected_dominance {p w σ z : ℝ} {x u : Path} (hx : ∀ i, 0 < x i)
    (hu : ∀ i, |u i|=1) (hw : 0 < w) (hp : 0 < p) (hp' : p < 1) (hσ : |σ|=1)
    (hz : z ≤ w) {j n : ℕ} (hj : j ∈ Finset.range (n+1))
    (ht : raceTime (geoRate p) j x ≤ z)
    (hm : runnerMass 3999 (Finset.range (n+1)) (geoRate p) j x < 1-signReserve) :
    signReserve * markAmplitude w z <
      kacEval (injected w (x,u)) n (σ*markPoint p) * (σ^j*u j) := by
  let s := Finset.range (n+1)
  let a := σ^j*u j
  let t := raceTime (geoRate p) j x
  let M := markAmplitude w t
  let f (i : ℕ) := injected w (x,u) i * (σ*markPoint p)^i
  have ha : |a| = 1 := by unfold a; rw [abs_mul,abs_pow,hσ,hu,one_pow,one_mul]
  have ha₂ : a*a=1 := by rw [←sq,←sq_abs,ha,one_pow]
  have hs : 0 < signReserve := by norm_num [signReserve]
  have ht' : 0 < t := div_pos (hx _) (geo_pos hp' _)
  have hM : 0 < M := markAmplitude_pos hw ht'
  have he : f j*a=M := by
    have hi := (clock_le_time hp hp' hx j).trans (ht.trans hz)
    unfold f
    rw [injected_term _ _ _ _ _ _ hi]
    change a*M*a=M
    rw [mul_comm a,mul_assoc,ha₂,mul_one]
  have hsum : |(∑ i ∈ s.erase j, f i)*a| < M*(1-signReserve) := by
    rw [abs_mul,ha,mul_one]
    apply lt_of_le_of_lt _ (mul_lt_mul_of_pos_left hm hM)
    unfold runnerMass
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (fun i _ => injected_abs hx hu hw hp' hσ j i))
  change _ < (∑ i ∈ s, f i)*a
  rw [←Finset.sum_erase_add s f hj,add_mul,he]
  have h₁ : signReserve * markAmplitude w z ≤ signReserve*M :=
    mul_le_mul_of_nonneg_left (markAmplitude_anti hw ht' ht) hs.le
  linarith only [h₁,(abs_lt.mp hsum).1]

end KacChapterSeven
