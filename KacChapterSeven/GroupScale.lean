import KacChapterSeven.TestReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def ordinaryIndex (k i : ℕ) := firstLayer k ≤ i ∧ i ≤ firstLayer k+k

structure GroupScale (L : ℝ) (n i k r : ℕ) : Prop where
  large : 30 ≤ L
  degree : 3 ≤ n
  index : ordinaryIndex k i
  time : clusterTime L k + 4*gapTrim n ≤ topTime L k (i-firstLayer k)
  ends : topTime L k (i-firstLayer k)+4*gapTrim n ≤ min (gapStart L k) (Real.log n)
  trim : 4000*Real.log r ≤ gapTrim n
  base : 3 ≤ r

theorem groupLevel_trim :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 3 ≤ r → r ≤ groupLevel n → 4000*Real.log r ≤ gapTrim n := by
  filter_upwards [trim_log 8000,tendsto_log_natCast_atTop.eventually (eventually_ge_atTop 5)]
    with n hn ht r hr he
  have hh := (Nat.cast_le (α:=ℝ)).mpr he
  have hv : (r:ℝ) ≤ Real.log n ^ 2 := by
    unfold groupLevel at hh
    nlinarith [Nat.ceil_lt_add_one (by linarith : (0:ℝ) ≤ 4*Real.log n)]
  have hu := Real.log_le_log (by exact_mod_cast (show 0 < r by omega)) hv
  rw [Real.log_pow,Nat.cast_ofNat] at hu
  linarith only [hu,hn]

theorem groups_deep {L : ℝ} {M : ℕ} (hL : 30 ≤ L) (hM : 0 < M) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ groupTops L M n, ∃ k < gapHorizon L n,
      ∀ r, 3 ≤ r → r ≤ groupLevel n → GroupScale L n i k r := by
  filter_upwards [eventually_ge_atTop 3,groupLevel_trim] with n hn hh i hi
  obtain ⟨k,hk,j,⟨ha,hb,hc⟩,rfl⟩ := (mem_groupTops hM).mp hi
  exact ⟨k,hk,fun r hr ht => ⟨hL,hn,⟨by omega,by omega⟩,by simpa using hb,
    by simpa using hc,hh r hr ht,hr⟩⟩

variable {L : ℝ} {n i k r l : ℕ} {m b : Path}

theorem ordinaryIndex.time (hi : ordinaryIndex k i) (hp : InwardParameters L m b) :
    Real.log (m i) = topTime L k (i-firstLayer k) := by
  have ht := topTime_eq hp (k:=k) (r:=i-firstLayer k) (by have := hi.2; omega)
  rwa [Nat.add_sub_of_le hi.1] at ht

theorem GroupScale.log_base (g : GroupScale L n i k r) : 1 ≤ Real.log r :=
  (Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < r by have := g.base; omega) :
    (0:ℝ)<r)).mpr (by linarith [Real.exp_one_lt_d9,
      (show (3:ℝ) ≤ r by exact_mod_cast g.base)])

theorem GroupScale.hh (g : GroupScale L n i k r) : 1 ≤ gapTrim n :=
  by linarith [g.trim,g.log_base]

theorem GroupScale.depth (g : GroupScale L n i k r) :
    4.1*nearbyDepth r + 4.1 ≤ gapTrim n := by
  unfold nearbyDepth
  linarith [g.trim,g.log_base,Nat.ceil_lt_add_one (show 0 ≤ 100*Real.log r by linarith [g.log_base])]

end KacChapterSeven
