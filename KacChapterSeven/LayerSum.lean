import KacChapterSeven.LayerMass

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def sitePenalty (m : Path) (i r : ℕ) (Y : ℝ) (p : MarkIndex) :=
  20*Real.log r+4*layerGap m i p.1+2*shortCoord (m i) Y p

def layerPenalty (m : Path) (i r l : ℕ) :=
  20*Real.log r+4*layerGap m i l

def sampledSites (L : ℝ) (n : ℕ) (I : Finset ℕ) (z : GapWorld) :=
  occupied (I ×ˢ Finset.range (n+1)) (sampledTable L n z)

theorem sampled_mem {L : ℝ} {n : ℕ} {I : Finset ℕ} {z : GapWorld} {p : MarkIndex} :
    p ∈ sampledSites L n I z ↔ p.1 ∈ I ∧ p.2 ≤ n ∧ flagAt p (sampledTable L n z) = 1 := by
  rw [sampledSites,occupied,Finset.mem_filter,Finset.mem_product,Finset.mem_range,
    Nat.lt_succ_iff,and_assoc]

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.layer_pay (l : ℕ) :
    Real.exp (-layerPenalty m i r l)*(6*layerPop m i l r) ≤
      (1/1000)*Real.exp (-2*|(i:ℝ)-l|) := by
  rw [layerPop,layerPenalty,←mul_assoc,mul_comm _ 6,mul_assoc,←Real.exp_add]
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ (by norm_num : (0:ℝ) < 1000),mul_comm _ 1000,
    ←mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show (1000:ℝ)*6 ≤ Real.exp 6000 by
    linarith only [Real.add_one_le_exp 6000]) (Real.exp_pos _).le).trans ?_
  rw [←Real.exp_add,Real.exp_le_exp]
  linarith only [h.gap_le l,layerGap_nn m i l,h.size.level]

theorem ErrorSetup.sites_sum {S : Finset MarkIndex} {B : ℝ} {F : MarkIndex → ℝ}
    (hf : allowanceF m L r₀ n i z < r)
    (hs : S ⊆ sampledSites L n (Finset.Ico (firstLayer k) (groupCutoff L n)) z)
    (hb : 0 ≤ B)
    (hv : ∀ p ∈ S, |F p| ≤ B*Real.exp (-sitePenalty m i r (windowWidth M r L) p)) :
    |∑ p ∈ S, F p| ≤ B/4 := by
  let I := Finset.Ico (firstLayer k) (groupCutoff L n)
  have ha (p) (hp : p ∈ S) : p.1 ∈ I := (sampled_mem.mp (hs hp)).1
  rw [←Finset.sum_fiberwise_of_maps_to ha]
  refine ((index_mass i I).bound (mul_nonneg hb (by norm_num : (0:ℝ) ≤ 1/1000)) ?_).trans
    (by linarith only [hb])
  intro l hl
  obtain ⟨hu,hw⟩ := Finset.mem_Ico.mp hl
  have hh : S.filter (fun p => p.1 = l) ⊆ activeLayer L n l z := by
    intro p hp
    obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
    exact activeLayer_mem.mpr ⟨he,(sampled_mem.mp (hs hp)).2⟩
  refine (((h.layer_mass hu hw hf).subset hh).bound
    (mul_nonneg hb (Real.exp_pos (-layerPenalty m i r l)).le) ?_).trans ?_
  case refine_2 =>
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.layer_pay l) hb
  intro p hp
  obtain ⟨hp,he⟩ := Finset.mem_filter.mp hp
  rw [mul_assoc,←Real.exp_add]
  refine (hv p hp).trans_eq ?_
  unfold sitePenalty layerPenalty
  rw [he]
  congr 2
  ring

end KacChapterSeven
