import KacChapterSeven.DensityRank

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem unit_separated (G : Finset ℕ) : SeparatedIndices G id 1 := by
  intro i _ j _ h
  simp only [id_eq]
  omega

theorem density_independent {m : Path} (hm : ∀ i, 2 ≤ m i) (n : ℕ)
    {I : Finset (ℕ × ℕ)} (hi : ∀ i ∈ I, 3 ≤ i.2)
    (hs : NoOverlap (windowLeft Prod.fst (eventRadius (fun _ => 0)))
      (windowRight Prod.fst (eventRadius (fun _ => 0))) I) :
    (tableLaw m).real (eventIntersection (densityEvent m n) I) ≤
      ∏ i ∈ I, densityRate i.2 := by
  have hh : NoOverlap Prod.fst (fun i : ℕ × ℕ => i.1+1) I := by
    simpa [NoOverlap,windowLeft,windowRight,eventRadius] using hs
  rw [FlagWindow.joint hm (fun i _ => density_window m n i) hh]
  exact Finset.prod_le_prod (fun _ _ => measureReal_nonneg) fun i h =>
    density_tail hm n i.1 (hi i h)

def SmallDensityPrice (r₀ : ℕ) :=
  ∀ r ≥ r₀, densityRate r * Real.exp (384*densityPrice r) ≤
    0.000001 * (2*Real.exp (-(r:ℝ)))

theorem density_cost {m : Path} (hm : ∀ i, 2 ≤ m i) {n r₀ : ℕ} {L : ℝ}
    (hr₀ : 3 ≤ r₀) (hd : SmallDensityPrice r₀)
    (hh : (groupCutoff L n:ℝ) ≤ 1000*rho L*Real.log n) :
    ∃ Y, ExponentialCost (tableLaw m) Y 384 (groupBudget L n) ∧
      ∀ w, (∑ i ∈ Finset.range (groupCutoff L n), densityPrice (densityRank m r₀ n w i)) ≤ Y w := by
  letI := table_probability hm
  let N := groupCutoff L n
  let K := densityRanks r₀ n
  obtain ⟨Y,hy,hc⟩ := threshold_cost (μ:=tableLaw m) (Finset.range N)
    K 1 (fun _ => 0) densityRate densityPrice (densityEvent m n)
    (by norm_num : (0:ℝ)<384) (by decide) (unit_separated _) (fun i _ =>
      (density_window m n i).meas) (fun _ _ => by unfold densityRate; positivity)
    (fun i _ => densityPrice_nonneg i) (fun _ _ _ _ _ => le_rfl)
    (fun _ hi hs => density_independent hm n (fun _ hj =>
      hr₀.trans (Finset.mem_Icc.mp (Finset.mem_product.mp (hi hj)).2).1) hs)
  refine ⟨Y,hy.enlarge ?_,densityRank_sum hc⟩
  have ha : (∑ r ∈ K, densityRate r * Real.exp (384*densityPrice r)) ≤ 0.000001*4 := by
    refine (Finset.sum_le_sum (s:=K) (fun r h => hd r (Finset.mem_Icc.mp h).1)).trans ?_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_budget _ _ (fun _ _ => le_rfl)) (by norm_num)
  simp only [Finset.card_range,windowPrice,mul_zero,Nat.zero_div,zero_add,Nat.cast_one,one_mul]
  unfold groupBudget
  unfold N
  linarith only [hh,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α:=ℝ) (groupCutoff L n)),
    Nat.cast_nonneg (α:=ℝ) (groupCutoff L n)]

end KacChapterSeven
