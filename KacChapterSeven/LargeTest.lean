import KacChapterSeven.CrowdedCell

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

structure LargeTest (S : Finset ℝ) (l : ℝ → ℝ) (M r N p k J : ℕ)
    (L Q Y a b h B H D : ℝ) : Prop where
  grid : SecantGrid (groupLength M) Q h N
  mesh : PeakMesh S l r L Q Y a b
  coarse : LocalPacking S (Real.exp (-H)) k
  degree : r/10 + J*(p*k) + p + r/2 ≤ r
  cost : N*((↑(p*k):ℝ)*peakPenalty r Y) ≤ H/2
  steps : N*(L*b-(L*a-1)) < J*(H/2)
  labels : a ≤ b
  loss : Real.log (1+2*Y) ≤ H
  positive : 0 ≤ B ∧ 0 ≤ D
  small : N*testBudget B D Y p + 50*L*Y*h < (↑(r/2:ℕ):ℝ)*Real.log 2

variable {S : Finset ℝ} {l : ℝ → ℝ} {n M r N p k J : ℕ}
  {L Q Y a b h B H D : ℝ} {ι : Type} {T : Finset ι} {q : ι → ℝ}

theorem LargeTest.choose (u : LargeTest S l M r N p k J L Q Y a b h B H D)
    (ht : T.card ≤ r/10) (hq : ∀ i ∈ T, 0 ≤ q i) :
    ∃ U ⊆ S, U.card ≤ J*(p*k) ∧ ∀ t ∈ testCenters h N, ∃ V,
      PeakWitness S V l L (filterPoly T q * filterPoly U id) t H (Real.exp (-H)) p := by
  have hc : ((testCenters h N).card:ℝ) ≤ N :=
    Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range N))
  have hg := u.degree
  have hd := (filterPoly_degree T q).trans ht
  apply u.mesh.witnesses (fun _ hh => (u.grid.mem hh).2.1)
    (filterPoly_ne hq) (by omega) _ _ u.coarse (Real.exp_pos _).le
  · exact (mul_le_mul_of_nonneg_right hc
      (mul_nonneg (Nat.cast_nonneg _) u.mesh.penalty)).trans u.cost
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc
    (by linarith [mul_le_mul_of_nonneg_left u.labels u.mesh.pos.le])) u.steps

/-- A large root count forces all the isolated tests at some common centre
to be small. All polynomial factors may be chosen before observing amplitudes. -/
theorem LargeTest.small_values (u : LargeTest S l M r N p k J L Q Y a b h B H D)
    (ht : T.card ≤ r/10) (hq : ∀ i ∈ T, 0 ≤ q i) {U : Finset ℝ} (hu : U ⊆ S)
    (hu' : U.card ≤ J*(p*k)) {m : Path} {i : ℕ} {x : Path} {A : ℝ}
    (hm : 0 < m i) (hA : 0 ≤ A)
    (gc : GroupControl (m i) L A Q B n r x S l (filterPoly T q))
    (hz : r ≤ realRootCount (kacPolynomial x n) (groupBand m L M i)) :
    ∃ s ∈ testCenters h N, ∀ V ⊆ S, V.card = p →
      AllTestsSmall (m i) L A s D n x S V l (filterPoly T q * filterPoly U id) := by
  have hg := u.degree
  have hd := (filterPoly_degree T q).trans ht
  have hL := u.mesh.pos
  have hv := group_zero_witness hm hL x u.mesh.large hz
  rw [show L/m i = L*1/m i by ring] at hv
  have hw := ((orderedZeros.band hm hL hv).remove hm hL T q (by omega)).remove
    hm hL U id (by omega)
  have he : polyPath (m i) (filterPoly T q * filterPoly U id) x =
      filterPath (m i) U id (filterPath (m i) T q x) := by
    rw [polyPath_filter]
    have hj : polyPath (m i) (filterPoly T q) x = filterPath (m i) T q x := by
      ext j
      simp only [polyPath,eval_filterPoly,filterPath]
    rw [hj]
  rw [←he] at hw
  have hh := u.mesh.degree (by omega : (filterPoly T q).natDegree+U.card ≤ r) (filterPoly_ne hq) hu
  have hp := (natDegree_mul_le (p:=filterPoly T q) (q:=filterPoly U id)).trans
    (Nat.add_le_add hd ((filterPoly_degree U id).trans hu'))
  exact gc.small_cell u.grid u.mesh (by omega) hh.2 (dvd_mul_right _ _) hA hm
    (hw.truncate (by omega : r/2 ≤ r-T.card-U.card)) u.positive.1 u.positive.2 u.small

end KacChapterSeven
