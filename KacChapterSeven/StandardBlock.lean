import KacChapterSeven.LayerDistance

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W H G : ℕ → Ω → ℝ} {v h a q : ℝ}

/-- Section 7.3 for arbitrary independent coefficient pairs. In particular,
the permitted variance increment is independent of the layer amplitude. -/
theorem uniform_block_comparison
    (hm : ∀ i, Measurable (W i)) (hm' : ∀ i, Measurable (H i))
    (hi : iIndepFun (fun i ω => (W i ω, H i ω)) P) (hi' : ∀ i, IndepFun (W i) (H i) P)
    (hw : ∀ i, MemLp (W i) 2 P) (hz : ∀ i, MemLp (H i) 2 P)
    (hw0 : ∀ i, (∫ ω, W i ω ∂P) = 0) (hz0 : ∀ i, (∫ ω, H i ω ∂P) = 0)
    (hw2 : ∀ i, (∫ ω, W i ω ^ 2 ∂P) = v) (hz2 : ∀ i, (∫ ω, H i ω ^ 2 ∂P) = h)
    (hv : 1 ≤ v) (hh : 0 ≤ h) (ha : 0 < a) (hq : 0 < q) {m : ℕ} (hN : 0 < m)
    (hprev : P.real (blockFailure (fun i ω => W i ω / √v) G m (a/2)) ≤ q/2)
    (hsmall : h ≤ q*a^2/64) :
    P.real (blockFailure (fun i ω => (W i ω + H i ω)/√(v+h)) G m a) ≤ q := by
  apply block_transfer_budget ha _ _ _ _ _ hN hprev hsmall hq
  · intro i
    simp only [Pi.sub_apply]
    exact (((hm i).add (hm' i)).div_const _).sub ((hm i).div_const _)
  · exact hi.comp (fun _ (p : ℝ × ℝ) => (p.1+p.2)/√(v+h) - p.1/√v) (by intro i; fun_prop)
  · intro i
    change MemLp (fun ω => standardizedChange v h (W i ω) (H i ω)) 2 P
    simp_rw [change_linear]
    exact ((hw i).const_mul _).add ((hz i).const_mul _)
  · intro i
    change (∫ ω, standardizedChange v h (W i ω) (H i ω) ∂P) = 0
    simp_rw [change_linear]
    rw [integral_add (((hw i).integrable (by norm_num)).const_mul _)
      (((hz i).integrable (by norm_num)).const_mul _), integral_const_mul,integral_const_mul,
      hw0,hz0,mul_zero,mul_zero,zero_add]
  · exact fun i => (change_moment (hw i) (hz i) (hi' i) (hz0 i) (hw2 i) (hz2 i) hv hh).2

end KacChapterSeven
