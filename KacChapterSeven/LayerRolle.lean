import KacChapterSeven.KernelRows

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

def restoredRow (m b : Path) (σ : ℝ) (w : MarkTable) (a : Path) (i : ℕ) :=
  rowTerm m b σ w i + σ^i * a i

def rowRemainder (m b : Path) (σ : ℝ) (a : Path) (E F : Finset ℕ) (t : ℝ) (n h q : ℕ) :=
  ∀ x ∈ Icc t (t+t/1024),
    ‖∑ i ∈ Finset.range (n+1), ((σ^i*a i:ℝ):ℂ) * filteredHighDerivativeKernel E F t h q i (x:ℂ)‖ ≤
      Real.exp (-(h:ℝ)/32)*scaleSD m b t⁻¹

def rowRoots (ξ : Path) (n h : ℕ) (t : ℝ) :=
  ∃ z : Fin (2*h) → ℝ, StrictMono z ∧ (∀ i, z i ∈ Icc t (t+t/1024)) ∧
    ∀ i, kacLogCoordinateEval ξ n (z i) = 0

variable {m b a : Path} {L A σ : ℝ} {w : MarkTable} {n h q : ℕ} {t : ℝ} {E F : Finset ℕ}

theorem LayerRow.rolle (hr : LayerRow m b L A σ w n h) (hk : LayerKernel E F t h q)
    (ha : rowRemainder m b σ a E F t n h q)
    (hz : rowRoots (restoredRow m b σ w a) n h t) :
    |∑ i ∈ Finset.range (n+1), filteredNormalizedDerivativeWeight E F t q i *
      restoredRow m b σ w a i| ≤
      (Real.exp (-(h:ℝ)/8)+Real.exp (-(h:ℝ)/32))*scaleSD m b t⁻¹ := by
  have hs := scaleSD_pos (all_scales hr.params (by linarith [hr.large])) b t⁻¹
  obtain ⟨z,hz,hi,hzero⟩ := hz
  obtain ⟨u,hu,hui,huz⟩ := exists_finite_filtered_log_root_witness_of_capacity
    (q:=h) E _ n hz hi hzero (by have := hk.card; omega)
  apply filtered_log_jet_le_high_kernel_of_ordered_roots _ E F _ h _ hk.pos
    (by have := hk.room; omega) hk.scale hu hui huz (by positivity)
  intro x hx
  simp only [restoredRow,Complex.ofReal_add,add_mul,Finset.sum_add_distrib]
  exact (norm_add_le _ _).trans (add_le_add (hr.high hk hx.1) (ha x hx))

theorem LayerRow.prefix (hr : LayerRow m b L A σ w n h) (hk : LayerKernel E F t h q)
    (ha : rowRemainder m b σ a E F t n h q) (hh : 512 ≤ (h:ℝ))
    (hz : rowRoots (restoredRow m b σ w a) n h t) {u : ℕ} (hu : 8*(h:ℝ) ≤ t*u)
    (hun : u ≤ n+1) :
    |(∑ i ∈ Finset.range u, filteredNormalizedDerivativeWeight E F t q i *
        rowTerm m b σ w i) +
      (∑ i ∈ Finset.range (n+1), filteredNormalizedDerivativeWeight E F t q i *
        (σ^i*a i))| ≤ Real.exp (-(h:ℝ)/256)*scaleSD m b t⁻¹ := by
  have hs := scaleSD_pos (all_scales hr.params (by linarith [hr.large])) b t⁻¹
  have hv := hr.rolle hk ha hz
  simp only [restoredRow,mul_add,Finset.sum_add_distrib] at hv
  let f (i : ℕ) := filteredNormalizedDerivativeWeight E F t q i * rowTerm m b σ w i
  have he := Finset.sum_range_add_sum_Ico f hun
  have hv' := hr.low hk hu
  have hh' : Real.exp (-(h:ℝ)/8)+Real.exp (-(h:ℝ)/32)+Real.exp (-(h:ℝ)/8) ≤
      Real.exp (-(h:ℝ)/256) := by
    linarith only [high_jet_remainder_tolerance hh,
      Real.exp_le_exp.mpr (by linarith : -(h:ℝ)/8 ≤ -(h:ℝ)/128),
      Real.exp_le_exp.mpr (by linarith : -(h:ℝ)/8 ≤ -(h:ℝ)/32)]
  dsimp only [f] at he
  rw [eq_sub_of_add_eq he,sub_add_eq_add_sub]
  apply (abs_sub _ _).trans
  apply (add_le_add hv hv').trans
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right hh' hs.le

end KacChapterSeven
