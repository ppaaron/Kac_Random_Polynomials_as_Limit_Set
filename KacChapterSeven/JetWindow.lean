import KacChapterSeven.FreshJet
import KacFiniteMomentLimitSet.GrowingCapJointSmallJets

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

abbrev RowIndex := Bool × ℕ

def localVariable (m b : Path) (i : ℕ) (w : MarkTable) := localCoeff m b i (w i)

theorem localVariable_meas (m b : Path) (i : ℕ) : Measurable (localVariable m b i) :=
  (truncatedCoeff_meas _ _).comp (measurable_pi_apply _)

theorem localVariable_independent {m : Path} (hm : ∀ i, 2 ≤ m i) (b : Path) :
    iIndepFun (localVariable m b) (tableLaw m) := by
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  exact iIndepFun_infinitePi (P:=fun _ => markSpaceLaw m)
    (X:=fun j => localCoeff m b j) (fun _ => truncatedCoeff_meas _ _)

def layerJetWeight (m b α : Path) (η t h : ℝ) (E : Finset ℕ) (j : Fin ⌊η*h⌋₊) (i : ℕ) :=
  (finiteExponentFilter E).eval (i:ℝ) * kacLogDerivativeWeight t (⌈1/8*h⌉₊+j.val) i /
    filteredLogDerivativeScale (finiteExponentFilter E) (kacOriginJetSupport t (1/32) (1/4) h)
      t (⌈1/8*h⌉₊+j.val) * α i / scaleSD m b t⁻¹

theorem layerJet_linear (m b α : Path) (η γ t h : ℝ) (E D : Finset ℕ) (z : Fin ⌊η*h⌋₊ → ℝ) :
    layerJetEvent m b α η γ t h E D z = {w | ∀ j,
      |linearCoefficientJet (layerJetWeight m b α η t h E) D
        (fun i => localVariable m b i w) j - z j| ≤ Real.exp (-γ*h)} := by
  ext w
  simp only [layerJetEvent,mem_setOf_eq,filteredNormalizedLogJet,linearCoefficientJet,
    layerJetWeight,localVariable,div_eq_mul_inv]
  simp only [mul_assoc,show ∀ i, (scaleSD m b t⁻¹)⁻¹ * localCoeff m b i (w i) =
    localCoeff m b i (w i) * (scaleSD m b t⁻¹)⁻¹ from fun _ => mul_comm _ _]

def jetWindow (k : ℕ) (h : ℝ) :=
  Finset.Ico ⌈(1/64:ℝ)*2^k*h⌉₊ ⌈(16:ℝ)*2^k*h⌉₊

def jetPrefix (k : ℕ) (h : ℝ) := Finset.range ⌈(16:ℝ)*2^k*h⌉₊

theorem jetWindow_lower {T t h : ℝ} {k i : ℕ} (hT : 3 ≤ T)
    (ht : 0 < t) (hh : 1 ≤ h) (hk : 1 ≤ t*(2:ℝ)^k) (hi : i ∈ jetWindow k h) :
    t⁻¹/T^6 ≤ (i:ℝ)+1 := by
  have hl : (1/64:ℝ)*2^k*h ≤ i :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (Finset.mem_Ico.mp hi).1)
  have h₀ : (64:ℝ) ≤ T^6 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hT 6
    linarith
  apply le_trans _ (le_add_of_nonneg_right zero_le_one)
  apply le_trans _ hl
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hh)
  rw [inv_eq_one_div]
  apply le_trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 1/t) (by norm_num) h₀)
  field_simp
  linarith only [hk]

end KacChapterSeven
