import KacChapterSeven.GapExponential

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapTilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (θ : ℝ) :=
  P.tilted (fun x => θ*X x)

theorem gapTilt_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : ℝ} {X Y : Ω → ℝ} (hx : Integrable (fun x => Real.exp (θ*X x)) P)
    (hy : Integrable (fun x => Real.exp (θ*Y x)) (gapTilt P X θ)) :
    Integrable (fun x => Real.exp (θ*(X x+Y x))) P ∧
    mgf (fun x => X x + Y x) P θ = mgf X P θ * mgf Y (gapTilt P X θ) θ := by
  have hi := (integrable_tilted_iff hx _).mp hy
  have hp := mgf_pos hx
  constructor
  · simp only [mul_add,Real.exp_add]
    exact hi
  · rw [show mgf Y (gapTilt P X θ) θ = ∫ x, Real.exp (θ*Y x)
        ∂P.tilted (fun x => θ*X x) from rfl,
      integral_tilted_mul_eq_mgf,←integral_const_mul]
    unfold mgf at hp ⊢
    apply integral_congr_ae
    apply ae_of_all
    intro x
    dsimp only
    rw [smul_eq_mul,mul_add,Real.exp_add,←mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem subcritical_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → ℝ} (hy : Measurable Y) {B θ : ℝ} (ht : θ ∈ Ioc (0:ℝ) 3)
    (hi : Integrable (fun x => Real.exp (3*Y x)) P)
    (hb : mgf Y P 3 ≤ Real.exp (3*B)) :
    Integrable (fun x => Real.exp (θ*Y x)) P ∧ mgf Y P θ ≤ 2*Real.exp (θ*B) := by
  let r := Real.exp (θ*B - 3*B)
  have hr : 0 < r := Real.exp_pos _
  have h (x : Ω) : Real.exp (θ*Y x) ≤ Real.exp (θ*B)+r*Real.exp (3*Y x) := by
    rcases le_total (Y x) B with hl|hl
    · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hl ht.1.le)).trans
        (le_add_of_nonneg_right (by positivity))
    · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
      unfold r
      rw [←Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hl)])
  have hj := (integrable_const (μ:=P) (Real.exp (θ*B))).add (hi.const_mul r)
  have hk : Integrable (fun x => Real.exp (θ*Y x)) P :=
    hj.mono' (by fun_prop) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact h x)
  refine ⟨hk,?_⟩
  apply (integral_mono hk hj h).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (hi.const_mul r),integral_const,probReal_univ,
    one_smul,integral_const_mul]
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hr.le)).trans
  unfold r
  rw [←Real.exp_add,sub_add_cancel,two_mul]

end KacChapterSeven
