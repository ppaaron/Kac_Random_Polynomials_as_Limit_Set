import KacChapterSeven.ParityWeights
import KacChapterSeven.GapTransverse
import KacLimitSet2611.GaussianForwardSignedLaw

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def gapSign (s : Bool) : ℝ := if s then 1 else -1

theorem gapSign_abs (s : Bool) : |gapSign s| = 1 := by cases s <;> norm_num [gapSign]

def mixedPath (g : Path) (s : Bool) := boolTable (rotatePaths (parityPaths g)) s

theorem mixedPath_eval (g : Path) (s : Bool) (j : ℕ) :
    mixedPath g s j = (g (2*j) + gapSign s * g (2*j+1))/√2 := by
  cases s <;> simp [mixedPath,boolTable,rotatePaths,parityPaths,gapSign,pairMix_eval,sub_eq_add_neg]

def AccuratePath (g : Path) :=
  (fun u => gaussianRegularProcess u g) = kacSechPowerSeries g ∧
    ∀ x : ℝ, |x| < 1 → Summable (fun n => g n * x^n)

theorem accurate_path : ∀ᵐ g ∂gaussianCoefficientMeasure, AccuratePath g := by
  filter_upwards [gaussianRegularProcess_ae_path,gaussianAnalyticProcess_powerSeries_ae,
    gaussianPowerSeries_absolute_ae] with g hg ht hs
  exact ⟨funext fun u => (hg u).trans (ht u),fun x hx => (hs x hx).of_norm⟩

theorem parity_series_value {g : Path} {s : Bool} (u : ℝ)
    (hg : AccuratePath (signedKacCoefficients (gapSign s) g))
    (hm : AccuratePath (mixedPath g s)) (hc : AccuratePath (mixedPath g (!s))) :
    gaussianRegularProcess u (signedKacCoefficients (gapSign s) g) =
    wMain u * gaussianRegularProcess (gapClock u) (mixedPath g s) +
    wCross u * gaussianRegularProcess (gapClock u) (mixedPath g (!s)) := by
  let v := gapClock u
  let x := Real.tanh u
  let y := Real.tanh v
  let F := fun j : ℕ => (Real.cosh u)⁻¹*(signedKacCoefficients (gapSign s) g j * x^j)
  have hs := (hg.2 x (Real.abs_tanh_lt_one _)).mul_left (Real.cosh u)⁻¹
  have he : Summable (fun i => F (2*i)) :=
    hs.comp_injective (i:=fun i => 2*i) (by intro i j hij; dsimp at hij; omega)
  have ho : Summable (fun i => F (2*i+1)) :=
    hs.comp_injective (i:=fun i => 2*i+1) (by intro i j hij; dsimp at hij; omega)
  have hv : HasSum F (gaussianRegularProcess u (signedKacCoefficients (gapSign s) g)) := by
    rw [congrFun hg.1 u]
    exact (hg.2 x (Real.abs_tanh_lt_one _)).hasSum.mul_left _
  rw [congrFun hm.1 v,congrFun hc.1 v]
  have h₁ := ((hm.2 y (Real.abs_tanh_lt_one _)).hasSum.mul_left (Real.cosh v)⁻¹).mul_left (wMain u)
  have h₂ := ((hc.2 y (Real.abs_tanh_lt_one _)).hasSum.mul_left (Real.cosh v)⁻¹).mul_left (wCross u)
  rw [hv.unique (he.hasSum.even_add_odd ho.hasSum)]
  apply (he.hasSum.add ho.hasSum).unique
  refine (h₁.add h₂).congr_fun (fun j => ?_)
  have hid : gapSign (!s) = -gapSign s := by cases s <;> norm_num [gapSign]
  have hsq : gapSign s ^ 2 = 1 := by cases s <;> norm_num [gapSign]
  have hy : y = x^2 := gapClock_tanh u
  rw [mixedPath_eval,mixedPath_eval,hid]
  simp only [F,signedKacCoefficients,pow_succ,pow_mul,hsq,one_pow,one_mul,hy]
  have h0 := Real.cosh_pos u
  have h1 := Real.cosh_pos v
  have ha : wMain u + wCross u = √2 * Real.cosh v / Real.cosh u := (wMain_cross u).1
  have hb : wMain u - wCross u = √2 * Real.cosh v * x / Real.cosh u := (wMain_cross u).2
  rw [show wMain u = (√2 * Real.cosh v / Real.cosh u + √2 * Real.cosh v * x / Real.cosh u)/2 by
    linarith only [ha,hb],show wCross u = (√2 * Real.cosh v / Real.cosh u -
      √2 * Real.cosh v * x / Real.cosh u)/2 by linarith only [ha,hb]]
  field_simp
  ring

end KacChapterSeven
