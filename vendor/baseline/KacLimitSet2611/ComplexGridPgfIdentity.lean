import KacLimitSet2611.CountGeneratingFunction
import KacLimitSet2611.GaussianGridDeterminantReduction
import KacLimitSet2611.EndpointFactorOverRing

/-! The finite generating determinant extends to a complex generating
variable by the identity theorem. -/
open MeasureTheory ProbabilityTheory Matrix Set
open scoped Matrix BigOperators

namespace KacLimitSet2611

noncomputable def complexReducedGridMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B S : Matrix ι ι ℝ) (g : ι → ℝ) (z : ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  let p := (1-z)/2
  fromBlocks (1-p • vecMulVec (fun i => (g i:ℂ)) (fun _ => 1)) (-(p • B.map Complex.ofReal))
    ((p-1) • S.map Complex.ofReal) (1-p • vecMulVec (fun _ => 1) (fun i => (g i:ℂ)))

private theorem analytic_complexReducedGridMatrix_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B S : Matrix ι ι ℝ) (g : ι → ℝ) :
    AnalyticOnNhd ℂ (fun z => (complexReducedGridMatrix B S g z).det) univ := by
  intro z _
  have he (i j : ι ⊕ ι) :
      AnalyticAt ℂ (fun w => complexReducedGridMatrix B S g w i j) z := by
    rcases i with i | i <;> rcases j with j | j <;>
      simp only [complexReducedGridMatrix,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
        fromBlocks_apply₂₂,sub_apply,neg_apply,smul_apply,smul_eq_mul,vecMulVec_apply,map_apply] <;>
      fun_prop
  simp only [det_apply,Units.smul_def,zsmul_eq_mul]
  apply Finset.analyticAt_fun_sum
  intro σ _
  exact AnalyticAt.mul analyticAt_const (Finset.analyticAt_fun_prod _ (fun i _ => he _ _))

private theorem map_realReducedGridMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B S : Matrix ι ι ℝ) (g : ι → ℝ) (z : ℝ) :
    let p := (1-z)/2
    (fromBlocks (1-p • vecMulVec g (fun _ => 1)) (-(p • B))
      ((p-1) • S) (1-p • vecMulVec (fun _ => 1) g)).map Complex.ofReal =
      complexReducedGridMatrix B S g (z:ℂ) := by
  dsimp only
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [complexReducedGridMatrix,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
      fromBlocks_apply₂₂,sub_apply,neg_apply,smul_apply,smul_eq_mul,vecMulVec_apply,map_apply,
      Matrix.one_apply]
  all_goals split <;> simp_all

theorem gaussianGrid_countPgf_sq_eq_reduced_det {L : ℝ} (hL : 0 < L) (m : ℕ) (z : ℂ) :
    let x := gaussianUniformNodes L m
    let D := cellDifferenceMatrix (m+1)
    let B := D*gaussianSmoothNodeMatrix x*D.transpose
    let S := cellSignMatrix (m+1)
    let g := gaussianGridEndpointIncrement x (x 0)
    (countPgf gaussianCoefficientMeasure (gaussianGridSignCount 0 L m) z)^2 =
      (complexReducedGridMatrix B S g z).det := by
  dsimp only
  let x := gaussianUniformNodes L m
  let D := cellDifferenceMatrix (m+1)
  let B := D*gaussianSmoothNodeMatrix x*D.transpose
  let S := cellSignMatrix (m+1)
  let g := gaussianGridEndpointIncrement x (x 0)
  let f (z : ℂ) := (countPgf gaussianCoefficientMeasure (gaussianGridSignCount 0 L m) z)^2
  let G (z : ℂ) := (complexReducedGridMatrix B S g z).det
  have hf : AnalyticOnNhd ℂ f univ := fun z hz =>
    ((gaussianGridSignCount_pgf_entire 0 L m) z hz).pow 2
  have hG : AnalyticOnNhd ℂ G univ := analytic_complexReducedGridMatrix_det B S g
  have hreal (x : ℝ) (hx : 0 < x) : f (x:ℂ) = G (x:ℂ) := by
    let θ := Real.log x
    have hz : Real.exp θ = x := Real.exp_log hx
    have h := gaussianGrid_sign_count_mgf_sq_reduced hL m θ
    let p : ℝ := (1-Real.exp θ)/2
    let M := fromBlocks (1-p • vecMulVec g (fun _ => 1)) (-(p • B))
      ((p-1) • S) (1-p • vecMulVec (fun _ => 1) g)
    change (mgf (fun ω => (gaussianGridSignCount 0 L m ω:ℝ)) gaussianCoefficientMeasure θ)^2 =
      M.det at h
    have e := congrArg Complex.ofReal h
    change Complex.ofRealHom _ = Complex.ofRealHom M.det at e
    rw [map_pow,RingHom.map_det] at e
    have e' : ((mgf (fun ω => (gaussianGridSignCount 0 L m ω:ℝ))
      gaussianCoefficientMeasure θ:ℝ):ℂ)^2 = (M.map Complex.ofReal).det := by
      exact e
    change f (x:ℂ) = _
    rw [← hz]
    change (countPgf gaussianCoefficientMeasure (gaussianGridSignCount 0 L m) (Real.exp θ))^2 =
      (complexReducedGridMatrix B S g (Real.exp θ)).det
    rw [countPgf_exp_eq_mgf]
    exact e'.trans (congrArg Matrix.det (map_realReducedGridMatrix B S g (Real.exp θ)))
  have ha : (1:ℝ) ∈ closure (Ioi (1:ℝ)) := by rw [closure_Ioi]; exact mem_Ici.mpr le_rfl
  have hc := mem_closure_image Complex.continuous_ofReal.continuousAt ha
  have hs : Complex.ofReal '' Ioi (1:ℝ) ⊆ {z | f z = G z} \ {(1:ℂ)} := by
    rintro _ ⟨y,hy,rfl⟩
    have hy' : 1 < y := hy
    refine ⟨hreal y (zero_lt_one.trans hy'),?_⟩
    simpa only [mem_singleton_iff,← Complex.ofReal_one,Complex.ofReal_inj] using ne_of_gt hy'
  have h1 : (1:ℂ) ∈ closure ({z | f z = G z} \ {(1:ℂ)}) :=
    closure_mono hs (by simpa only [Complex.ofReal_one] using hc)
  exact (hf.eqOn_of_preconnected_of_mem_closure hG isPreconnected_univ (mem_univ _) h1) (mem_univ z)

end KacLimitSet2611
