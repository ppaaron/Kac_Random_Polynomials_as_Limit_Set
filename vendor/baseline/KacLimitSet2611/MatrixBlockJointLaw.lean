import KacLimitSet2611.MatrixBlockSmallBallScale
import Mathlib.Probability.Independence.InfinitePi

/-! Independent coordinates with an injective matrix index give the
product law used by the shifted matrix concentration theorem. -/
open MeasureTheory ProbabilityTheory Set Matrix Finset
open scoped BigOperators Matrix

namespace KacLimitSet2611

theorem map_matrixBlockCoordinates
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} {k d : ℕ} {ξ : ι → Ω → ℝ} (hξ : iIndepFun ξ μ)
    (hξm : ∀ i,Measurable (ξ i))
    (v : Fin k × Fin d → ι) (hv : Function.Injective v) :
    μ.map (fun ω i j => ξ (v (i,j)) ω) =
      Measure.infinitePi (fun i => Measure.infinitePi (fun j => μ.map (ξ (v (i,j))))) := by
  let f (ω : Ω) (p : Fin k × Fin d) := ξ (v p) ω
  let e := MeasurableEquiv.curry (Fin k) (Fin d) ℝ
  have hf : Measurable f := measurable_pi_iff.mpr (fun p => hξm (v p))
  have hprod : μ.map f = Measure.infinitePi (fun p => μ.map (ξ (v p))) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun p => hξm (v p))).mp (hξ.precomp hv)
  haveI (i : Fin k) (j : Fin d) : IsProbabilityMeasure (μ.map (ξ (v (i,j)))) :=
    Measure.isProbabilityMeasure_map (hξm _).aemeasurable
  change μ.map (e ∘ f) = _
  rw [←Measure.map_map e.measurable hf,hprod]
  exact Measure.infinitePi_map_curry (fun i j => μ.map (ξ (v (i,j))))

theorem measureReal_matrixCoordinates_ball_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ι : Type*} [DecidableEq ι] {m d : ℕ} (hm : 0 < m)
    {ξ : ι → Ω → ℝ} (hξ : iIndepFun ξ μ) (hξm : ∀ i,Measurable (ξ i))
    (v : Fin (2*m) × Fin d → ι) (hv : Function.Injective v)
    (S : Finset ι) (hS : ∀ i j,v (i,j)∉S)
    (W : (S → ℝ) → Fin d → ℝ) (hW : Measurable W)
    (A : Fin (2*m) → Matrix (Fin d) (Fin d) ℝ) {s r p ρ : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hp : 0 < p) (hp₁ : p≤1) (hρ : 0 < ρ)
    (hnorm : ∀ i (z : Fin d → ℝ), s^2*(∑ j : Fin d,(z j)^2) ≤
      ∑ j : Fin d,((A i *ᵥ z) j)^2)
    (hν : ∀ i a, (μ.map (ξ i)).real (Icc (a-r) (a+r))≤1-p) (a : Fin d → ℝ) :
    μ.real {ω | (∑ j : Fin d,
      (W (fun i : S => ξ i ω) j+matrixBlockSum A (fun i k => ξ (v (i,k)) ω) j-a j)^2)≤ρ^2} ≤
      Real.exp (1/2)*
        ((20/(1-Real.exp (-(1/4:ℝ))))*(1+ρ/(s*r))/Real.sqrt ((m:ℝ)*p))^d := by
  let I := (Finset.univ : Finset (Fin (2*m) × Fin d)).image v
  let U (ω : Ω) := W (fun i : S => ξ i ω)
  let V (ω : Ω) (i : Fin (2*m)) (j : Fin d) := ξ (v (i,j)) ω
  let ν (i : Fin (2*m)) (j : Fin d) := μ.map (ξ (v (i,j)))
  let F (ω : Ω) := (U ω,V ω)
  have hU : Measurable U := hW.comp (measurable_pi_iff.mpr (fun i => hξm i))
  have hV : Measurable V :=
    measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => hξm (v (i,j))))
  have hF : Measurable F := hU.prodMk hV
  have hf (i : Fin (2*m)) (j : Fin d) : v (i,j)∈I :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hSI : Disjoint S I := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp hx'
    exact hS i j hx
  have hi : IndepFun U V μ := by
    have h := iIndepFun.indepFun_finset S I hSI hξ hξm
    let g (z : I → ℝ) (i : Fin (2*m)) (j : Fin d) := z ⟨v (i,j),hf i j⟩
    have hg : Measurable g :=
      measurable_pi_iff.mpr (fun i => measurable_pi_iff.mpr (fun j => measurable_pi_apply _))
    exact h.comp hW hg
  have hVlaw : μ.map V = Measure.infinitePi (fun i => Measure.infinitePi (ν i)) :=
    map_matrixBlockCoordinates hξ hξm v hv
  have hFlaw : μ.map F =
      (μ.map U).prod (Measure.infinitePi (fun i => Measure.infinitePi (ν i))) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable hV.aemeasurable).mp hi,hVlaw]
  haveI : IsProbabilityMeasure (μ.map U) := Measure.isProbabilityMeasure_map hU.aemeasurable
  haveI (i : Fin (2*m)) (j : Fin d) : IsProbabilityMeasure (ν i j) :=
    Measure.isProbabilityMeasure_map (hξm _).aemeasurable
  let E : Set ((Fin d → ℝ) × (Fin (2*m) → Fin d → ℝ)) :=
    {x | (∑ j : Fin d,(x.1 j+matrixBlockSum A x.2 j-a j)^2)≤ρ^2}
  have hE : MeasurableSet E := by
    apply measurableSet_le _ measurable_const
    apply Finset.measurable_sum
    intro j _
    have hx : Measurable (fun x : (Fin d → ℝ) × (Fin (2*m) → Fin d → ℝ) => x.1 j) :=
      (measurable_pi_apply j).comp measurable_fst
    have hy : Measurable (fun x : (Fin d → ℝ) × (Fin (2*m) → Fin d → ℝ) =>
        matrixBlockSum A x.2 j) :=
      (measurable_pi_apply j).comp ((measurable_matrixBlockSum A).comp measurable_snd)
    exact ((hx.add hy).sub_const _).pow_const 2
  change μ.real (F ⁻¹' E) ≤ _
  rw [←map_measureReal_apply hF hE,hFlaw]
  exact measureReal_shifted_matrixBlockSum_ball_le hm ν (μ.map U) A hs hr hp hp₁ hρ hnorm
    (fun i j => hν (v (i,j))) a

end KacLimitSet2611

