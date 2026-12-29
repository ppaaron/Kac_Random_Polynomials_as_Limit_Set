import KacChapterSeven.GapArray

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open MeasureTheory.Measure

theorem disjoint_degrees {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
    {S : ℕ → Finset ℕ} (hs : Pairwise (Function.onFun Disjoint S)) :
    iIndepFun (fun k (w : MarkTable) (i : ↥(S k)) => w i.val) (tableLaw m) := by
  let T (k : ℕ) := ↥(S k)
  letI := table_probability hm
  let μ := tableLaw m
  let X := fun k (i : T k) (w : MarkTable) => w i.val
  have hinj : Function.Injective (fun p : (k : ℕ) × T k => p.2.val) := by
    rintro ⟨k,i⟩ ⟨l,j⟩ hij
    change i.val = j.val at hij
    have he : k = l := by
      by_contra h
      exact Finset.disjoint_left.mp (hs h) i.property (by rw [hij]; exact j.property)
    subst l
    rw [show i = j from Subtype.ext hij]
  letI := marks_prob hm
  letI : IsProbabilityMeasure (markSpaceLaw m) :=
    inferInstanceAs (IsProbabilityMeasure ((gaussianReal 0 1).prod (marks m)))
  have hcoord : iIndepFun (fun i (w : MarkTable) => w i) μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => markSpaceLaw m) (X := fun _ => id) (fun _ => measurable_id)
  have hflat : iIndepFun (fun p : (k : ℕ) × T k => X p.1 p.2) μ :=
    hcoord.precomp hinj
  have hrow (n : ℕ) : iIndepFun (X n) μ :=
    hflat.precomp (g:=fun i => ⟨n,i⟩) (fun _ _ h => by simpa using h)
  have hmeas (n : ℕ) (i : T n) : Measurable (X n i) := measurable_pi_apply _
  haveI : ∀ n i, IsProbabilityMeasure (μ.map (X n i)) :=
    fun n i => isProbabilityMeasure_map (hmeas n i).aemeasurable
  haveI : ∀ n, IsProbabilityMeasure (μ.map (fun w i => X n i w)) := fun n =>
    isProbabilityMeasure_map (measurable_pi_lambda _ (hmeas n)).aemeasurable
  let curry := MeasurableEquiv.piCurry (fun (n : ℕ) (_ : T n) => MarkSpace)
  have heq : curry ∘ (fun w (p : (n : ℕ) × T n) => X p.1 p.2 w) =
      (fun w n i => X n i w) := rfl
  change iIndepFun (fun n w i => X n i w) μ
  have hflatMap := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun p : (n : ℕ) × T n => hmeas p.1 p.2)).mp hflat
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => measurable_pi_lambda _ (hmeas n)),
    ← heq, ← Measure.map_map curry.measurable
      (measurable_pi_lambda _ (fun p : (n : ℕ) × T n => hmeas p.1 p.2))]
  change map curry (μ.map (fun w (p : (n : ℕ) × T n) => X p.1 p.2 w)) = _
  rw [hflatMap]
  rw [show curry=MeasurableEquiv.piCurry (fun (n : ℕ) (_ : T n) => MarkSpace) from rfl,
    infinitePi_map_piCurry (fun n i => μ.map (X n i))]
  congrm infinitePi (fun n => ?_)
  exact ((iIndepFun_iff_map_fun_eq_infinitePi_map (hmeas n)).mp (hrow n)).symm


def extendBand (S : Finset ℕ) (w : ↥S → MarkSpace) : MarkTable :=
  fun i => if h : i ∈ S then w ⟨i,h⟩ else 0

theorem independent_band_functions {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
    {S : ℕ → Finset ℕ} (hs : Pairwise (Function.onFun Disjoint S))
    {X : ℕ → MarkTable → ℝ} (hx : ∀ k, Measurable (X k))
    (hl : ∀ k x y, (∀ j ∈ S k, x j = y j) → X k x = X k y) :
    iIndepFun X (tableLaw m) := by
  let F (k : ℕ) := X k ∘ extendBand (S k)
  have hf (k : ℕ) : Measurable (F k) := by
    apply (hx k).comp
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ S k
    · simp only [extendBand,dif_pos h]; exact measurable_pi_apply _
    · simp only [extendBand,dif_neg h]; exact measurable_const
  have he : X = (fun k (w : MarkTable) => F k fun i => w i.val) := by
    funext k w
    exact hl k _ _ (fun j hj => by simp [extendBand,hj])
  rw [he]
  exact (disjoint_degrees hm hs).comp F hf

end KacChapterSeven
