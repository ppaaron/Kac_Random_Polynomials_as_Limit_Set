import KacFiniteMomentLimitSet.GaussianCoreStatistic
import KacFiniteMomentLimitSet.TransferWindowScales
import KacFiniteMomentLimitSet.FiniteHitSelector
import KacLimitSet2611.MeasurableKacRootCounts

set_option autoImplicit false

open MeasureTheory Filter Set Finset KacLimitSet2611
open scoped Topology

namespace KacFiniteMomentLimitSet

def dyadicDegreeHit {Γ : Type*} (f : ℕ → Γ → ℝ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) : Set Γ :=
  {g | ∃ n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b), n ∈ A ∧ |f n g - c| < δ}

theorem measurableSet_dyadicDegreeHit {Γ : Type*} [MeasurableSpace Γ]
    (f : ℕ → Γ → ℝ) (hf : ∀ n, Measurable (f n)) (A : Set ℕ) (c δ : ℝ) (b : ℕ) :
    MeasurableSet (dyadicDegreeHit f A c δ b) := by
  have hEq : dyadicDegreeHit f A c δ b = ⋃ n : ℕ, ⋃ (_hn : n ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b)),
      ⋃ (_hA : n ∈ A), {g | |f n g - c| < δ} := by
    ext g
    simp only [dyadicDegreeHit, mem_setOf_eq, mem_iUnion]
    constructor <;> rintro ⟨n, hn, hA, hNear⟩ <;> exact ⟨n, hn, hA, hNear⟩
  rw [hEq]
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iUnion (fun _ => MeasurableSet.iUnion
    (fun _ => measurableSet_lt ((hf n).sub_const c).abs measurable_const)))

def gaussianCoreHitSet (q : ℝ → ℕ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) : Set (ℤ → ℝ) :=
  dyadicDegreeHit (fun n g => gaussianSignedCoreCount
    (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
      (sparseCoreRight (dyadicLogScale b)) n g / Real.log (n : ℝ)) A c δ b

def originalExteriorHitSet (A : Set ℕ) (c δ : ℝ) (b : ℕ) : Set (ℕ → ℝ) :=
  dyadicDegreeHit (fun n ξ => normalizedRootCount ξ {x | 1 < |x|} n) A c δ b

theorem measurableSet_gaussianCoreHitSet (q : ℝ → ℕ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) :
    MeasurableSet (gaussianCoreHitSet q A c δ b) :=
  measurableSet_dyadicDegreeHit _ (fun n => (measurable_gaussianSignedCoreCount _ _ n).div_const _) A c δ b

theorem measurableSet_originalExteriorHitSet (A : Set ℕ) (c δ : ℝ) (b : ℕ) :
    MeasurableSet (originalExteriorHitSet A c δ b) :=
  measurableSet_dyadicDegreeHit _ measurable_normalizedRootCount_exterior A c δ b

def gaussianCoreCandidateSet (q : ℝ → ℕ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) (i : Fin (2 ^ b)) : Set (ℤ → ℝ) :=
  {g | 2 ^ b + i.val ∈ A ∧ |gaussianSignedCoreCount
    (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
      (sparseCoreRight (dyadicLogScale b)) (2 ^ b + i.val) g / Real.log ((2 ^ b + i.val : ℕ) : ℝ) - c| < δ}

theorem measurableSet_gaussianCoreCandidateSet (q : ℝ → ℕ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) (i : Fin (2 ^ b)) :
    MeasurableSet (gaussianCoreCandidateSet q A c δ b i) := by
  by_cases hA : 2 ^ b + i.val ∈ A
  · simpa only [gaussianCoreCandidateSet, hA, true_and] using
      (measurableSet_lt (((measurable_gaussianSignedCoreCount _ _ (2 ^ b + i.val)).div_const _).sub_const c).abs measurable_const
        : MeasurableSet {g : ℤ → ℝ | |gaussianSignedCoreCount
          (sparseCoreLeft (dyadicLogScale b) (q (dyadicLogScale b) : ℝ))
            (sparseCoreRight (dyadicLogScale b)) (2 ^ b + i.val) g / Real.log ((2 ^ b + i.val : ℕ) : ℝ) - c| < δ})
  · simp only [gaussianCoreCandidateSet, hA, false_and, setOf_false]
    exact MeasurableSet.empty

theorem gaussianCoreHitSet_iff_candidate (q : ℝ → ℕ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) (g : ℤ → ℝ) :
    g ∈ gaussianCoreHitSet q A c δ b ↔ ∃ i : Fin (2 ^ b), g ∈ gaussianCoreCandidateSet q A c δ b i := by
  constructor
  · rintro ⟨n, hn, hA, hNear⟩
    have hLow := (Finset.mem_Ico.mp hn).1
    have hHigh := (Finset.mem_Ico.mp hn).2
    let i : Fin (2 ^ b) := ⟨n - 2 ^ b, by omega⟩
    refine ⟨i, ?_⟩
    have hEq : 2 ^ b + i.val = n := Nat.add_sub_of_le hLow
    simpa only [gaussianCoreCandidateSet, mem_setOf_eq, hEq] using And.intro hA hNear
  · rintro ⟨i, hA, hNear⟩
    refine ⟨2 ^ b + i.val, Finset.mem_Ico.mpr ⟨by omega, by have h := i.isLt; omega⟩, hA, hNear⟩

noncomputable def gaussianCoreSelector (q : ℝ → ℕ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) (g : ℤ → ℝ) : Fin (2 ^ b) := by
  letI : NeZero (2 ^ b : ℕ) := ⟨by positivity⟩
  exact finiteHitSelector (gaussianCoreCandidateSet q A c δ b) g

theorem measurable_gaussianCoreSelector (q : ℝ → ℕ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) :
    Measurable (gaussianCoreSelector q A c δ b) := by
  letI : NeZero (2 ^ b : ℕ) := ⟨by positivity⟩
  exact measurable_finiteHitSelector _ (measurableSet_gaussianCoreCandidateSet q A c δ b)

theorem gaussianCoreSelector_hits (q : ℝ → ℕ) (A : Set ℕ) (c δ : ℝ) (b : ℕ) (g : ℤ → ℝ)
    (hHit : g ∈ gaussianCoreHitSet q A c δ b) :
    g ∈ gaussianCoreCandidateSet q A c δ b (gaussianCoreSelector q A c δ b g) := by
  letI : NeZero (2 ^ b : ℕ) := ⟨by positivity⟩
  exact finiteHitSelector_spec _ g ((gaussianCoreHitSet_iff_candidate q A c δ b g).mp hHit)

theorem selected_degree_mem_dyadic_block (b : ℕ) (i : Fin (2 ^ b)) :
    2 ^ b + i.val ∈ Finset.Ico (2 ^ b) (2 * 2 ^ b) :=
  Finset.mem_Ico.mpr ⟨by omega, by have h := i.isLt; omega⟩

end KacFiniteMomentLimitSet
