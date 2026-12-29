import KacChapterSeven.LastZone
import KacLimitSet2611.GaussianForwardUnitGood

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def jetMesh (T B : ℝ) := ⌈B*T^6⌉₊
def jetScale (T : ℝ) := (T^5)⁻¹
def jetException (T B a b : ℝ) : Set Path :=
  gaussianEndpointCellBad a b (jetScale T) ∪
    ⋃ i ∈ Finset.range (⌊T⌋₊+1), gaussianUnitDerivativeBad i (B*T) ∪
      gaussianGridJetCellBad i (jetMesh T B) (jetScale T)

def JetSafe (T a b : ℝ) (g : Path) :=
  let f := fun u => gaussianRegularProcess u g
  jetScale T < |f a| ∧ jetScale T < |f b| ∧
    ∀ t ∈ Icc a b, |f t| ≤ jetScale T → jetScale T ≤ |deriv f t|

theorem jet_safe {T B a b : ℝ} (ht : 0 < T) (hb : 0 < B) (ha : 0 ≤ a) (hu : b ≤ T)
    {g : Path} (hg : g ∉ jetException T B a b) : JetSafe T a b g := by
  let f := fun u => gaussianRegularProcess u g
  refine ⟨lt_of_not_ge (fun h => hg (Or.inl ⟨0,?_⟩)),
    lt_of_not_ge (fun h => hg (Or.inl ⟨1,?_⟩)),?_⟩
  · simpa only [endpointCandidateSite,Fin.val_zero,if_true] using h
  · simpa [endpointCandidateSite] using h
  intro t htv hv
  let i := ⌊t⌋₊
  have hti : t ∈ Icc (i:ℝ) ((i:ℝ)+1) := ⟨Nat.floor_le (ha.trans htv.1),(Nat.lt_floor_add_one _).le⟩
  have hi : i ∈ Finset.range (⌊T⌋₊+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono (htv.2.trans hu)))
  have hr : g ∉ gaussianUnitDerivativeBad i (B*T) ∪
      gaussianGridJetCellBad i (jetMesh T B) (jetScale T) :=
    fun h => hg (Or.inr (mem_iUnion₂.mpr ⟨i,hi,h⟩))
  have hf : ContDiff ℝ 2 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    exact (gaussianRegularProcess_analytic g x (mem_univ x)).contDiffAt
  have hmesh : B*T/((jetMesh T B:ℝ)+1) ≤ jetScale T := by
    unfold jetScale
    rw [div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
    have h : B*T^6 ≤ (jetMesh T B:ℝ) := Nat.le_ceil _
    linarith only [h]
  have henv (u : ℝ) (hh : u ∈ Icc (i:ℝ) ((i:ℝ)+1)) :
      |deriv f u| ≤ B*T ∧ |deriv (deriv f) u| ≤ B*T :=
    ⟨le_of_not_gt (fun h => hr (Or.inl ⟨u,hh,Or.inl h⟩)),
     le_of_not_gt (fun h => hr (Or.inl ⟨u,hh,Or.inr h⟩))⟩
  exact le_of_not_gt (fun hh => hr (Or.inr (exists_unitGridPoint_small_jet hf hti
    (by positivity) hmesh henv hv hh.le)))

end KacChapterSeven
