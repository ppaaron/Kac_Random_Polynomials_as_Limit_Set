import KacChapterSeven.RowTypical

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem row_lower {B β κ : ℝ} (hB : 0 < B) (hβ : β < 1) :
    ∀ᶠ n in atTop, ∀ (g : Path) (ε : ℝ), g ∈ rowSafe B β κ ε n →
      ∀ b ∈ Icc (kacMainWindowStart β n) (gaussianFiniteCoreEndpoint n),
      ∀ Q : ℝ → ℝ, Continuous Q → {t | t ∈ Icc (kacMainWindowStart β n) b ∧ Q t = 0}.Finite →
      (∀ t ∈ Icc (kacMainWindowStart β n) b, JetClose (fun u => gaussianRegularProcess u g)
        Q t (kacMainTolerance κ n/2)) →
      (gaussianIntervalZeroCount (kacMainWindowStart β n) b g:ℝ) ≤
        ({t | t ∈ Icc (kacMainWindowStart β n) b ∧ Q t = 0}.ncard:ℝ) + ε*Real.log n := by
  classical
  let M := kacMainPartitionCount β
  let x := kacMainPartitionPoint β
  let a (n : ℕ) (j : Fin (M n)) := x n j.val
  let b (n : ℕ) (j : Fin (M n)) := x n (j.val+1)
  filter_upwards [eventually_kacMainPartition_spec hβ] with n hspec g ε hg z hz Q hQ hf hclose
  obtain ⟨_,_,_,hmon,h0,hend,hstep⟩ := hspec
  let f (u : ℝ) := gaussianRegularProcess u g
  let δ := kacMainTolerance κ n
  let m := gaussianMainGridSize B κ n
  let E (j : Fin (M n)) := gaussianEndpointCellBad (a n j) (b n j) δ ∪
    gaussianGridJetCellBad (a n j) m δ
  let bad := (Finset.univ.filter (fun j : Fin (M n) => g∈E j)).map Fin.valEmbedding
  have hb : bad.card=gaussianMainPartitionBadCount B β κ n (g) := by
    unfold bad
    rw [Finset.card_map]
    unfold gaussianMainPartitionBadCount finiteCandidateCellCount
    congr 1
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rfl
  have hfd : ContDiff ℝ 2 f := by
    apply contDiff_iff_contDiffAt.mpr
    intro u
    exact (gaussianRegularProcess_analytic g u (mem_univ u)).contDiffAt
  have hder (j : Fin (M n)) (t : ℝ) (ht : t ∈ Icc (a n j) (a n j+1)) :
      |deriv f t| ≤ B*Real.log ((n:ℝ)+1) ∧ |deriv (deriv f) t| ≤ B*Real.log ((n:ℝ)+1) := by
    have hv := (mem_iInter.mp hg.2 j).2
    exact ⟨le_of_not_gt (fun h => hv ⟨t,ht,Or.inl h⟩),le_of_not_gt (fun h => hv ⟨t,ht,Or.inr h⟩)⟩
  have hgood (i : ℕ) (hi : i < M n) (hb : i∉bad) :
      δ < |f (x n i)| ∧ δ < |f (x n (i+1))| ∧
        ∀ t∈Icc (x n i) (x n (i+1)), |f t| ≤ δ → δ ≤ |deriv f t| := by
    let j : Fin (M n) := ⟨i,hi⟩
    have he : g∉E j := fun h => hb (Finset.mem_map.mpr
      ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩)
    refine ⟨lt_of_not_ge (fun h => he (Or.inl ⟨0,?_⟩)),
      lt_of_not_ge (fun h => he (Or.inl ⟨1,?_⟩)),?_⟩
    · simpa only [endpointCandidateSite,Fin.val_zero,if_true] using h
    · simpa [endpointCandidateSite,j,a,b] using h
    · intro t ht hv
      refine le_of_not_gt (fun h => he (Or.inr ?_))
      have ht' : t∈Icc (a n j) (a n j+1) :=
        ⟨ht.1,by linarith only [ht.2,(hstep i).2]⟩
      exact exists_unitGridPoint_small_jet hfd ht'
        (mul_nonneg hB.le (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) n])))
        (gaussianMainGrid_mesh n) (hder j) hv h.le
  have hv : z ∈ Icc (x n 0) (x n (M n)) := by
    change z ∈ Icc (kacMainPartitionPoint β n 0) (kacMainPartitionPoint β n (kacMainPartitionCount β n))
    rw [h0,hend]
    exact hz
  have hδ := kacMainTolerance_pos κ n
  have h := clipped_perturbation (gaussianRegularProcess_continuous g) hQ hmon (M n)
    (gaussianMainCellRootThreshold n) bad hv hδ (gaussianIntervalZeroCount_finite _ _ _)
    (by rw [h0]; exact hf) (by
      rw [h0]
      exact fun t ht => ⟨((hclose t ht).1).trans_lt (half_lt_self hδ),
        ((hclose t ht).2).trans_lt (half_lt_self hδ)⟩)
    hgood (fun i hi => (mem_iInter.mp hg.2 ⟨i,hi⟩).1.le)
    (fun _ _ => gaussianIntervalZeroCount_finite _ _ _)
  rw [h0,hb] at h
  have hh := Nat.cast_le (α:=ℝ) |>.mpr h
  push_cast at hh
  rw [add_assoc] at hh
  exact hh.trans (add_le_add le_rfl hg.1)

end KacChapterSeven
