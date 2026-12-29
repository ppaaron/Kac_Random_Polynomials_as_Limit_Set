import KacChapterSeven.Laws

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

theorem first_strict : StrictMono firstLayer := by
  apply strictMono_nat_of_lt_succ
  intro k
  rw [firstLayer]
  omega

def clusterIndex (i : ℕ) : ℕ := Nat.findGreatest (fun k => firstLayer k ≤ i) i

theorem cluster_bounds (i : ℕ) :
    firstLayer (clusterIndex i) ≤ i ∧ i < firstLayer (clusterIndex i + 1) := by
  constructor
  · exact Nat.findGreatest_spec (P := fun k => firstLayer k ≤ i)
      (Nat.zero_le i) (show firstLayer 0 ≤ i by simp [firstLayer])
  · by_contra! he
    exact (Nat.not_succ_le_self (clusterIndex i)) (Nat.le_findGreatest
      (P := fun k => firstLayer k ≤ i) ((first_strict.id_le _).trans he) he)

theorem cluster_index_eq (k j : ℕ) (hj : j ≤ k+1) :
    clusterIndex (firstLayer k+j) = k := by
  apply Nat.findGreatest_eq_iff.mpr
  refine ⟨(first_strict.id_le k).trans (Nat.le_add_right _ _), fun _ => Nat.le_add_right _ _, ?_⟩
  intro n hn _ he
  have h := (first_strict.monotone (Nat.succ_le_of_lt hn)).trans he
  rw [firstLayer] at h
  omega

def firstScale (L : ℝ) : ℕ → ℝ
  | 0 => Real.exp 4.1
  | k+1 => firstScale L k * Real.exp (4.1 * ((k:ℝ)+1)) * Real.exp (4 * L * ((k:ℝ)+1))

def markScale (L : ℝ) (i : ℕ) : ℝ :=
  firstScale L (clusterIndex i) * Real.exp (4.1 * ((i-firstLayer (clusterIndex i) : ℕ) : ℝ))

theorem markScale_eq (L : ℝ) (k j : ℕ) (hj : j ≤ k+1) :
    markScale L (firstLayer k+j) = firstScale L k * Real.exp (4.1 * j) := by
  simp [markScale,cluster_index_eq k j hj]

theorem markScale_first (L : ℝ) (k : ℕ) : markScale L (firstLayer k) = firstScale L k := by
  simpa using markScale_eq L k 0 (Nat.zero_le _)

theorem prefixSD_congr {m b b' : ℕ → ℝ} {r : ℕ} (he : ∀ i < r, b i = b' i) :
    prefixSD m b r = prefixSD m b' r := by
  unfold prefixSD
  congr 1
  apply variance_congr
  filter_upwards with w
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp only [markTerm, he i (Finset.mem_range.mp hi)]

def amplitudeRule (L : ℝ) (m : ℕ → ℝ) (i : ℕ) (prev : ℕ → ℝ) : ℝ :=
  let k := clusterIndex i
  let r := firstLayer k
  if i = r + (k+1) then
    -(m i) * ∑ j ∈ Finset.Ico r i, prev j / m j
  else
    (-Real.exp L)^(i-r) * Real.exp L * prefixSD m prev r * Real.sqrt (m r)

def amplitudes (L : ℝ) (m : ℕ → ℝ) : ℕ → ℝ :=
  Nat.strongRec (motive := fun _ => ℝ)
    (fun i prev => amplitudeRule L m i (fun j => if h : j < i then prev j h else 0))

theorem amplitude_eq (L : ℝ) (m : ℕ → ℝ) (i : ℕ) :
    amplitudes L m i = amplitudeRule L m i (amplitudes L m) := by
  conv_lhs => unfold amplitudes; rw [Nat.strongRec_eq]
  let prev := fun j => if j < i then amplitudes L m j else 0
  change amplitudeRule L m i prev = _
  have he (j : ℕ) (hj : j < i) : prev j = amplitudes L m j := if_pos hj
  unfold amplitudeRule
  dsimp only
  split
  · congr 1
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (Finset.mem_Ico.mp hj).2]
  · rw [prefixSD_congr (m := m) (b' := amplitudes L m) (b := prev)
      (fun j hj => he j (hj.trans_le (cluster_bounds i).1))]

theorem inward_parameters_exist (L : ℝ) : ∃ m b, InwardParameters L m b := by
  let m := markScale L
  let b := amplitudes L m
  refine ⟨m,b, ?_,fun k => ?_⟩
  · exact (markScale_first L 0).trans (by rw [firstScale])
  dsimp only
  refine ⟨fun j hj => ?_,?_,fun j hj => ?_,?_⟩
  · unfold m
    rw [markScale_eq L k j hj,markScale_first]
  · unfold m
    rw [← firstLayer,markScale_first,firstScale,markScale_eq L k (k+1) le_rfl]
    push_cast
    rfl
  · have hne : firstLayer k + j ≠ firstLayer k + (k+1) := by omega
    rw [show b (firstLayer k+j) = amplitudeRule L m (firstLayer k+j) b from amplitude_eq _ _ _]
    simp only [amplitudeRule, cluster_index_eq k j hj.le, if_neg hne, Nat.add_sub_cancel_left]
  · rw [show b (firstLayer k+(k+1)) = amplitudeRule L m (firstLayer k+(k+1)) b from amplitude_eq _ _ _]
    simp only [amplitudeRule, cluster_index_eq k (k+1) le_rfl, if_pos]

end KacChapterSeven
