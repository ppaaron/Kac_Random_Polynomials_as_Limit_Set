import KacLimitSet2611.GaussianBlockCountMGF
import KacLimitSet2611.GaussianZeroIntervals

/-! Centered counts and the count on rational fractions of a centered
interval, expressed through equal adjacent intervals. -/
open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace KacLimitSet2611

noncomputable def gaussianCenteredZeroCount (L : ℝ) (ω : ℕ → ℝ) : ℝ :=
  gaussianIntervalZeroCount (-(L/2)) (L/2) ω

theorem measurable_gaussianCenteredZeroCount (L : ℝ) :
    Measurable (gaussianCenteredZeroCount L) :=
  (Measurable.of_discrete : Measurable (fun n : ℕ => (n:ℝ))).comp
    (measurable_gaussianIntervalZeroCount _ _)

theorem gaussianCenteredZeroCount_mono {L M : ℝ} (h : L≤M) (ω : ℕ → ℝ) :
    gaussianCenteredZeroCount L ω≤gaussianCenteredZeroCount M ω := by
  unfold gaussianCenteredZeroCount
  exact_mod_cast gaussianIntervalZeroCount_mono
    (show -(M/2)≤-(L/2) by linarith) (show L/2≤M/2 by linarith) ω

theorem gaussianCenteredZeroCount_mgf_eq {L : ℝ} (hL : 0<L) (s : ℝ) :
    mgf (gaussianCenteredZeroCount L) gaussianCoefficientMeasure s =
      mgf (gaussianZeroCount L) gaussianCoefficientMeasure s := by
  let f (n : ℕ) := Real.exp (s*(n:ℝ))
  have hf : Measurable f := Measurable.of_discrete
  have hmap := gaussianIntervalZeroCount_map_eq_length (show -(L/2)<L/2 by linarith)
  rw [show L/2- -(L/2)=L by ring] at hmap
  unfold mgf
  change (∫ ω, f (gaussianIntervalZeroCount (-(L/2)) (L/2) ω) ∂gaussianCoefficientMeasure) =
    ∫ ω, f (gaussianIntervalZeroCount 0 L ω) ∂gaussianCoefficientMeasure
  rw [←integral_map (measurable_gaussianIntervalZeroCount _ _).aemeasurable hf.aestronglyMeasurable,
    hmap,integral_map (measurable_gaussianIntervalZeroCount _ _).aemeasurable hf.aestronglyMeasurable]

theorem integral_exp_gaussianWeightedCount_translate {ι : Type*} [Fintype ι]
    (a b θ : ι → ℝ) (hab : ∀ i, a i<b i) (c : ℝ) :
    (∫ ω, Real.exp (∑ i, θ i*(gaussianIntervalZeroCount (a i+c) (b i+c) ω:ℝ))
        ∂gaussianCoefficientMeasure) =
      ∫ ω, Real.exp (∑ i, θ i*(gaussianIntervalZeroCount (a i) (b i) ω:ℝ))
        ∂gaussianCoefficientMeasure := by
  let P (ω : ℕ → ℝ) (t : ℝ) := gaussianRegularProcess t ω
  let Q (ω : ℕ → ℝ) (t : ℝ) := gaussianRegularProcess (t+c) ω
  let g (p : ℝ → ℝ) := Real.exp (∑ i, θ i*(pathGridZeroCount (a i) (b i) p:ℝ))
  have hP : Measurable P := measurable_pi_lambda _ measurable_gaussianRegularProcess
  have hQ : Measurable Q := measurable_pi_lambda _ (fun t => measurable_gaussianRegularProcess (t+c))
  have hg : Measurable g := (Finset.measurable_sum _ (fun i _ =>
    ((Measurable.of_discrete : Measurable (fun n : ℕ => (n:ℝ))).comp
      (measurable_pathGridZeroCount _ _)).const_mul (θ i))).exp
  have h₁ := ae_all_iff.mpr (fun i : ι => pathGridZeroCount_eq_gaussianIntervalZeroCount_ae (hab i))
  have h₂ := ae_all_iff.mpr (fun i : ι => pathGridZeroCount_eq_gaussianIntervalZeroCount_ae
    (show a i+c<b i+c by linarith [hab i]))
  calc
    _ = ∫ ω, g (Q ω) ∂gaussianCoefficientMeasure := by
      apply integral_congr_ae
      filter_upwards [h₂] with ω hω
      have he (i : ι) : pathGridZeroCount (a i) (b i) (Q ω) =
          gaussianIntervalZeroCount (a i+c) (b i+c) ω :=
        (pathGridZeroCount_translate _ _ c (P ω)).symm.trans (hω i)
      simp only [g,he]
    _ = ∫ p, g p ∂(gaussianCoefficientMeasure.map Q) :=
      (integral_map hQ.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ p, g p ∂(gaussianCoefficientMeasure.map P) := by
      rw [gaussianRegularProcess_map_translate c]
    _ = ∫ ω, g (P ω) ∂gaussianCoefficientMeasure :=
      integral_map hP.aemeasurable hg.aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [h₁] with ω hω
      simp only [g,P,hω]

theorem gaussianIntervalZeroCount_eq_sum_chain_ae (p : ℕ → ℝ) (hp : Monotone p) (a n : ℕ) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      gaussianIntervalZeroCount (p a) (p (a+n)) ω =
        ∑ i ∈ Finset.range n, gaussianIntervalZeroCount (p (a+i)) (p (a+i+1)) ω := by
  have h := ae_all_iff.mpr (fun i : ℕ => gaussianRegularProcess_ne_zero_ae (p i))
  filter_upwards [h] with ω hω
  induction n with
  | zero => simp [gaussianIntervalZeroCount_self,hω]
  | succ n ih =>
    rw [Finset.sum_range_succ,←ih]
    exact gaussianIntervalZeroCount_add (hp (by omega)) (hp (by omega)) ω (hω (a+n))

theorem sum_fin_ite_between_eq_sum_range {α : Type*} [AddCommMonoid α] {k a n : ℕ}
    (h : a+n≤k) (f : ℕ → α) :
    (∑ b : Fin k, if a≤b.val ∧ b.val<a+n then f b.val else 0) =
      ∑ i ∈ Finset.range n, f (a+i) := by
  rw [←Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i hi => (⟨a+i,by have := Finset.mem_range.mp hi; omega⟩ : Fin k))
  · intro i hi
    have := Finset.mem_range.mp hi
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    omega
  · intro i _ j _ he
    have he' := congrArg Fin.val he
    dsimp only at he'
    omega
  · intro b hb
    simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hb
    refine ⟨b.val-a,Finset.mem_range.mpr (by omega),?_⟩
    apply Fin.ext
    change a+(b.val-a)=b.val
    omega
  · intros
    rfl

noncomputable def centeredPartitionPoint (L : ℝ) (k i : ℕ) : ℝ :=
  (i:ℝ)*(L/k)-L/2

def centeredPartitionCore (m j : ℕ) (b : Fin (2*m)) : Prop :=
  m-j ≤ b.val ∧ b.val < m+j

instance (m j : ℕ) (b : Fin (2*m)) : Decidable (centeredPartitionCore m j b) := by
  unfold centeredPartitionCore
  infer_instance

theorem centeredPartitionPoint_shift (L : ℝ) (k : ℕ) (b : Fin k) :
    centeredPartitionPoint L k b.val = blockGridStart L k b + -(L/2) := rfl

theorem centeredPartitionPoint_succ_shift (L : ℝ) (k : ℕ) (b : Fin k) :
    centeredPartitionPoint L k (b.val+1) = blockGridStart L k b+L/k+ -(L/2) := by
  unfold centeredPartitionPoint blockGridStart
  push_cast
  ring

theorem gaussian_centered_core_ae {L : ℝ} (hL : 0 < L) {m j : ℕ} (hm : 0 < m) (hj : j ≤ m) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      (∑ b : Fin (2*m), if centeredPartitionCore m j b then
        (gaussianIntervalZeroCount (centeredPartitionPoint L (2*m) b.val)
          (centeredPartitionPoint L (2*m) (b.val+1)) ω:ℝ) else 0) =
        gaussianCenteredZeroCount ((j:ℝ)/m*L) ω := by
  let p := centeredPartitionPoint L (2*m)
  have hm₀ : (m:ℝ)≠0 := (Nat.cast_pos.mpr hm).ne'
  have hp : Monotone p := by
    intro i i' hi
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)) _
  have hstart : p (m-j) = -(((j:ℝ)/m*L)/2) := by
    simp only [p,centeredPartitionPoint,Nat.cast_sub hj,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [hm₀]
    ring
  have hend : p (m-j+2*j) = ((j:ℝ)/m*L)/2 := by
    rw [show m-j+2*j=m+j by omega]
    simp only [p,centeredPartitionPoint,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
    field_simp [hm₀]
    ring
  filter_upwards [gaussianIntervalZeroCount_eq_sum_chain_ae p hp (m-j) (2*j)] with ω hω
  have he : m-j+2*j=m+j := by omega
  simp only [centeredPartitionCore,← he]
  change (∑ b : Fin (2*m), if m-j ≤ b.val ∧ b.val < m-j+2*j then
      (gaussianIntervalZeroCount (p b.val) (p (b.val+1)) ω:ℝ) else 0) = _
  rw [sum_fin_ite_between_eq_sum_range (show m-j+2*j≤2*m by omega)
    (fun i => (gaussianIntervalZeroCount (p i) (p (i+1)) ω:ℝ))]
  have hh := congrArg (Nat.cast : ℕ → ℝ) hω
  push_cast at hh
  rw [← hh,hstart,hend]
  rfl

theorem gaussian_centered_whole_ae {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 0 < m) :
    ∀ᵐ ω ∂gaussianCoefficientMeasure,
      (∑ b : Fin (2*m), (gaussianIntervalZeroCount (centeredPartitionPoint L (2*m) b.val)
        (centeredPartitionPoint L (2*m) (b.val+1)) ω:ℝ)) =
        gaussianCenteredZeroCount L ω := by
  have hm₀ : (m:ℝ)≠0 := (Nat.cast_pos.mpr hm).ne'
  filter_upwards [gaussian_centered_core_ae hL hm le_rfl] with ω hω
  simp only [div_self hm₀,one_mul] at hω
  rw [←hω]
  apply Finset.sum_congr rfl
  intro b _
  rw [if_pos]
  simp only [centeredPartitionCore,Nat.sub_self,Nat.zero_le,true_and]
  exact (show b.val < 2*m from b.isLt).trans_eq (by omega)

end KacLimitSet2611
