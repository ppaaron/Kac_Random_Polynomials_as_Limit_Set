import KacChapterSeven.SpikeApproximation
import KacChapterSeven.OutwardReduction
import KacChapterSeven.MaximalBlock

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def quiet (m : ℕ) (t : ℝ) : Set Path :=
  {x | ∀ σ : ℝ, |σ| = 1 → ∀ j ≤ m, |∑ i ∈ Finset.range j, σ^i * x i| ≤ 2*t}

def debris (f : ℝ → ℝ) (m : ℕ) (x : Path) := ∑ i ∈ Finset.range m, |x i - f (x i)|

theorem quiet_cover (f : ℝ → ℝ) (m : ℕ) (t : ℝ) :
    (quiet m t)ᶜ ⊆
      {x | t ≤ debris f m x} ∪ (signEvent (fun i x => f (x i)) m t 1 ∪
        signEvent (fun i x => f (x i)) m t (-1)) := by
  intro x hx
  by_contra h
  apply hx
  intro σ hσ j hj
  have hd : debris f m x < t := lt_of_not_ge fun hh => h (Or.inl hh)
  have he : |∑ i ∈ Finset.range j, σ^i * f (x i)| < t := by
    apply lt_of_not_ge
    intro h'
    apply h
    right
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hσ with rfl|rfl
    · exact Or.inl ⟨j,hj,h'⟩
    · exact Or.inr ⟨j,hj,h'⟩
  have hh : |(∑ i ∈ Finset.range j, σ^i * x i) - (∑ i ∈ Finset.range j, σ^i * f (x i))| ≤
      debris f m x := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simp_rw [← mul_sub,abs_mul,abs_pow,hσ,one_pow,one_mul]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun i _ _ => abs_nonneg _
  linarith only [hd,he,(abs_sub_abs_le_abs_sub _ _).trans hh]

theorem out_eval (i : ℕ) : MeasurePreserving (fun x : Path => x i) outP outwardLaw := by
  letI := outward_heavy.1
  exact measurePreserving_eval_infinitePi (fun _ => outwardLaw) i

theorem debris_tail {f : ℝ → ℝ} (hf : Measurable f) {u t : ℝ}
    (hb : ∀ x, |f x| ≤ u) (m : ℕ) (ht : 0 < t)
    (he : m * (∫ x, |x-f x| ∂outwardLaw) ≤ t/8) :
    outP.real {x | t ≤ debris f m x} ≤ 1/8 := by
  letI := outward_heavy.1
  letI := outP_probability
  have hi : Integrable f outwardLaw := Integrable.of_bound hf.aestronglyMeasurable u (ae_of_all _ hb)
  have hi' : Integrable (fun x => |x-f x|) outwardLaw := (outward_heavy.2.2.1.sub hi).abs
  have h (i : ℕ) : Integrable (fun x : Path => |x i - f (x i)|) outP :=
    ((out_eval i).integrable_comp hi'.1).mpr hi'
  have h' (i : ℕ) : (∫ x : Path, |x i - f (x i)| ∂outP) = ∫ x, |x - f x| ∂outwardLaw :=
    (out_eval i).hasLaw.integral_comp hi'.1
  have hsum : (∫ x, debris f m x ∂outP) ≤ t/8 := by
    unfold debris
    rw [integral_finset_sum _ (fun i _ => h i)]
    simpa [h'] using he
  have hm : MeasurableSet {x | t ≤ debris f m x} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun i _ =>
      ((measurable_pi_apply i).sub (hf.comp (measurable_pi_apply i))).abs)
  apply le_of_mul_le_mul_right _ ht
  rw [← smul_eq_mul,← integral_indicator_const _ hm,one_div,inv_mul_eq_div]
  refine le_trans ?_ hsum
  apply integral_mono ((integrable_const _).indicator hm) (integrable_finset_sum _ fun i _ => h i)
  intro x
  by_cases hh : t ≤ debris f m x
  · rw [indicator_of_mem (show x ∈ {x | t ≤ debris f m x} from hh)]
    exact hh
  · rw [indicator_of_notMem (show x ∉ {x | t ≤ debris f m x} from hh)]
    exact Finset.sum_nonneg fun i _ => abs_nonneg _

theorem centered_tail {f : ℝ → ℝ} (hf : Measurable f) {u t σ : ℝ}
    (hb : ∀ x, |f x| ≤ u) (h0 : (∫ x, f x ∂outwardLaw) = 0)
    (m : ℕ) (ht : 0 < t) (he : m*u^2 ≤ t^2/8) (hs : |σ| = 1) :
    outP.real (signEvent (fun i x => f (x i)) m t σ) ≤ 1/8 := by
  letI := outward_heavy.1
  letI := outP_probability
  let X (i : ℕ) (x : Path) := f (x i)
  have hm (i : ℕ) : Measurable (X i) := hf.comp (measurable_pi_apply _)
  have hi : iIndepFun X outP := iIndepFun_infinitePi (P := fun _ : ℕ => outwardLaw)
    (X := fun _ => f) (fun _ => hf)
  have h2 (i : ℕ) : MemLp (X i) 2 outP :=
    MemLp.of_bound (hm i).aestronglyMeasurable u (ae_of_all _ fun _ => hb _)
  have hz (i : ℕ) : (∫ x, X i x ∂outP) = 0 :=
    ((out_eval i).hasLaw.integral_comp hf.aestronglyMeasurable).trans h0
  have hv (i : ℕ) : (∫ x, X i x ^ 2 ∂outP) ≤ u^2 := by
    have hh := integral_mono (h2 i).integrable_sq (integrable_const (u^2)) (fun x => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb (x i)) 2)
    simpa using hh
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ht)
  apply (signed_prefix_energy hm hi h2 hz ht.le hs m).trans
  exact (Finset.sum_le_sum (s := Finset.range m) fun i _ => hv i).trans (by simpa [div_eq_mul_inv,mul_comm] using he)

end KacChapterSeven
