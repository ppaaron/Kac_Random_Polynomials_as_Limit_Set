import KacChapterSeven.GapPrefix

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem firstLayer_size (k : ℕ) : (firstLayer (k+1):ℝ) ≤ 2*width k ^ 2 := by
  induction k with
  | zero => norm_num [firstLayer,width]
  | succ k ih =>
    rw [firstLayer]
    unfold width at *
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) k]

def gapHeight (L : ℝ) (k : ℕ) := 4 * width k ^ 2 * Real.exp (gapStart L k / 2)

theorem gapHeight_pos (L : ℝ) (k : ℕ) : 0 < gapHeight L k := by
  have := width_pos k
  unfold gapHeight
  positivity

theorem gapVar_size {m b : Path} {L : ℝ} (hp : InwardParameters L m b)
    (hL : 30 ≤ L) (k : ℕ) :
    ∀ᵐ z ∂markSpaceLaw m, |gapVar m b k z| ≤ |z.1| + gapHeight L k := by
  have hm := all_scales hp (by linarith)
  letI := marks_prob hm
  have hv : MeasurePreserving Prod.snd (markSpaceLaw m) (marks m) :=
    measurePreserving_snd (ν := marks m)
  filter_upwards [hv.quasiMeasurePreserving.ae (mark_support hm)] with z hz
  have hd := sd_large hm b (k+1)
  let D := sd m b (k+1)
  have hd' : 0 < D := zero_lt_one.trans_le hd
  let E := Real.exp (gapStart L k/2)
  have hu : |∑ i ∈ Finset.range (firstLayer (k+1)), Z b i z.2| ≤ gapHeight L k * D := by
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    calc
      _ ≤ ∑ _i ∈ Finset.range (firstLayer (k+1)), D * E * 2 := by
        apply Finset.sum_le_sum
        intro i hi
        have hh : |(z.2 i).2| ≤ 2 := abs_le.mpr ⟨by linarith [(hz i).2.1],(hz i).2.2⟩
        rcases (hz i).1 with h|h
        · simp only [Z,marked,h,mul_zero,zero_mul,abs_zero]
          unfold E; positivity
        · simp only [Z,marked,h,mul_one,abs_mul]
          exact mul_le_mul (prefix_size hp hL k (Finset.mem_range.mp hi)) hh (abs_nonneg _)
            (mul_nonneg hd'.le (Real.exp_pos _).le)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        apply le_trans (mul_le_mul_of_nonneg_right (firstLayer_size k)
          (by unfold E; positivity : 0 ≤ D*E*2))
        unfold gapHeight E
        exact le_of_eq (by ring)
  rw [gapVar,abs_div,abs_of_pos hd',div_le_iff₀ hd',clusterPrefix,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hd) hu)

theorem cube_of_split {x y H : ℝ} (hH : 0 ≤ H) (h : |x| ≤ |y|+H) :
    |x|^3 ≤ 2*H*x^2 + 8*|y|^3 := by
  rcases le_total |x| (2*H) with ha|ha
  · rw [pow_succ',sq_abs]
    exact (mul_le_mul_of_nonneg_right ha (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hb : |x| ≤ 2*|y| := by linarith
    have he := pow_le_pow_left₀ (abs_nonneg _) hb 3
    rw [mul_pow] at he
    norm_num at he
    exact he.trans (le_add_of_nonneg_left (by positivity))

end KacChapterSeven
