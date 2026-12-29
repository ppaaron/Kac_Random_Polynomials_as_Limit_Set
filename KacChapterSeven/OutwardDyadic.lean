import KacChapterSeven.OutwardSelections

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def slope := normalizer / 16
theorem slope_pos : 0 < slope := div_pos normalizer_pos (by norm_num)

def startLength (k : ℕ) := ⌈scale k ^ 6⌉₊
def truncOffset (k : ℕ) (x : ℝ) := trim (scale k) (x+shift) - truncMean k

theorem truncOffset_props (k : ℕ) : Measurable (truncOffset k) ∧
    (∀ x, |truncOffset k x| ≤ 2 * scale k) ∧ (∫ x, truncOffset k x ∂outwardLaw) = 0 := by
  letI := outwardY_probability
  letI := outward_heavy.1
  have ha := zero_lt_one.trans_le (scale_one_le k)
  have hm := trim_meas (scale k)
  have hb (x) := trim_bound ha.le x
  have hi : Integrable (trim (scale k)) outwardY :=
    Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb)
  have hmean : |truncMean k| ≤ scale k := by
    have he := integral_mono hi.norm (integrable_const (μ := outwardY) (scale k)) hb
    exact (norm_integral_le_integral_norm (μ := outwardY) (trim (scale k))).trans (by simpa using he)
  have hm' : Measurable (fun x => trim (scale k) (x+shift)) := hm.comp (measurable_id.add_const _)
  refine ⟨hm'.sub_const _,fun x => ?_,?_⟩
  · unfold truncOffset
    linarith only [abs_sub (trim (scale k) (x+shift)) (truncMean k),hb (x+shift),hmean]
  · have hi' : Integrable (fun x => trim (scale k) (x+shift)) outwardLaw :=
      Integrable.of_bound hm'.aestronglyMeasurable _ (ae_of_all _ fun _ => hb _)
    unfold truncOffset
    rw [integral_sub hi' (integrable_const _),integral_const,probReal_univ,one_smul]
    change (∫ x, trim (scale k) (x + shift) ∂outwardY.map (fun y => y-shift)) - _ = 0
    rw [integral_map (by fun_prop) hm'.aestronglyMeasurable]
    simp only [sub_add_cancel,truncMean,sub_self]

theorem centered_crossing {f : ℝ → ℝ} (hf : Measurable f) {u t : ℝ}
    (hb : ∀ x, |f x| ≤ u) (h0 : (∫ x, f x ∂outwardLaw) = 0)
    (m : ℕ) (ht : 0 < t) :
    outP.real (signEvent (fun i x => f (x i)) m t 1) ≤ m * u^2 / t^2 := by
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
  rw [le_div_iff₀ (by positivity)]
  apply (signed_prefix_energy hm hi h2 hz ht.le (by norm_num : |(1:ℝ)| = 1) m).trans
  exact (Finset.sum_le_sum (s := Finset.range m) fun i _ => hv i).trans (by simp)

def dyadicCrossing (k s : ℕ) :=
  let N := 2 ^ s * startLength k
  signEvent (fun i (x : Path) => truncOffset k (x i)) (2*N) (N * slope / scale k) 1

theorem startLength_ge (k : ℕ) : scale k ^ 6 ≤ (startLength k:ℝ) := Nat.le_ceil _
theorem startLength_pos (k : ℕ) : 0 < (startLength k:ℝ) :=
  (pow_pos (zero_lt_one.trans_le (scale_one_le k)) _).trans_le (startLength_ge _)

theorem crossing_budget (k s : ℕ) : outP.real (dyadicCrossing k s) ≤
    8 / slope^2 * (1/4)^k * (1/2)^s := by
  have ha := zero_lt_one.trans_le (scale_one_le k)
  have hc := slope_pos
  have hj := startLength_pos k
  have hn : 0 < ((2^s * startLength k : ℕ):ℝ) := by push_cast; positivity
  obtain ⟨hf,hb,hz⟩ := truncOffset_props k
  unfold dyadicCrossing
  apply (centered_crossing hf hb hz _ (by positivity)).trans
  push_cast
  rw [div_pow (1:ℝ) 4,div_pow (1:ℝ) 2,one_pow,one_pow]
  field_simp
  have hu := mul_le_mul_of_nonneg_left (scale_geometric k)
    (show 0 ≤ scale k^4 by positivity)
  have hl : scale k^5 ≤ scale k^6 := pow_le_pow_right₀ (scale_one_le k) (by decide)
  nlinarith only [hu,hl,startLength_ge k]

end KacChapterSeven
