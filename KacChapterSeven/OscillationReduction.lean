import KacChapterSeven.ShrinkingStrips
import KacChapterSeven.InwardReduction

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem interval_count_split (K n : ℕ) (ξ : Path) :
    (realRootCount (kacPolynomial ξ n) (interiorInterval K) : ℝ) ≤
      (realRootCount (kacPolynomial ξ n) (Icc (-1) 1) : ℝ) ∧
    (realRootCount (kacPolynomial ξ n) (Icc (-1) 1) : ℝ) ≤
      realRootCount (kacPolynomial ξ n) (interiorInterval K) +
        stripCount (signedKacCoefficients 1 ξ) n (stripWidth K 20) +
        stripCount (signedKacCoefficients (-1) ξ) n (stripWidth K 20) := by
  have hs : Icc (-1:ℝ) 1 ⊆ interiorInterval K ∪ Icc (interiorRadius K) 1 ∪
      Icc (-1) (-interiorRadius K) := by
    intro x hx
    rcases le_total x (-interiorRadius K) with h|h
    · exact Or.inr ⟨hx.1,h⟩
    · left
      rcases le_total x (interiorRadius K) with t|t
      · exact Or.inl ⟨h,t⟩
      · exact Or.inr ⟨t,hx.2⟩
  have ht := (realRootCount_mono (kacPolynomial ξ n) hs).trans
    ((realRootCount_union_le _ _ _).trans (Nat.add_le_add_right (realRootCount_union_le _ _ _) _))
  rw [realRootCount_endpoint_reflect] at ht
  have hu := interior_le_one K
  constructor
  · exact Nat.cast_le.mpr (realRootCount_mono _ (fun x hx =>
      ⟨(neg_le_neg hu).trans hx.1,hx.2.trans hu⟩))
  · rw [show signedKacCoefficients 1 ξ = ξ by ext j; simp [signedKacCoefficients],
      stripCount,stripCount,← Nat.cast_add,← Nat.cast_add]
    exact Nat.cast_le.mpr ht

theorem ratio_change {A B t u ε : ℝ} (he : 0 < ε) (ht : 0 < t) (hu : t ≤ u)
    (hd : u ≤ t + Real.log 2) (ht' : 6 * Real.log 2 / ε ≤ t)
    (h : |A-B| ≤ ε/2*t) (hb : B/t ∈ Icc (0:ℝ) 3) :
    |A/u - B/t| ≤ ε := by
  have hup := ht.trans_le hu
  have hi : A/u - B/t = ((A-B) - (B/t)*(u-t))/u := by field_simp; ring
  rw [hi,abs_div,abs_of_pos hup,div_le_iff₀ hup]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hb.1,abs_of_nonneg (sub_nonneg.mpr hu)]
  have hc := mul_le_mul hb.2 (show u-t ≤ Real.log 2 by linarith) (sub_nonneg.mpr hu) (by norm_num)
  linarith only [h,hc,(div_le_iff₀ he).mp ht',mul_le_mul_of_nonneg_left hu he.le]

theorem oscillation_from_values {m b : Path} {L : ℝ} (hp : InwardParameters L m b) (hL : 30 ≤ L)
    (hc : InwardChernoff L (inwardLaw m b)) (hf : ValueAtScales (inwardLaw m b) 1)
    (hg : ValueAtScales (inwardLaw m b) (-1)) : DyadicOscillation (inwardLaw m b) := by
  letI := (inward_heavy hp hL).1
  intro ε he
  have he' : 0 < ε / 8 := by positivity
  filter_upwards [strip_small hf he',strip_small hg he',inward_stable_sections hp hL,
    dyadic_upper_ae hL hc zero_lt_one] with ξ hpos hneg hstab hupper
  have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp degree_growth
  filter_upwards [hpos,hneg,degree_growth.eventually hstab,hupper,
    degree_growth.eventually (eventually_ge_atTop 2),
    ht.eventually (eventually_ge_atTop (6 * Real.log 2 / ε))]
    with v hpos hneg hstab hu hK hlarge
  intro n hn hn'
  let K := (2:ℕ)^v
  have hn'' : n ≤ 2*K := by unfold K; rw [pow_succ,mul_comm] at hn'; exact hn'.le
  have h1 : (2:ℝ) ≤ K := by exact_mod_cast hK
  have h2 : (1:ℝ) < K := by linarith
  have hlog := Real.log_pos h2
  have hl := Real.log_le_log (zero_lt_one.trans h2) (Nat.cast_le.mpr hn)
  have hbd := Real.log_le_log ((zero_lt_one.trans h2).trans_le (Nat.cast_le.mpr hn))
    (show (n:ℝ) ≤ K*2 by exact_mod_cast (hn''.trans_eq (Nat.mul_comm 2 K)))
  rw [Real.log_mul (by linarith) (by norm_num)] at hbd
  have hstep : logStep K ≤ 2*Real.log K := by
    have h := Real.log_le_log (show 0 < (K:ℝ)+1 by positivity)
      (show (K:ℝ)+1 ≤ (K:ℝ)^2 by nlinarith)
    rw [Real.log_pow] at h
    simpa only [logStep,Nat.cast_ofNat] using h
  refine ratio_change he hlog hl hbd hlarge ?_
    ⟨normalizedRootCount_nonneg ξ _ K,hu.trans (by linarith [(ceiling_ranges hL).1.2])⟩
  obtain ⟨ha,hb⟩ := interval_count_split K n ξ
  obtain ⟨ha',hb'⟩ := interval_count_split K K ξ
  rw [hstab n hn hn''] at ha' hb'
  have hk : K ≤ 2*K := by omega
  rw [abs_le]
  constructor <;> linarith only [ha,hb,ha',hb',hpos n hn hn'',hneg n hn hn'',
    hpos K le_rfl hk,hneg K le_rfl hk,mul_le_mul_of_nonneg_left hstep he.le]

end KacChapterSeven
