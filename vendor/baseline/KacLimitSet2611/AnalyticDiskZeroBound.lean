import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.CanonicalDecomposition
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A function with many distinct real zeros in `[0,r]` is small throughout
that interval compared with its supremum on a larger circle. -/

open Filter Metric Set
open scoped Topology

namespace KacLimitSet2611

private theorem analyticAt_dslope_complex {f : ℂ → ℂ} {a z : ℂ}
    (hf : AnalyticAt ℂ f z) : AnalyticAt ℂ (dslope f a) z := by
  by_cases h : z = a
  · subst z
    obtain ⟨p, hp⟩ := hf
    exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩
  · have hsub : AnalyticAt ℂ (fun w : ℂ => w - a) z :=
      analyticAt_id.sub analyticAt_const
    have hc : AnalyticAt ℂ (fun _ : ℂ => f a) z := analyticAt_const
    apply ((hf.sub hc).div hsub (sub_ne_zero.mpr h)).congr
    filter_upwards [eventually_ne_nhds h] with w hw
    rw [dslope_of_ne f hw, slope_def_field]
    rfl

private noncomputable def removeRealDiskZero (R a : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  (((R : ℂ)^2 - (a : ℂ) * z) / (R : ℂ)) * dslope f (a : ℂ) z

private theorem analyticOnNhd_removeRealDiskZero {R a : ℝ} {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) : AnalyticOnNhd ℂ (removeRealDiskZero R a f) U := by
  intro z hz
  have h : AnalyticAt ℂ (fun w : ℂ => (R : ℂ)^2 - (a : ℂ) * w) z :=
    analyticAt_const.sub (analyticAt_const.mul analyticAt_id)
  exact (h.mul analyticAt_const).mul (analyticAt_dslope_complex (hf z hz))

private theorem removeRealDiskZero_apply {R a : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hR : 0 < R) (ha : f (a : ℂ) = 0) (hz : z ≠ (a : ℂ)) :
    removeRealDiskZero R a f z = Complex.canonicalFactor R (a : ℂ) z * f z := by
  have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  rw [removeRealDiskZero, Complex.canonicalFactor_apply, dslope_of_ne f hz,
    slope_def_field, ha, sub_zero, Complex.conj_ofReal]
  field_simp [hR', sub_ne_zero.mpr hz]

private theorem realBlaschkeFactor_bound {r R a t : ℝ} (hr : 0 ≤ r) (hrR : r < R)
    (ha : a ∈ Icc 0 r) (ht : t ∈ Icc 0 r) :
    0 < R^2 - a*t ∧ R * |t-a| / (R^2 - a*t) ≤ r/R := by
  have hR : 0 < R := hr.trans_lt hrR
  have hsq : r*r < R^2 := by nlinarith
  have hrt : r*t ≤ r*r := mul_le_mul_of_nonneg_left ht.2 hr
  have hra : r*a ≤ r*r := mul_le_mul_of_nonneg_left ha.2 hr
  have hat : a*t ≤ r*r := mul_le_mul ha.2 ht.2 ht.1 hr
  have hden : 0 < R^2 - a*t := sub_pos.mpr (hat.trans_lt hsq)
  refine ⟨hden, (div_le_div_iff₀ hden hR).2 ?_⟩
  rw [show R * |t-a| * R = |R^2 * (t-a)| by
    rw [abs_mul, abs_of_nonneg (sq_nonneg R)]
    ring, abs_le]
  constructor
  · have h := add_nonneg (mul_nonneg (sq_nonneg R) (sub_nonneg.mpr ha.2))
      (mul_nonneg ht.1 (sub_nonneg.mpr (hra.trans hsq.le)))
    linarith only [show R^2*(t-a) + r*(R^2-a*t) =
      R^2*(r-a) + t*(R^2-r*a) by ring, h]
  · have h := add_nonneg (mul_nonneg (sq_nonneg R) (sub_nonneg.mpr ht.2))
      (mul_nonneg ha.1 (sub_nonneg.mpr (hrt.trans hsq.le)))
    linarith only [show r*(R^2-a*t) - R^2*(t-a) =
      R^2*(r-t) + a*(R^2-r*t) by ring, h]

private theorem norm_le_removeRealDiskZero {f : ℂ → ℂ} {r R a t : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (ha : a ∈ Icc 0 r) (ht : t ∈ Icc 0 r)
    (hz : f (a : ℂ) = 0) :
    ‖f (t : ℂ)‖ ≤ (r/R) * ‖removeRealDiskZero R a f (t : ℂ)‖ := by
  have hR : 0 < R := hr.trans_lt hrR
  obtain ⟨hden, hfactor⟩ := realBlaschkeFactor_bound hr hrR ha ht
  by_cases h : t = a
  · subst t
    rw [hz, norm_zero]
    positivity
  · have hne : (t : ℂ) ≠ (a : ℂ) := by exact_mod_cast h
    have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    have hdc : (R : ℂ)^2 - (a : ℂ) * (t : ℂ) ≠ 0 := by exact_mod_cast hden.ne'
    have hreconstruct :
        f (t : ℂ) = (↑(R*(t-a)/(R^2-a*t)) : ℂ) * removeRealDiskZero R a f (t : ℂ) := by
      rw [removeRealDiskZero, dslope_of_ne f hne, slope_def_field, hz, sub_zero]
      simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow]
      have cancel (v R d δ : ℂ) (hR : R ≠ 0) (hd : d ≠ 0) (hδ : δ ≠ 0) :
          v = (R*δ/d) * (d/R * (v/δ)) := by
        field_simp
      exact cancel _ _ _ _ hRc hdc (sub_ne_zero.mpr hne)
    rw [hreconstruct, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos hR, abs_of_pos hden]
    exact mul_le_mul_of_nonneg_right hfactor (norm_nonneg _)

theorem analytic_disk_real_zero_list_bound {r R M : ℝ} {f : ℂ → ℂ} {s : List ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hM : ∀ z ∈ sphere (0 : ℂ) R, ‖f z‖ ≤ M) (hs : s.Nodup)
    (hzeros : ∀ a ∈ s, a ∈ Icc 0 r ∧ f (a : ℂ) = 0)
    {t : ℝ} (ht : t ∈ Icc 0 r) : ‖f (t : ℂ)‖ ≤ M * (r/R)^s.length := by
  have hR : 0 < R := hr.trans_lt hrR
  have hmem (a : ℝ) (ha : a ∈ Icc 0 r) : (a : ℂ) ∈ ball (0 : ℂ) R := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha.1]
    exact ha.2.trans_lt hrR
  induction s generalizing f with
  | nil =>
    simp only [List.length_nil, pow_zero, mul_one]
    have hcl : closure (ball (0 : ℂ) R) = closedBall 0 R :=
      closure_ball _ hR.ne'
    have hd : DiffContOnCl ℂ f (ball 0 R) := by
      refine ⟨fun z hz => (hf z (ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt, ?_⟩
      rw [hcl]
      exact hf.continuousOn
    apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd
    · rwa [frontier_ball _ hR.ne']
    · exact subset_closure (hmem t ht)
  | cons a s ih =>
    obtain ⟨ha, hfa⟩ := hzeros a (List.mem_cons_self)
    let g := removeRealDiskZero R a f
    have hg : AnalyticOnNhd ℂ g (closedBall 0 R) := analyticOnNhd_removeRealDiskZero hf
    have hgM : ∀ z ∈ sphere (0 : ℂ) R, ‖g z‖ ≤ M := by
      intro z hz
      have hza : z ≠ (a : ℂ) := by
        rintro rfl
        exact (ne_of_lt (Metric.mem_ball.mp (hmem a ha))) (Metric.mem_sphere.mp hz)
      change ‖removeRealDiskZero R a f z‖ ≤ M
      rw [removeRealDiskZero_apply hR hfa hza, norm_mul,
        Complex.norm_canonicalFactor_eval_circle_eq_one (hmem a ha) hz, one_mul]
      exact hM z hz
    have hgz : ∀ b ∈ s, b ∈ Icc 0 r ∧ g (b : ℂ) = 0 := by
      intro b hb
      obtain ⟨hb', hfb⟩ := hzeros b (List.mem_cons_of_mem _ hb)
      have hba : b ≠ a := fun h => (List.nodup_cons.mp hs).1 (h ▸ hb)
      have hbc : (b : ℂ) ≠ (a : ℂ) := by exact_mod_cast hba
      refine ⟨hb', ?_⟩
      change removeRealDiskZero R a f (b : ℂ) = 0
      rw [removeRealDiskZero_apply hR hfa hbc, hfb, mul_zero]
    calc
      ‖f (t : ℂ)‖ ≤ (r/R) * ‖g (t : ℂ)‖ := norm_le_removeRealDiskZero hr hrR ha ht hfa
      _ ≤ (r/R) * (M * (r/R)^s.length) :=
        mul_le_mul_of_nonneg_left (ih hg hgM (List.nodup_cons.mp hs).2 hgz)
          (div_nonneg hr hR.le)
      _ = M * (r/R)^(a :: s).length := by simp only [List.length_cons, pow_succ]; ring

end KacLimitSet2611
