import KacLimitSet2611.PolynomialODEBasics

/-! At a nonzero value or a simple zero, the signs are constant on
each punctured half of a sufficiently small reciprocal chart. -/
open Filter Metric Polynomial Set
open scoped Topology

namespace KacLimitSet2611

private theorem exists_polynomial_sign_crossing_at_zero {q : ℝ[X]}
    (hR : q.IsRoot 0) (hD : 0<q.derivative.eval 0) :
    ∃ ε>0,
      (∀ x∈Ico (-ε) 0, q.eval x<0) ∧ (∀ x∈Ioc 0 ε, 0<q.eval x) := by
  obtain ⟨r,hr,c,hc,hs⟩ := exists_polynomial_restoring_slope hR hD
  refine ⟨r,hr,?_,?_⟩
  · intro x hx
    have hi : x∈Icc ((0:ℝ)-r) (0+r) := by
      simpa only [zero_sub,zero_add] using And.intro hx.1 (hx.2.le.trans hr.le)
    have hN : x≠0 := hx.2.ne
    have h := (mul_pos hc (sq_pos_of_ne_zero hN)).trans_le (by simpa only [sub_zero] using hs x hi)
    rcases mul_pos_iff.mp h with h | h
    · exact False.elim (hx.2.not_gt h.1)
    · exact h.2
  · intro x hx
    have hi : x∈Icc ((0:ℝ)-r) (0+r) := by
      simpa only [zero_sub,zero_add] using And.intro ((neg_nonpos.mpr hr.le).trans hx.1.le) hx.2
    have hN : x≠0 := hx.1.ne'
    have h := (mul_pos hc (sq_pos_of_ne_zero hN)).trans_le (by simpa only [sub_zero] using hs x hi)
    rcases mul_pos_iff.mp h with h | h
    · exact h.2
    · exact False.elim (h.1.not_gt hx.1)

theorem exists_polynomial_nonnegative_side_flags {q : ℝ[X]}
    (h : q.eval 0≠0 ∨ q.derivative.eval 0≠0) :
    ∃ ε>0, ∃ left right : Bool,
      (∀ x∈Ico (-ε) 0, 0≤q.eval x ↔ left=true) ∧
      (∀ x∈Ioc 0 ε, 0≤q.eval x ↔ right=true) ∧
      (0≤q.eval 0 → left=true ∨ right=true) := by
  by_cases h₀ : q.eval 0=0
  · have hD := h.resolve_left (not_ne_iff.mpr h₀)
    have hR : q.IsRoot 0 := h₀
    rcases lt_or_gt_of_ne hD with hD | hD
    · have hN₀ : (-q).IsRoot 0 := by
        change (-q).eval 0=0
        rw [eval_neg,h₀,neg_zero]
      have hN : 0<(-q).derivative.eval 0 := by rwa [derivative_neg,eval_neg,neg_pos]
      obtain ⟨ε,hε,hL,hR⟩ := exists_polynomial_sign_crossing_at_zero hN₀ hN
      refine ⟨ε,hε,true,false,?_,?_,fun _ => Or.inl rfl⟩
      · intro x hx
        have hn := hL x hx
        rw [eval_neg,neg_neg_iff_pos] at hn
        simp [hn.le]
      · intro x hx
        have hn := hR x hx
        rw [eval_neg,neg_pos] at hn
        simp [not_le.mpr hn]
    · obtain ⟨ε,hε,hL,hR⟩ := exists_polynomial_sign_crossing_at_zero hR hD
      exact ⟨ε,hε,false,true,fun x hx => by simp [not_le.mpr (hL x hx)],
        fun x hx => by simp [(hR x hx).le],fun _ => Or.inr rfl⟩
  · rcases lt_or_gt_of_ne h₀ with hN | hP
    · have hn : ∀ᶠ x in 𝓝 (0:ℝ),q.eval x<0 :=
        q.continuous.continuousAt.eventually (eventually_lt_nhds hN)
      obtain ⟨d,hd,hB⟩ := Metric.mem_nhds_iff.mp hn
      have hLocal (x : ℝ) (hx : |x|≤d/2) : q.eval x<0 := hB (by
        rw [mem_ball,Real.dist_eq,sub_zero]
        exact hx.trans_lt (by linarith))
      refine ⟨d/2,half_pos hd,false,false,?_,?_,fun hz => False.elim (hN.not_ge hz)⟩
      · intro x hx
        have hX : |x|≤d/2 := abs_le.mpr ⟨hx.1,hx.2.le.trans (half_pos hd).le⟩
        simp [not_le.mpr (hLocal x hX)]
      · intro x hx
        have hX : |x|≤d/2 := abs_le.mpr ⟨(neg_nonpos.mpr (half_pos hd).le).trans hx.1.le,hx.2⟩
        simp [not_le.mpr (hLocal x hX)]
    · have hn : ∀ᶠ x in 𝓝 (0:ℝ),0<q.eval x :=
        q.continuous.continuousAt.eventually (eventually_gt_nhds hP)
      obtain ⟨d,hd,hB⟩ := Metric.mem_nhds_iff.mp hn
      have hLocal (x : ℝ) (hx : |x|≤d/2) : 0<q.eval x := hB (by
        rw [mem_ball,Real.dist_eq,sub_zero]
        exact hx.trans_lt (by linarith))
      refine ⟨d/2,half_pos hd,true,true,?_,?_,fun _ => Or.inl rfl⟩
      · intro x hx
        have hX : |x|≤d/2 := abs_le.mpr ⟨hx.1,hx.2.le.trans (half_pos hd).le⟩
        simp [(hLocal x hX).le]
      · intro x hx
        have hX : |x|≤d/2 := abs_le.mpr ⟨(neg_nonpos.mpr (half_pos hd).le).trans hx.1.le,hx.2⟩
        simp [(hLocal x hX).le]

end KacLimitSet2611
