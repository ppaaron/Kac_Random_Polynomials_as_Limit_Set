import KacChapterSeven.GridCap

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611 KacFiniteMomentLimitSet

theorem grid_tail {m b : Path} {L A B ρ D : ℝ}
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hA : 0 ≤ A) (hb : 0 < B)
    (hr : 0 < ρ) (hd : 0 < D) :
    ∃ δ > 0, ∀ᶠ n : ℕ in atTop, ∀ (S : Finset RowIndex) (y : ℝ),
      RowGrid n (gridCap ρ n) S y → (S.card:ℝ)*Real.log (Real.log n) ≤ δ*Real.log n →
      ∀ (σ : Bool → ℝ), (∀ i, |σ i| = 1) → ∀ a c : Path, RowOffsets m b a c B n →
      (tableLaw m).real {w | w ∉ localFailure L A n m b ∧
        ρ*Real.log n ≤ ∑ s ∈ S, (gridRoots m b a σ n y s w:ℝ)} ≤
        Real.exp (-(D*Real.log n)) := by
  let Λ := 64*(D+1)/ρ
  have hΛ : 0 < Λ := by unfold Λ; positivity
  have hgap : D < Λ*(ρ/32)/2 := by unfold Λ; field_simp; nlinarith
  let Q := (1-Real.exp (-(Λ/2)))⁻¹
  have hQ : 1 ≤ Q := by
    apply (one_le_inv₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hΛ])))).mpr
    linarith only [Real.exp_pos (-(Λ/2))]
  obtain ⟨K,hK,he⟩ := exists_sublinear_threshold_entropy_budget hΛ hQ hgap
  obtain ⟨d,hd',ht⟩ := layer_threshold hp hL hΛ hb (by positivity : (0:ℝ)<ρ/8) A
  refine ⟨min K (min (ρ/(8*d)) (ρ/4)),by positivity,?_⟩
  filter_upwards [ht,log_depth_bound hd' hr] with n hn hn'
  intro S y hg hsize σ hσ a c ho
  obtain ⟨H,hH,hT⟩ := hn
  have h₀ := zero_le_one.trans (row_depth hT.degree).1
  letI := table_probability (all_scales hp (by linarith))
  obtain ⟨hk,hcard,hbase⟩ := grid_card_cap hd' h₀ hn'.2.1 hH hsize
  obtain ⟨hc₁,hc₂,hc₃⟩ := ceil_linear_cap_bounds hn'.1
  have hh : H ≤ gridCap ρ n := Nat.cast_le.mp (hH.trans (hn'.2.2.trans hc₁))
  have hc : ρ/8*Real.log n ≤ (gridCap ρ n:ℝ) := by rw [div_mul_eq_mul_div]; exact hc₁
  have hbound := grid_excess hσ hp hL hA hΛ hT ho hg hc hh
  have hu := he (Real.log n) ((gridCap ρ n/2:ℕ):ℝ) S.card h₀ hk
    (by rw [div_mul_eq_mul_div]; exact hc₃)
  apply le_trans _ (hbound.trans hu)
  refine measureReal_mono ?_
  rintro w ⟨hw,hz⟩
  have h' := count_sum_forces_half_count_excess S
    (fun s => gridRoots m b a σ n y s w) (fun _ => H) hc₂ hbase hcard hz
  exact ⟨hw,by simpa [gridCap,Nat.mul_comm] using h'⟩

end KacChapterSeven
