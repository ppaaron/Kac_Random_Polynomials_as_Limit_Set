import Mathlib

/-! Geometry of the rescaled simultaneous sign-change regions. -/

open MeasureTheory Set Matrix
open scoped BigOperators ENNReal

namespace KacLimitSet2611

theorem normalized_sign_change_iff (z y : ℝ) :
    z * (z+y) < 0 ↔ z ∈ Ioo (min 0 (-y)) (max 0 (-y)) := by
  rw [mem_Ioo, mul_neg_iff]
  rcases le_total 0 (-y) with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor
    · rintro (⟨hz, hy⟩ | ⟨hz, hy⟩) <;> constructor <;> linarith
    · rintro ⟨hz, hy⟩
      exact Or.inl ⟨hz, by linarith⟩
  · rw [min_eq_right h, max_eq_left h]
    constructor
    · rintro (⟨hz, hy⟩ | ⟨hz, hy⟩) <;> constructor <;> linarith
    · rintro ⟨hz, hy⟩
      exact Or.inr ⟨hy, by linarith⟩

theorem volume_normalized_sign_change_box {ι : Type*} [Fintype ι] (y : ι → ℝ) :
    (volume : Measure (ι → ℝ)) {z | ∀ i, z i * (z i+y i) < 0} =
      ∏ i, ENNReal.ofReal |y i| := by
  have hset : {z : ι → ℝ | ∀ i, z i * (z i+y i) < 0} =
      univ.pi (fun i => Ioo (min 0 (-y i)) (max 0 (-y i))) := by
    ext z
    simp only [mem_setOf_eq, mem_univ_pi, normalized_sign_change_iff]
  rw [hset, volume_pi, Measure.pi_pi]
  apply Finset.prod_congr rfl
  intro i _
  rw [Real.volume_Ioo]
  congr 1
  rcases le_total 0 (-y i) with h | h
  · rw [min_eq_left h, max_eq_right h, sub_zero, abs_of_nonpos (by linarith)]
  · rw [min_eq_right h, max_eq_left h, zero_sub, neg_neg, abs_of_nonneg (by linarith)]

private theorem measurableSet_sign_change_box {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    MeasurableSet {p : (ι → ℝ) × (ι → ℝ) | ∀ i, p.1 i * (p.1 i+h i*p.2 i) < 0} := by
  have he : {p : (ι → ℝ) × (ι → ℝ) | ∀ i, p.1 i * (p.1 i+h i*p.2 i) < 0} =
    ⋂ i : ι, {p : (ι → ℝ) × (ι → ℝ) | p.1 i * (p.1 i+h i*p.2 i) < 0} := by
    ext p
    simp
  rw [he]
  exact MeasurableSet.iInter fun _ => measurableSet_lt (by fun_prop) measurable_const

theorem lintegral_normalized_sign_change_box {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p in {p : (ι → ℝ) × (ι → ℝ) | ∀ i, p.1 i * (p.1 i+p.2 i) < 0},
        g p.2 ∂(volume.prod volume)) =
      ∫⁻ y, g y * (∏ i, ENNReal.ofReal |y i|) ∂volume := by
  let D := {p : (ι → ℝ) × (ι → ℝ) | ∀ i, p.1 i * (p.1 i+p.2 i) < 0}
  have hD : MeasurableSet D := by
    simpa only [one_mul] using measurableSet_sign_change_box (fun _ : ι => (1 : ℝ))
  change (∫⁻ p in D, g p.2 ∂(volume.prod volume)) = _
  have hm : Measurable (D.indicator (fun p => g p.2)) := (hg.comp measurable_snd).indicator hD
  rw [← lintegral_indicator hD, lintegral_prod_symm' _ hm]
  apply lintegral_congr
  intro y
  let S := {z : ι → ℝ | ∀ i, z i * (z i+y i) < 0}
  have hS : MeasurableSet S := by
    change MeasurableSet ((fun z => (z,y)) ⁻¹' D)
    exact (measurable_id.prodMk measurable_const) hD
  have hsec : (fun z => D.indicator (fun p => g p.2) (z,y)) = S.indicator (fun _ => g y) := by
    funext z
    by_cases hz : z ∈ S
    · exact (indicator_of_mem (show (z,y) ∈ D from hz) (fun p => g p.2)).trans
        (indicator_of_mem hz (fun _ => g y)).symm
    · exact (indicator_of_notMem (show (z,y) ∉ D from hz) (fun p => g p.2)).trans
        (indicator_of_notMem hz (fun _ => g y)).symm
  rw [hsec, lintegral_indicator_const hS, volume_normalized_sign_change_box y]

theorem lintegral_rescaled_sign_change_box {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : ι → ℝ) (hh : ∀ i, 0 < h i) {g : (ι → ℝ) × (ι → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ p in {p : (ι → ℝ) × (ι → ℝ) | ∀ i, p.1 i * (p.1 i+p.2 i) < 0},
        g ((fun i => h i * p.1 i), p.2) ∂(volume.prod volume)) =
      ENNReal.ofReal ((∏ i, h i)⁻¹) *
        (∫⁻ p in {p : (ι → ℝ) × (ι → ℝ) | ∀ i, p.1 i * (p.1 i+h i*p.2 i) < 0},
          g p ∂(volume.prod volume)) := by
  let D := {p : (ι → ℝ) × (ι → ℝ) | ∀ i, p.1 i * (p.1 i+h i*p.2 i) < 0}
  let D₁ := {p : (ι → ℝ) × (ι → ℝ) | ∀ i, p.1 i * (p.1 i+p.2 i) < 0}
  have hD : MeasurableSet D := measurableSet_sign_change_box h
  have hD₁ : MeasurableSet D₁ := by
    simpa only [one_mul] using measurableSet_sign_change_box (fun _ : ι => (1 : ℝ))
  let scale (x : ι → ℝ) (i : ι) := h i * x i
  let e := Prod.map scale (id : (ι → ℝ) → (ι → ℝ))
  have hscale : Measurable scale :=
    measurable_pi_lambda _ (fun i => measurable_const.mul (measurable_pi_apply i))
  have he : Measurable e := hscale.prodMap measurable_id
  have hprod : 0 < ∏ i, h i := Finset.prod_pos (fun i _ => hh i)
  have hvol : (volume : Measure (ι → ℝ)).map scale =
      ENNReal.ofReal ((∏ i, h i)⁻¹) • volume := by
    have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi (M := diagonal h)
      (by simpa only [det_diagonal] using hprod.ne')
    have hlin : (toLin' (diagonal h) : (ι → ℝ) → (ι → ℝ)) = scale := by
      funext x i
      exact mulVec_diagonal h x i
    rwa [hlin, det_diagonal, abs_of_pos (inv_pos.mpr hprod)] at hm
  have hmap : (volume.prod volume).map e = ENNReal.ofReal ((∏ i, h i)⁻¹) •
      volume.prod volume := by
    change (volume.prod volume).map (Prod.map scale id) = _
    rw [← Measure.map_prod_map volume volume hscale measurable_id, Measure.map_id, hvol,
      Measure.prod_smul_left]
  have hpre (p : (ι → ℝ) × (ι → ℝ)) : e p ∈ D ↔ p ∈ D₁ := by
    change (∀ i, h i * p.1 i * (h i * p.1 i + h i * p.2 i) < 0) ↔
      ∀ i, p.1 i * (p.1 i + p.2 i) < 0
    apply forall_congr'
    intro i
    rw [show h i * p.1 i * (h i * p.1 i + h i * p.2 i) =
      (h i)^2 * (p.1 i * (p.1 i+p.2 i)) by ring]
    have h := (mul_lt_mul_iff_right₀ (a := (h i)^2) (b := p.1 i * (p.1 i+p.2 i))
      (c := 0) (pow_pos (hh i) 2))
    simpa only [mul_zero] using h
  change (∫⁻ p in D₁, g (e p) ∂(volume.prod volume)) =
    ENNReal.ofReal ((∏ i, h i)⁻¹) * (∫⁻ p in D, g p ∂(volume.prod volume))
  rw [← lintegral_indicator hD₁, ← lintegral_indicator hD]
  calc
    _ = ∫⁻ p, D.indicator g (e p) ∂(volume.prod volume) := by
      apply lintegral_congr
      intro p
      by_cases hp : p ∈ D₁
      · rw [indicator_of_mem hp, indicator_of_mem ((hpre p).mpr hp)]
      · rw [indicator_of_notMem hp, indicator_of_notMem (fun hz => hp ((hpre p).mp hz))]
    _ = ∫⁻ p, D.indicator g p ∂(volume.prod volume).map e :=
      (lintegral_map (hg.indicator hD) he).symm
    _ = _ := by rw [hmap, lintegral_smul_measure]; rfl

end KacLimitSet2611
