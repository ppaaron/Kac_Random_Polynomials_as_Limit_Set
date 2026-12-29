import KacChapterSeven.FirstMark

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def firstEven := ⋃ j : ℕ, firstHit (2*j)
theorem firstEven_meas : MeasurableSet firstEven :=
  MeasurableSet.iUnion fun _ => firstHit_meas _

theorem firstEven_iff {w : MarkPath} {j : ℕ} (hj : w ∈ firstHit j) :
    w ∈ firstEven ↔ Even j := by
  constructor
  · intro hw
    obtain ⟨k,hk⟩ := mem_iUnion.mp hw
    have he : j = 2*k := by
      by_contra h
      exact disjoint_left.mp (firstHit_disjoint h) hj hk
    exact ⟨k,he.trans (two_mul k)⟩
  · rintro ⟨k,rfl⟩
    exact mem_iUnion.mpr ⟨k,by rwa [two_mul]⟩

theorem firstEven_mass {a : ℝ} (ha : 2 ≤ a) :
    (markColumn a).real firstEven = a / (2*a-1) := by
  have hp : 0 < a := by linarith
  have hq : 0 ≤ 1-1/a := sub_nonneg.mpr ((div_le_one hp).mpr (by linarith))
  have h := hit_series ha (f := fun j => 2*j) (by intro i j he; dsimp at he; omega)
  simp_rw [pow_mul] at h
  rw [ENNReal.tsum_geometric,← ENNReal.ofReal_pow hq,← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 (by positivity)] at h
  have hc : 0 ≤ 1 - (1-1/a)^2 :=
    sub_nonneg.mpr (pow_le_one₀ hq (sub_le_self _ (by positivity)))
  rw [measureReal_def,firstEven,h,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hc, ENNReal.toReal_ofReal (by positivity)]
  have h₂ : 0 < 2*a-1 := by linarith
  have he : 1-(1-1/a)^2 = (2*a-1)/a^2 := by field_simp; ring
  rw [he]
  field_simp

abbrev MarkColumns := ℕ → MarkPath
def columns (m : ℕ → ℝ) := Measure.infinitePi fun i => markColumn (m i)
def parityEvent (i : ℕ) : Set MarkColumns :=
  (fun w => w i) ⁻¹' firstEven
def likeParity (i j : ℕ) :=
  (parityEvent i ∩ parityEvent j) ∪ ((parityEvent i)ᶜ ∩ (parityEvent j)ᶜ)

theorem parity_meas (i : ℕ) : MeasurableSet (parityEvent i) :=
  firstEven_meas.preimage (measurable_pi_apply i)

theorem likeParity_meas (i j : ℕ) : MeasurableSet (likeParity i j) :=
  ((parity_meas i).inter (parity_meas j)).union
    ((parity_meas i).compl.inter (parity_meas j).compl)

variable {m : ℕ → ℝ} (hm : ∀ i, 2 ≤ m i)
include hm

theorem columns_prob : IsProbabilityMeasure (columns m) := by
  letI := fun i => column_prob (hm i)
  unfold columns
  infer_instance

theorem column_map (i : ℕ) :
    MeasurePreserving (fun w : MarkColumns => w i) (columns m) (markColumn (m i)) := by
  letI := fun j => column_prob (hm j)
  exact measurePreserving_eval_infinitePi (fun j => markColumn (m j)) i

theorem columns_indep : iIndepFun (fun i (w : MarkColumns) => w i) (columns m) := by
  letI := fun i => column_prob (hm i)
  exact iIndepFun_infinitePi (P := fun i => markColumn (m i))
    (X := fun _ => id) (fun _ => measurable_id)

theorem parity_lower (i : ℕ) : 1/2 ≤ (columns m).real (parityEvent i) := by
  rw [parityEvent,(column_map hm i).measureReal_preimage firstEven_meas.nullMeasurableSet,
    firstEven_mass (hm i),le_div_iff₀ (by linarith [hm i] : 0 < 2*m i-1)]
  linarith

theorem likeParity_lower {i j : ℕ} (hij : i ≠ j) : 1/2 ≤ (columns m).real (likeParity i j) := by
  letI := columns_prob hm
  have h := (columns_indep hm).indepFun hij
  have ht (A B : Set MarkPath) (ha : MeasurableSet A) (hb : MeasurableSet B) :
      (columns m).real ((fun w => w i) ⁻¹' A ∩ (fun w => w j) ⁻¹' B) =
        (columns m).real ((fun w => w i) ⁻¹' A) * (columns m).real ((fun w => w j) ⁻¹' B) := by
    rw [measureReal_def,h.measure_inter_preimage_eq_mul A B ha hb,ENNReal.toReal_mul]
    rfl
  have hd : Disjoint (parityEvent i ∩ parityEvent j) ((parityEvent i)ᶜ ∩ (parityEvent j)ᶜ) :=
    disjoint_left.mpr (fun _ hx hy => hy.1 hx.1)
  have h₁ : (columns m).real (parityEvent i ∩ parityEvent j) =
      (columns m).real (parityEvent i) * (columns m).real (parityEvent j) :=
    ht _ _ firstEven_meas firstEven_meas
  have h₂ : (columns m).real ((parityEvent i)ᶜ ∩ (parityEvent j)ᶜ) =
      (columns m).real (parityEvent i)ᶜ * (columns m).real (parityEvent j)ᶜ :=
    ht _ _ firstEven_meas.compl firstEven_meas.compl
  rw [likeParity,measureReal_union hd ((parity_meas i).compl.inter (parity_meas j).compl),
    h₁,h₂,measureReal_compl (parity_meas i),measureReal_compl (parity_meas j),probReal_univ]
  nlinarith only [mul_nonneg (sub_nonneg.mpr (parity_lower hm i))
    (sub_nonneg.mpr (parity_lower hm j))]

end KacChapterSeven
