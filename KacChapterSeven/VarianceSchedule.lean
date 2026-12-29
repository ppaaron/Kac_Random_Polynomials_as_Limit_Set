import KacChapterSeven.AmplitudeChoice

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- Split the increase from variance r+1 to r+2 into J r equal steps. -/
def start (J : ℕ → ℕ) (r : ℕ) := ∑ i ∈ Finset.range r, J i

def epoch (J : ℕ → ℕ) (s : ℕ) :=
  Nat.findGreatest (fun r => start J r ≤ s) s

def increment (J : ℕ → ℕ) (s : ℕ) : ℝ := 1 / (J (epoch J s) : ℝ)

def tolerance (J : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | s+1 => 1 / ((epoch J s : ℝ) + 1)

theorem start_step (J : ℕ → ℕ) (r : ℕ) : start J (r+1) = start J r + J r :=
  Finset.sum_range_succ J r

variable {J : ℕ → ℕ} (hJ : ∀ r, 0 < J r)
include hJ

theorem start_strict : StrictMono (start J) := by
  refine strictMono_nat_of_lt_succ fun r => ?_
  rw [start_step]
  exact Nat.lt_add_of_pos_right (hJ r)

theorem epoch_spec (s : ℕ) : start J (epoch J s) ≤ s ∧ s < start J (epoch J s + 1) := by
  refine ⟨Nat.findGreatest_spec (P := fun r => start J r ≤ s)
    (Nat.zero_le s) (by simp [start]),?_⟩
  by_contra! he
  exact (Nat.not_succ_le_self (epoch J s)) (Nat.le_findGreatest
    (P := fun r => start J r ≤ s) (((start_strict hJ).id_le _).trans he) he)

theorem epoch_tendsto : Tendsto (epoch J) atTop atTop := by
  refine tendsto_atTop.2 fun r => ?_
  filter_upwards [eventually_ge_atTop (start J r)] with s hs
  exact Nat.le_findGreatest (P := fun r => start J r ≤ s)
    (((start_strict hJ).id_le _).trans hs) hs

theorem increment_bounds (s : ℕ) : increment J s ∈ Ioc (0:ℝ) 1 := by
  have h : (1:ℝ) ≤ J (epoch J s) := by exact_mod_cast hJ _
  exact ⟨one_div_pos.mpr (zero_lt_one.trans_le h),
    (one_div_le_one_div_of_le zero_lt_one h).trans (by norm_num)⟩

theorem increment_block_sum (r : ℕ) :
    ∑ i ∈ Finset.range (start J r), increment J i = (r:ℝ) := by
  induction r with
  | zero => simp [start]
  | succ r ih =>
    rw [← Finset.sum_range_add_sum_Ico _ ((start_strict hJ).monotone (Nat.le_succ r)), ih]
    have hc : ∀ i ∈ Finset.Ico (start J r) (start J (r+1)), increment J i = 1 / (J r:ℝ) := by
      intro i hi
      obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
      have h₃ := (start_strict hJ).lt_iff_lt.mp (h₁.trans_lt (epoch_spec hJ i).2)
      have h₄ := (start_strict hJ).lt_iff_lt.mp ((epoch_spec hJ i).1.trans_lt h₂)
      rw [increment, show epoch J i = r by omega]
    rw [Finset.sum_congr rfl hc,Finset.sum_const,Nat.card_Ico,start_step,
      Nat.add_sub_cancel_left,nsmul_eq_mul,Nat.cast_succ]
    have hp : 0 < (J r:ℝ) := by exact_mod_cast hJ r
    field_simp

theorem cumulative_mono :
    Monotone (fun s => ∑ i ∈ Finset.range s, increment J i) := by
  refine monotone_nat_of_le_succ fun s => ?_
  rw [Finset.sum_range_succ]
  exact le_add_of_nonneg_right (increment_bounds hJ s).1.le

theorem cumulative_bounds (s : ℕ) :
    (epoch J s:ℝ) ≤ ∑ i ∈ Finset.range s, increment J i ∧
    (∑ i ∈ Finset.range s, increment J i) + increment J s ≤ (epoch J s:ℝ) + 1 := by
  have h₁ := cumulative_mono hJ (epoch_spec hJ s).1
  have h₂ := cumulative_mono hJ (Nat.succ_le_of_lt (epoch_spec hJ s).2)
  dsimp only at h₁ h₂
  rw [increment_block_sum hJ] at h₁
  rw [increment_block_sum hJ, Nat.cast_succ, Finset.sum_range_succ] at h₂
  exact ⟨h₁,h₂⟩

theorem increments_schedule : WeightSchedule (increment J) :=
  ⟨increment_bounds hJ, tendsto_atTop_mono (fun s => (cumulative_bounds hJ s).1)
    (tendsto_natCast_atTop_atTop.comp (epoch_tendsto hJ))⟩

theorem tolerance_limit : Tendsto (tolerance J) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (epoch_tendsto hJ)

end KacChapterSeven
