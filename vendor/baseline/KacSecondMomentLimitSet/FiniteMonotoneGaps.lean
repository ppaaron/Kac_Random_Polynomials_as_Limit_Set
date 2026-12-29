import Mathlib

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem fin_strictMono_nat_cast_gap {m : ℕ} (v : Fin m → ℕ) (hv : StrictMono v)
    (i j : Fin m) (hij : i ≤ j) :
    (j.val : ℝ) - (i.val : ℝ) ≤ (v j : ℝ) - (v i : ℝ) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hMono : Monotone (fun k : Fin (n + 1) => (v k : ℝ) - (k.val : ℝ)) := by
      apply Fin.monotone_iff_le_succ.mpr
      intro k
      have hh := Nat.succ_le_of_lt (hv k.castSucc_lt_succ)
      have hhReal : (v k.castSucc : ℝ) + 1 ≤ (v k.succ : ℝ) := by exact_mod_cast hh
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      linarith only [hhReal]
    have hh := hMono hij
    linarith only [hh]

theorem fin_strictMono_rank_gap {m n : ℕ} (v : Fin m → Fin n) (hv : StrictMono v)
    (i j : Fin m) : |(i.val : ℝ) - (j.val : ℝ)| ≤ |((v i).val : ℝ) - ((v j).val : ℝ)| := by
  have hvNat : StrictMono (fun k => (v k).val) := fun i j hij => hv hij
  rcases le_total i j with hij | hji
  · have hiReal : (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast hij
    have hvReal : ((v i).val : ℝ) ≤ ((v j).val : ℝ) := by exact_mod_cast hv.monotone hij
    rw [abs_of_nonpos (sub_nonpos.mpr hiReal), abs_of_nonpos (sub_nonpos.mpr hvReal)]
    have hh := fin_strictMono_nat_cast_gap (fun k => (v k).val) hvNat i j hij
    linarith only [hh]
  · have hjReal : (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hji
    have hvReal : ((v j).val : ℝ) ≤ ((v i).val : ℝ) := by exact_mod_cast hv.monotone hji
    rw [abs_of_nonneg (sub_nonneg.mpr hjReal), abs_of_nonneg (sub_nonneg.mpr hvReal)]
    exact fin_strictMono_nat_cast_gap (fun k => (v k).val) hvNat j i hji

end KacSecondMomentLimitSet
