import Mathlib

set_option autoImplicit false

open Filter Finset
open scoped Topology

namespace KacFiniteMomentLimitSet

def parityDyadicBlock (r j : ℕ) : ℕ := 2 * j + r + 1
def parityCoefficientOwner (r i : ℕ) : ℕ := (Nat.log 2 i - r) / 2

theorem parityDyadicBlock_strictMono (r : ℕ) : StrictMono (parityDyadicBlock r) := by
  intro i j hij
  dsimp only [parityDyadicBlock]
  omega

theorem parityDyadicBlock_tendsto (r : ℕ) : Tendsto (parityDyadicBlock r) atTop atTop :=
  (parityDyadicBlock_strictMono r).tendsto_atTop

theorem parityCoefficientOwner_on_retained_block (r j i : ℕ)
    (hLo : 2 ^ (2 * j + r) ≤ i) (hHi : i < 2 ^ (2 * j + r + 2)) :
    parityCoefficientOwner r i = j := by
  have hPos : 0 < i := (by positivity : 0 < 2 ^ (2 * j + r)).trans_le hLo
  have hLogLo := Nat.le_log_of_pow_le (by norm_num : 1 < (2 : ℕ)) hLo
  have hLogHi := Nat.log_lt_of_lt_pow hPos.ne' hHi
  dsimp only [parityCoefficientOwner]
  omega

theorem parityCoefficientOwner_of_window (r j i : ℕ)
    (hi : i ∈ Finset.Ico (2 ^ (parityDyadicBlock r j - 1)) (2 * 2 ^ parityDyadicBlock r j)) :
    parityCoefficientOwner r i = j := by
  apply parityCoefficientOwner_on_retained_block
  · have h := (Finset.mem_Ico.mp hi).1
    simpa only [parityDyadicBlock, Nat.add_sub_cancel] using h
  · have h := (Finset.mem_Ico.mp hi).2
    have hEq : 2 * 2 ^ parityDyadicBlock r j = 2 ^ (2 * j + r + 2) := by
      rw [parityDyadicBlock, show 2 * j + r + 2 = (2 * j + r + 1) + 1 by omega, pow_succ]
      omega
    exact h.trans_eq hEq

end KacFiniteMomentLimitSet
