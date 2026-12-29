import Mathlib

set_option autoImplicit false

namespace KacSecondMomentLimitSet

theorem abs_product_sub_product_le_unit {x y u v : ℝ}
    (hy : |y| ≤ 1) (hu : |u| ≤ 1) :
    |x*y-u*v| ≤ |x-u|+|y-v| := by
  have hIdentity : x*y-u*v = (x-u)*y+u*(y-v) := by ring
  rw [hIdentity]
  calc
    _ ≤ |(x-u)*y|+|u*(y-v)| := abs_add_le _ _
    _ = |x-u| * |y| + |u| * |y-v| := by rw [abs_mul,abs_mul]
    _ ≤ |x-u| * 1 + 1 * |y-v| := add_le_add
      (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
      (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    _ = _ := by ring

end KacSecondMomentLimitSet
