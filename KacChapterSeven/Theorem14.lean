import KacChapterSeven.ExampleOne
import KacChapterSeven.ExampleTwo
import KacChapterSeven.ExampleThree

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- The three examples of Section 7, with their laws and almost sure root conclusions. -/
theorem theorem_1_4_verified : Theorem14 :=
  ⟨example_one_verified, example_two_verified, example_three_verified⟩

end KacChapterSeven
