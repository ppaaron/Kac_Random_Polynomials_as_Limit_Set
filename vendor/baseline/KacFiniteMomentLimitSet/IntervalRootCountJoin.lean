import Mathlib

set_option autoImplicit false

open Set

namespace KacFiniteMomentLimitSet

theorem interval_root_count_join_bounds {f : ℝ → ℝ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hLeft : {u | u ∈ Icc a m ∧ f u = 0}.Finite)
    (hRight : {u | u ∈ Icc m b ∧ f u = 0}.Finite) :
    {u | u ∈ Icc a b ∧ f u = 0}.Finite ∧
      {u | u ∈ Icc a m ∧ f u = 0}.ncard ≤ {u | u ∈ Icc a b ∧ f u = 0}.ncard ∧
        {u | u ∈ Icc a b ∧ f u = 0}.ncard ≤
          {u | u ∈ Icc a m ∧ f u = 0}.ncard + {u | u ∈ Icc m b ∧ f u = 0}.ncard := by
  have he : {u | u ∈ Icc a b ∧ f u = 0} =
      {u | u ∈ Icc a m ∧ f u = 0} ∪ {u | u ∈ Icc m b ∧ f u = 0} := by
    ext u
    constructor
    · rintro ⟨hu, hz⟩
      rcases le_total u m with h | h
      · exact Or.inl ⟨⟨hu.1, h⟩, hz⟩
      · exact Or.inr ⟨⟨h, hu.2⟩, hz⟩
    · rintro (⟨hu, hz⟩ | ⟨hu, hz⟩)
      · exact ⟨⟨hu.1, hu.2.trans hmb⟩, hz⟩
      · exact ⟨⟨ham.trans hu.1, hu.2⟩, hz⟩
  have hFinite : {u | u ∈ Icc a b ∧ f u = 0}.Finite := by rw [he]; exact hLeft.union hRight
  refine ⟨hFinite, Set.ncard_le_ncard (fun _ hu => ⟨⟨hu.1.1, hu.1.2.trans hmb⟩, hu.2⟩) hFinite, ?_⟩
  rw [he]
  exact Set.ncard_union_le _ _

theorem abs_interval_root_count_join {f g : ℝ → ℝ} {a m b : ℝ}
    (ham : a ≤ m) (hmb : m ≤ b)
    (hfLeft : {u | u ∈ Icc a m ∧ f u = 0}.Finite)
    (hfRight : {u | u ∈ Icc m b ∧ f u = 0}.Finite)
    (hgLeft : {u | u ∈ Icc a m ∧ g u = 0}.Finite)
    (hgRight : {u | u ∈ Icc m b ∧ g u = 0}.Finite) :
    |({u | u ∈ Icc a b ∧ f u = 0}.ncard : ℝ) - ({u | u ∈ Icc a b ∧ g u = 0}.ncard : ℝ)| ≤
      |({u | u ∈ Icc a m ∧ f u = 0}.ncard : ℝ) - ({u | u ∈ Icc a m ∧ g u = 0}.ncard : ℝ)| +
        ({u | u ∈ Icc m b ∧ f u = 0}.ncard : ℝ) + ({u | u ∈ Icc m b ∧ g u = 0}.ncard : ℝ) := by
  obtain ⟨_, hfLower, hfUpper⟩ := interval_root_count_join_bounds ham hmb hfLeft hfRight
  obtain ⟨_, hgLower, hgUpper⟩ := interval_root_count_join_bounds ham hmb hgLeft hgRight
  have hfl : ({u | u ∈ Icc a m ∧ f u = 0}.ncard : ℝ) ≤ {u | u ∈ Icc a b ∧ f u = 0}.ncard := Nat.cast_le.mpr hfLower
  have hgl : ({u | u ∈ Icc a m ∧ g u = 0}.ncard : ℝ) ≤ {u | u ∈ Icc a b ∧ g u = 0}.ncard := Nat.cast_le.mpr hgLower
  have hfu : ({u | u ∈ Icc a b ∧ f u = 0}.ncard : ℝ) ≤
      ({u | u ∈ Icc a m ∧ f u = 0}.ncard : ℝ) + ({u | u ∈ Icc m b ∧ f u = 0}.ncard : ℝ) := by exact_mod_cast hfUpper
  have hgu : ({u | u ∈ Icc a b ∧ g u = 0}.ncard : ℝ) ≤
      ({u | u ∈ Icc a m ∧ g u = 0}.ncard : ℝ) + ({u | u ∈ Icc m b ∧ g u = 0}.ncard : ℝ) := by exact_mod_cast hgUpper
  have hAbs := abs_le.mp (le_refl |({u | u ∈ Icc a m ∧ f u = 0}.ncard : ℝ) -
    ({u | u ∈ Icc a m ∧ g u = 0}.ncard : ℝ)|)
  have hfNonneg : (0 : ℝ) ≤ {u | u ∈ Icc m b ∧ f u = 0}.ncard := Nat.cast_nonneg _
  have hgNonneg : (0 : ℝ) ≤ {u | u ∈ Icc m b ∧ g u = 0}.ncard := Nat.cast_nonneg _
  exact abs_le.mpr ⟨by linarith only [hfl, hgu, hAbs.1, hfNonneg],
    by linarith only [hgl, hfu, hAbs.2, hgNonneg]⟩

end KacFiniteMomentLimitSet
