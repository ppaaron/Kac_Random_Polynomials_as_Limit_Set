import KacSecondMomentLimitSet.UnitTanhAnnuli
import KacSecondMomentLimitSet.UnitCellRootCover
import KacFiniteMomentLimitSet.FiniteMomentAnnulusCountTail

set_option autoImplicit false

open Set Finset KacLimitSet2611 KacFiniteMomentLimitSet
open scoped BigOperators

namespace KacSecondMomentLimitSet

noncomputable def unitAnnulusRows {N : ℕ} (a : ℝ) (σ : Bool) (B : Finset (Fin N)) : Finset (Bool × ℕ) :=
  B.biUnion (fun i => (unitTanhAnnuli (a + (i.val : ℝ))).image (fun r => (σ, r)))

theorem unitAnnulusRows_card {N : ℕ} (a : ℝ) (σ : Bool) (B : Finset (Fin N)) :
    (unitAnnulusRows a σ B).card ≤ 16 * B.card := by
  classical
  calc
    _ ≤ ∑ i ∈ B, ((unitTanhAnnuli (a + (i.val : ℝ))).image (fun r => (σ, r))).card := card_biUnion_le
    _ ≤ ∑ _i ∈ B, 16 := sum_le_sum (fun i _ => card_image_le.trans_eq (unitTanhAnnuli_card _))
    _ = _ := by simp; omega

theorem unitAnnulusRows_mono {N : ℕ} (a : ℝ) (σ : Bool) {B C : Finset (Fin N)} (h : B ⊆ C) :
    unitAnnulusRows a σ B ⊆ unitAnnulusRows a σ C := by
  classical
  intro s hs
  obtain ⟨i, hi, his⟩ := mem_biUnion.mp hs
  exact mem_biUnion.mpr ⟨i, h hi, his⟩

theorem unitAnnulusRows_sign {N : ℕ} (a : ℝ) (σ : Bool) (B : Finset (Fin N))
    {s : Bool × ℕ} (hs : s ∈ unitAnnulusRows a σ B) : s.1 = σ := by
  classical
  obtain ⟨i, _hi, his⟩ := mem_biUnion.mp hs
  obtain ⟨r, _hr, hrEq⟩ := mem_image.mp his
  exact congrArg Prod.fst hrEq.symm

theorem unitAnnulusRows_geometry {N : ℕ} {a : ℝ} (ha : 2 ≤ a) (σ : Bool) (B : Finset (Fin N))
    {s : Bool × ℕ} (hs : s ∈ unitAnnulusRows a σ B) :
    ∃ i ∈ B, Real.exp (2 * (a + (i.val : ℝ)) - 5) ≤ (2 : ℝ) ^ s.2 ∧
      (2 : ℝ) ^ s.2 ≤ 32768 * Real.exp (2 * (a + (i.val : ℝ)) - 4) := by
  classical
  obtain ⟨i, hi, his⟩ := mem_biUnion.mp hs
  obtain ⟨r, hr, rfl⟩ := mem_image.mp his
  exact ⟨i, hi, unit_tanh_annuli_scale_bounds
    (ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))) hr⟩

theorem unit_cell_root_sum_le_annulus_rows {N : ℕ} {a : ℝ} (ha : 2 ≤ a)
    (α : Bool → ℕ → ℝ) (ξ : ℕ → ℝ) (n : ℕ) (σ : Bool) (B : Finset (Fin N)) :
    (∑ i ∈ B, realRootCount (kacPolynomial (fun j => α σ j * ξ j) n)
      (Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1)))) ≤
        2 * ∑ s ∈ unitAnnulusRows a σ B, dyadicShallowAnnulusCount α ξ n s := by
  classical
  let P := kacPolynomial (fun j => α σ j * ξ j) n
  let A (s : Bool × ℕ) := (fun t : ℝ => Real.exp (-t)) '' Icc (1 / (2 : ℝ) ^ s.2) (2 / (2 : ℝ) ^ s.2)
  have hCover (i : Fin N) (hi : i ∈ B) :
      Icc (Real.tanh (a + (i.val : ℝ))) (Real.tanh (a + (i.val : ℝ) + 1)) ⊆
        ⋃ s ∈ unitAnnulusRows a σ B, A s := by
    intro y hy
    have hu : 2 ≤ a + (i.val : ℝ) := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨r, hr⟩ := Set.mem_iUnion.mp (unit_tanh_interval_subset_annuli hu hy)
    obtain ⟨hrMem, hyr⟩ := Set.mem_iUnion.mp hr
    exact Set.mem_iUnion.mpr ⟨(σ, r), Set.mem_iUnion.mpr ⟨
      mem_biUnion.mpr ⟨i, hi, mem_image.mpr ⟨r, hrMem, rfl⟩⟩, hyr⟩⟩
  have hRoot := unit_tanh_cell_root_cover_le P a N B (unitAnnulusRows a σ B) A hCover
  have hSum : (∑ s ∈ unitAnnulusRows a σ B, realRootCount P (A s)) =
      ∑ s ∈ unitAnnulusRows a σ B, dyadicShallowAnnulusCount α ξ n s := by
    apply sum_congr rfl
    intro s hs
    dsimp only [P, A, dyadicShallowAnnulusCount]
    rw [unitAnnulusRows_sign a σ B hs]
  rwa [hSum] at hRoot

end KacSecondMomentLimitSet
