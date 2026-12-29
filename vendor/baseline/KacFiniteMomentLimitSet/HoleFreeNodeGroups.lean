import Mathlib

set_option autoImplicit false

open Finset

namespace KacFiniteMomentLimitSet

noncomputable def nodeGroupsMeetingHoles {m d : ℕ} (v : Fin m × Fin d → ℕ) (J : Finset ℕ) : Finset (Fin m) := by
  classical
  exact Finset.univ.filter (fun r => ∃ j, v (r, j) ∈ J)

theorem nodeGroupsMeetingHoles_card_le {m d : ℕ} (v : Fin m × Fin d → ℕ)
    (hv : Function.Injective v) (J : Finset ℕ) : (nodeGroupsMeetingHoles v J).card ≤ J.card := by
  classical
  let B := nodeGroupsMeetingHoles v J
  have hWitness (r : {r // r ∈ B}) : ∃ j, v (r.val, j) ∈ J := (Finset.mem_filter.mp r.property).2
  let j (r : {r // r ∈ B}) := Classical.choose (hWitness r)
  let f (r : {r // r ∈ B}) : J := ⟨v (r.val, j r), Classical.choose_spec (hWitness r)⟩
  have hF : Function.Injective f := by
    intro r s hEq
    have hV : v (r.val, j r) = v (s.val, j s) := congrArg Subtype.val hEq
    exact Subtype.ext (congrArg Prod.fst (hv hV))
  exact Finset.card_le_card_of_injective hF

theorem exists_hole_free_node_subgroups {m d R : ℕ} (v : Fin m × Fin d → ℕ)
    (hv : Function.Injective v) (J : Finset ℕ) (hR : R + J.card ≤ m) :
    ∃ f : Fin R → Fin m, Function.Injective f ∧ ∀ r j, v (f r, j) ∉ J := by
  classical
  let B := nodeGroupsMeetingHoles v J
  let G : Finset (Fin m) := Finset.univ \ B
  have hBCard : B.card ≤ J.card := nodeGroupsMeetingHoles_card_le v hv J
  have hCard : R ≤ G.card := by
    have h := Finset.card_sdiff_add_card_eq_card (s := B) (t := (Finset.univ : Finset (Fin m))) (Finset.subset_univ B)
    simp only [Finset.card_univ, Fintype.card_fin] at h
    dsimp only [G]
    omega
  obtain ⟨S, hSG, hSCard⟩ := Finset.exists_subset_card_eq hCard
  let e := S.orderEmbOfFin hSCard
  refine ⟨e, e.injective, ?_⟩
  intro r j hHole
  have hMem : e r ∈ G := hSG (S.orderEmbOfFin_mem hSCard r)
  have hNot := (Finset.mem_sdiff.mp hMem).2
  exact hNot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, hHole⟩⟩)

theorem retain_multiple_four_groups {m d : ℕ} (v : Fin m × Fin d → ℕ)
    (hv : Function.Injective v) (J : Finset ℕ) (hJ : J.card ≤ m) :
    ∃ R : ℕ, 4 ∣ R ∧ R ≤ m ∧ m - J.card ≤ R + 3 ∧
      ∃ f : Fin R → Fin m, Function.Injective f ∧ ∀ r j, v (f r, j) ∉ J := by
  let R := 4 * ((m - J.card) / 4)
  have hR : R + J.card ≤ m := by
    have h := Nat.mul_div_le (m - J.card) 4
    dsimp only [R]
    omega
  obtain ⟨f, hf, hFree⟩ := exists_hole_free_node_subgroups v hv J hR
  refine ⟨R, dvd_mul_right 4 _, by omega, ?_, f, hf, hFree⟩
  have hRem := Nat.mod_lt (m - J.card) (by omega : (0 : ℕ) < 4)
  have hDiv := Nat.mod_add_div (m - J.card) 4
  dsimp only [R]
  omega

end KacFiniteMomentLimitSet
