import KacFiniteMomentLimitSet.DyadicLogCharging
import KacFiniteMomentLimitSet.SignedDyadicBandCount

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace KacFiniteMomentLimitSet

theorem card_filter_finset_subtype {α : Type*} [DecidableEq α] (S : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (((Finset.univ : Finset {r // r ∈ S}).filter (fun r => p r.val)).card) = (S.filter p).card := by
  classical
  let A := (Finset.univ : Finset {r // r ∈ S}).filter (fun r => p r.val)
  have hImage : A.image Subtype.val = S.filter p := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, A]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s.property, hs⟩
    · rintro ⟨hrS, hrP⟩
      exact ⟨⟨r, hrS⟩, hrP, rfl⟩
  rw [← hImage, Finset.card_image_of_injective _ Subtype.val_injective]

noncomputable def localFilterCostConstant (a : ℝ) : ℝ := 6 * (6 + 4 / Real.log 2) / a

theorem localFilterCostConstant_pos {a : ℝ} (ha : 0 < a) : 0 < localFilterCostConstant a := by
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold localFilterCostConstant
  positivity

noncomputable def localFilterRows (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ) (a ℓ c : ℝ) :
    Finset (Bool × ℕ) := by
  classical
  exact F.filter (fun r => a * h r * (1 + |c - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ)

theorem local_filter_single_index_log_cost
    (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ) {a H ℓ c : ℝ}
    (ha : 0 < a) (hH : 2 ≤ H) (hℓ : 0 ≤ ℓ) (hMin : ∀ r ∈ F, H ≤ h r) :
    (∑ r ∈ localFilterRows F h a ℓ c, Real.log (Real.exp 1 + h r)) ≤
      localFilterCostConstant a * ℓ * Real.log (Real.exp 1 + H) / H := by
  classical
  let S := localFilterRows F h a ℓ c
  let A := (6 + 4 / Real.log 2) * ℓ / a
  have hHPos : 0 < H := by linarith only [hH]
  have hLogTwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hS (r : Bool × ℕ) (hr : r ∈ S) : r ∈ F ∧
      a * h r * (1 + |c - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ := Finset.mem_filter.mp hr
  have hCard : ∀ v : ℝ, H ≤ v →
      (((Finset.univ : Finset {r // r ∈ S}).filter (fun r => v ≤ h r.val ∧ h r.val < 2 * v)).card : ℝ) ≤ A / v := by
    intro v hv
    rw [card_filter_finset_subtype S (fun r => v ≤ h r ∧ h r < 2 * v)]
    have hBand := signed_dyadic_annulus_band_card
      (S.filter (fun r => v ≤ h r ∧ h r < 2 * v)) h ha hℓ (hHPos.trans_le hv)
      (fun r hr => (Finset.mem_filter.mp hr).2.1)
      (fun r hr => (Finset.mem_filter.mp hr).2.2)
      (fun r hr => (hS r (Finset.mem_filter.mp hr).1).2)
    exact hBand.trans_eq (by dsimp only [A]; ring)
  have hBound := log_sum_le_of_dyadic_threshold_card (fun r : {r // r ∈ S} => h r.val)
    hH hA (fun r => hMin r.val (hS r.val r.property).1) hCard
  have hSum : (∑ r : {r // r ∈ S}, Real.log (Real.exp 1 + h r.val)) =
      ∑ r ∈ S, Real.log (Real.exp 1 + h r) := by
    simpa only [Finset.attach_eq_univ] using Finset.sum_attach S (fun r => Real.log (Real.exp 1 + h r))
  rw [hSum] at hBound
  have hLog : Real.log 2 ≤ Real.log (Real.exp 1 + H) :=
    Real.log_le_log (by norm_num) (by linarith only [Real.exp_pos (1 : ℝ), hH])
  calc
    _ ≤ (A / H) * (2 * Real.log (Real.exp 1 + H) + 4 * Real.log 2) := hBound
    _ ≤ (A / H) * (6 * Real.log (Real.exp 1 + H)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hLog]) (div_nonneg hA hHPos.le)
    _ = _ := by dsimp only [A, localFilterCostConstant]; ring

theorem total_local_filter_cost
    {ι : Type*} [DecidableEq ι] (J : Finset ι) (ℓ c : ι → ℝ)
    (F : Finset (Bool × ℕ)) (h : Bool × ℕ → ℝ) {a H : ℝ}
    (ha : 0 < a) (hH : 2 ≤ H) (hℓ : ∀ i ∈ J, 0 ≤ ℓ i) (hMin : ∀ r ∈ F, H ≤ h r) :
    (∑ r ∈ F, ((J.filter (fun i =>
      a * h r * (1 + |c i - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ i)).card : ℝ) *
        Real.log (Real.exp 1 + h r)) ≤
      localFilterCostConstant a * Real.log (Real.exp 1 + H) / H * (∑ i ∈ J, ℓ i) := by
  classical
  calc
    _ = ∑ r ∈ F, ∑ i ∈ J, if a * h r * (1 + |c i - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ i
        then Real.log (Real.exp 1 + h r) else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i ∈ J, ∑ r ∈ F, if a * h r * (1 + |c i - (r.2 : ℝ) * Real.log 2 - Real.log (h r)|) ≤ ℓ i
        then Real.log (Real.exp 1 + h r) else 0 := Finset.sum_comm
    _ = ∑ i ∈ J, ∑ r ∈ localFilterRows F h a (ℓ i) (c i), Real.log (Real.exp 1 + h r) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [localFilterRows, Finset.sum_filter]
    _ ≤ ∑ i ∈ J, localFilterCostConstant a * ℓ i * Real.log (Real.exp 1 + H) / H :=
      Finset.sum_le_sum (fun i hi => local_filter_single_index_log_cost F h ha hH (hℓ i hi) hMin)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring

end KacFiniteMomentLimitSet
