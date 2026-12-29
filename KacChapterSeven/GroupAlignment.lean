import KacChapterSeven.GroupRolle

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

def AfterCut (S : Finset ℝ) (x p : ℝ) :=
  ∃ y ∈ S, x < y ∧ p = (x+y)/2 ∧ ∀ z ∈ S, x < z → y ≤ z

def Aligned (S U : Finset ℝ) (p c : ℝ → ℝ) (σ : ℝ) :=
  U ⊆ S ∧ (∀ i ∈ U, AfterCut S i (p i)) ∧ |σ| = 1 ∧
  ∀ x ∈ S, 0 ≤ σ * groupWeight U p x * c x

theorem align_group (S : Finset ℝ) (hs : ∀ x ∈ S, 0 ≤ x) (c : ℝ → ℝ) :
    ∃ U : Finset ℝ, ∃ p : ℝ → ℝ, ∃ σ, Aligned S U p c σ := by
  classical
  induction S using Finset.induction_on_min with
  | empty => exact ⟨∅,id,1,by simp [Aligned]⟩
  | insert a S ha ih =>
    have h0 := hs a (Finset.mem_insert_self _ _)
    have hh : ∀ x ∈ S, 0 ≤ x := fun x hx => hs x (Finset.mem_insert_of_mem hx)
    have hn : a ∉ S := fun h => (ha a h).false
    by_cases he : S.Nonempty
    · obtain ⟨U,p,σ,hU,hp,hσ,hc⟩ := ih hh
      have hv (i : ℝ) (hi : i ∈ U) : AfterCut (insert a S) i (p i) := by
        obtain ⟨y,hy,hl,hq,hb⟩ := hp i hi
        refine ⟨y,Finset.mem_insert_of_mem hy,hl,hq,?_⟩
        intro z hz hz'
        rcases Finset.mem_insert.mp hz with rfl|hz
        · exact False.elim ((ha i (hU hi)).not_ge hz'.le)
        exact hb _ hz hz'
      by_cases h : 0 ≤ σ * groupWeight U p a * c a
      · refine ⟨U,p,σ,hU.trans (Finset.subset_insert _ _),hv,hσ,?_⟩
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact h
        exact hc _ hx
      let b := S.min' he
      have hb : b ∈ S := S.min'_mem he
      let v := (a+b)/2
      have hv' : a < v ∧ v < b := by unfold v; constructor <;> linarith [ha b hb]
      have hv0 : 0 < 1+v := by linarith [hv'.1]
      let q := Function.update p a v
      have hq : q a = v := Function.update_self _ _ _
      have hq' (i : ℝ) (hi : i ∈ U) : q i = p i :=
        Function.update_of_ne (ha i (hU hi)).ne' _ _
      have hu : a ∉ U := fun h => hn (hU h)
      have hw (x : ℝ) : groupWeight (insert a U) q x = lossFactor v x * groupWeight U p x := by
        rw [groupWeight,Finset.prod_insert hu,hq]
        exact congrArg _ (Finset.prod_congr rfl (fun i hi => by rw [hq' i hi]))
      refine ⟨insert a U,q,σ,Finset.insert_subset_insert a hU,?_,hσ,?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · refine ⟨b,Finset.mem_insert_of_mem hb,ha _ hb,hq,?_⟩
          intro z hz hz'
          exact S.min'_le _ ((Finset.mem_insert.mp hz).resolve_left hz'.ne')
        rw [hq' i hi]
        exact hv _ hi
      intro x hx
      rw [hw,show σ * (lossFactor v x * groupWeight U p x) * c x =
        lossFactor v x * (σ * groupWeight U p x * c x) by ring]
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact mul_nonneg_of_nonpos_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hv'.1.le) hv0.le) (le_of_not_ge h)
      have hle : b ≤ x := S.min'_le _ hx
      exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hv'.2.le.trans hle)) hv0.le) (hc x hx)
    rw [Finset.not_nonempty_iff_eq_empty.mp he]
    refine ⟨∅,id,if 0 ≤ c a then 1 else -1,?_⟩
    split_ifs with hz
    · simp [Aligned,groupWeight,hz]
    simp [Aligned,groupWeight,le_of_not_ge hz]

end KacChapterSeven
