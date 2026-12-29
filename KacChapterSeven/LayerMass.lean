import KacChapterSeven.LayerPopulation

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

variable {m b : Path} {L : ℝ} {M n k i r₀ r l : ℕ} {z : GapWorld}
  (h : ErrorSetup m b L M n k i r₀ r)

include h

theorem ErrorSetup.layer_mass (ha : firstLayer k ≤ l) (hl : l < groupCutoff L n)
    (hf : allowanceF m L r₀ n i z < r) :
    SparseMass (activeLayer L n l z) (shortCoord (m i) (windowWidth M r L))
      (layerPop m i l r) := by
  let Y := windowWidth M r L
  have hy : 0 < 1+Y := by unfold Y; linarith [h.width.1]
  have hw := h.positive i
  refine ⟨(Real.exp_pos _).le,fun p _ => div_nonneg (position_nn hw p) hy.le,?_⟩
  intro t ht
  by_cases he : t ≤ 2*Real.log n
  · let u := m i*((1+Y)*t)/m l
    have hm := h.positive l
    have hu : 0 ≤ u := by unfold u; positivity
    refine le_trans ?_ ((h.population hl hf hu).trans (h.count_cost l ht))
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hp,hc⟩ := Finset.mem_filter.mp hp
    obtain ⟨he',hn,hp⟩ := activeLayer_mem.mp hp
    have hx : (p.2:ℝ) ≤ m i*((1+Y)*t) := by
      have ha := (div_le_iff₀ hw).mp ((div_le_iff₀ hy).mp hc)
      linarith only [ha]
    have hj : (p.2:ℝ) ≤ m i*Real.exp (gapTrim n) :=
      hx.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he hy.le).trans h.space) hw.le)
    have hb := splice_available h.par h.scale.large (zero_lt_one.trans_le h.scale.hh) z
      (h.scale.available (l:=p.1) h.par (he'.symm ▸ ha) hj)
    refine Finset.mem_filter.mpr ⟨initialSites_mem.mpr ⟨he',hn,?_⟩,?_⟩
    · rwa [show m l*u = m i*((1+Y)*t) by unfold u; field_simp]
    change (tableEntry p z.2).1 = 1
    rw [←hb]
    exact hp
  have hn : (3:ℝ) ≤ n := by exact_mod_cast h.scale.degree
  have hu : ((n:ℝ)+1) ≤ Real.exp t := by
    refine le_trans (b:=(n:ℝ)^2) (by nlinarith) ?_
    rw [←Real.log_le_log_iff (by positivity) (Real.exp_pos _),Real.log_pow,Nat.cast_ofNat,
      Real.log_exp]
    exact (lt_of_not_ge he).le
  have hb : 1 ≤ layerPop m i l r := Real.one_le_exp_iff.mpr
    (by linarith only [h.size.level,layerGap_nn m i l])
  refine (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans (activeLayer_card L n l z))).trans ?_
  rw [Nat.cast_add,Nat.cast_one]
  exact hu.trans (le_mul_of_one_le_left (Real.exp_pos _).le hb)

omit h in
theorem index_mass (i : ℕ) (I : Finset ℕ) :
    SparseMass I (fun l => |(i:ℝ)-l|) 2 := by
  refine ⟨by norm_num,fun _ _ => abs_nonneg _,?_⟩
  intro t ht
  have hh := separated_count (G:=I.filter (fun l => |(i:ℝ)-l| ≤ t)) (M:=1)
    (by decide) (by intro a _ b _ he; simp only [id_eq]; omega) (j:=i) ht
    (fun l hl => by rw [abs_sub_comm]; exact (Finset.mem_filter.mp hl).2)
  rw [Nat.cast_one] at hh
  linarith only [hh,Real.add_one_le_exp t]

end KacChapterSeven
