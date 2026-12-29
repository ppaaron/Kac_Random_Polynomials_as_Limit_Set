import KacLimitSet2611.GaussianSeparatedSmallBall

/-! Many separated cells with small grid values or small grid jets
are bounded by a union over finitely many ordered choices. -/
open Set MeasureTheory
open scoped BigOperators

namespace KacLimitSet2611

private theorem measureReal_all_some_le_of_selected_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {m L : ℕ}
    (E : Fin m → Fin L → Set Ω) {B : ℝ}
    (h : ∀ v : Fin m → Fin L, μ.real {ω | ∀ i, ω ∈ E i (v i)} ≤ B) :
    μ.real {ω | ∀ i, ∃ j, ω∈E i j} ≤ (L:ℝ)^m*B := by
  classical
  have he : {ω | ∀ i, ∃ j, ω∈E i j} =
      ⋃ v : Fin m → Fin L, {ω | ∀ i, ω ∈ E i (v i)} := by
    ext ω
    constructor
    · intro hω
      choose v hv using (show ∀ i, ∃ j, ω∈E i j from hω)
      exact mem_iUnion.mpr ⟨v,hv⟩
    · intro hω
      obtain ⟨v,hv⟩ := mem_iUnion.mp hω
      exact fun i => ⟨v i,hv i⟩
  rw [he]
  calc
    _ ≤ ∑ v : Fin m → Fin L, μ.real {ω | ∀ i, ω∈E i (v i)} :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _ : Fin m → Fin L, B := Finset.sum_le_sum (fun v _ => h v)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow]

noncomputable def finiteCandidateCellCount {Ω : Type*} {N : ℕ} (E : Fin N → Set Ω) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i : Fin N => ω∈E i)).card

private theorem measureReal_many_le_of_selected_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {N k : ℕ}
    (E : Fin N → Set Ω) {B : ℝ} (hB : 0≤B)
    (h : ∀ v : Fin k → Fin N, StrictMono v → μ.real {ω | ∀ i, ω∈E (v i)} ≤ B) :
    μ.real {ω | k ≤ finiteCandidateCellCount E ω} ≤ (N:ℝ)^k*B := by
  classical
  let F (v : Fin k → Fin N) := if StrictMono v then {ω | ∀ i, ω∈E (v i)} else ∅
  have hs : {ω | k ≤ finiteCandidateCellCount E ω} ⊆ ⋃ v, F v := by
    intro ω hω
    let U := Finset.univ.filter (fun i : Fin N => ω∈E i)
    obtain ⟨V,hV,hlen⟩ := Finset.exists_subset_card_eq (show k≤U.card from hω)
    let v := V.orderEmbOfFin hlen
    refine mem_iUnion.mpr ⟨v,?_⟩
    have hv : StrictMono v := v.strictMono
    change ω∈(if StrictMono v then {ω | ∀ i, ω∈E (v i)} else ∅)
    rw [if_pos hv]
    exact fun i => (Finset.mem_filter.mp (hV (V.orderEmbOfFin_mem hlen i))).2
  have hF (v : Fin k → Fin N) : μ.real (F v) ≤ B := by
    unfold F
    split_ifs with hv
    · exact h v hv
    · simpa only [measureReal_empty] using hB
  calc
    _ ≤ μ.real (⋃ v, F v) := measureReal_mono hs
    _ ≤ ∑ v, μ.real (F v) := measureReal_iUnion_fintype_le F
    _ ≤ ∑ _ : Fin k → Fin N, B := Finset.sum_le_sum (fun v _ => hF v)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_pow]

theorem gaussian_many_candidate_value_cells_measureReal_le
    {N L k : ℕ} (u : Fin N → Fin L → ℝ) {d ε : ℝ}
    (hd : 0<d) (hε : 0≤ε)
    (hsep : ∀ i j, i<j → ∀ a b, d≤u j b-u i a) :
    gaussianCoefficientMeasure.real
      {ω | k≤finiteCandidateCellCount (fun i : Fin N => {x |
        ∃ a : Fin L, |gaussianRegularProcess (u i a) x|≤ε}) ω} ≤
      ((N:ℝ)*L)^k*((Real.tanh d)^(k*k))⁻¹*(2*ε)^k := by
  classical
  let E (i : Fin N) (a : Fin L) := {ω | |gaussianRegularProcess (u i a) ω|≤ε}
  let B := ((Real.tanh d)^(k*k))⁻¹*(2*ε)^k
  have ht : 0<Real.tanh d := by simpa only [Real.tanh_zero] using real_tanh_strictMono hd
  have hB : 0≤B := by unfold B; positivity
  have h := measureReal_many_le_of_selected_bound
    (μ := gaussianCoefficientMeasure) (k := k) (fun i => {ω | ∃ a, ω∈E i a})
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) k) hB)
    (fun v hv => measureReal_all_some_le_of_selected_bound (fun i => E (v i))
      (B := B) (fun w => gaussianRegularValues_small_box_of_separated
        (fun i => u (v i) (w i)) hd (fun i j hij => hsep _ _ (hv hij) _ _) hε))
  refine h.trans_eq ?_
  unfold B
  rw [mul_pow]
  ring

theorem gaussian_many_candidate_jet_cells_measureReal_le
    {N L k : ℕ} (u : Fin N → Fin L → ℝ) {d ε : ℝ}
    (hd : 0<d) (hε : 0≤ε)
    (hsep : ∀ i j, i<j → ∀ a b, d≤u j b-u i a) :
    gaussianCoefficientMeasure.real
      {ω | k≤finiteCandidateCellCount (fun i : Fin N => {x |
        ∃ a : Fin L, |gaussianRegularProcess (u i a) x|≤ε ∧
          |gaussianRegularDeriv (u i a) x|≤ε}) ω} ≤
      ((N:ℝ)*L)^k*(((Real.tanh d)^(k*k))^4)⁻¹*(2*ε)^(k+k) := by
  classical
  let E (i : Fin N) (a : Fin L) := {ω | |gaussianRegularProcess (u i a) ω|≤ε ∧
    |gaussianRegularDeriv (u i a) ω|≤ε}
  let B := (((Real.tanh d)^(k*k))^4)⁻¹*(2*ε)^(k+k)
  have ht : 0<Real.tanh d := by simpa only [Real.tanh_zero] using real_tanh_strictMono hd
  have hB : 0≤B := by unfold B; positivity
  have h := measureReal_many_le_of_selected_bound
    (μ := gaussianCoefficientMeasure) (k := k) (fun i => {ω | ∃ a, ω∈E i a})
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg (α := ℝ) L) k) hB)
    (fun v hv => measureReal_all_some_le_of_selected_bound (fun i => E (v i))
      (B := B) (fun w => by
        have hbox := gaussianRegularJets_small_box_of_separated
          (fun i => u (v i) (w i)) hd (fun i j hij => hsep _ _ (hv hij) _ _) hε
        simpa only [E,mem_setOf_eq,forall_and] using hbox))
  refine h.trans_eq ?_
  unfold B
  rw [mul_pow]
  ring

end KacLimitSet2611

