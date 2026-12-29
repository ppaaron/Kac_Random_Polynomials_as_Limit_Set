import KacLimitSet2611.CompactZeroCount

/-! Distinct-zero counts with measurable, sample-dependent interval endpoints.
Compact exhaustion makes the result apply jointly to both endpoints and the sample. -/

open MeasureTheory Set TopologicalSpace Filter
open scoped Topology

namespace KacLimitSet2611

theorem measurable_compact_zero_count_on {T Ω : Type*}
    [MetricSpace T] [SecondCountableTopology T] [MeasurableSpace Ω]
    (K : Set T) (hK : IsCompact K) (X : T → Ω → ℝ)
    (hc : ∀ ω, Continuous (fun t => X t ω)) (hm : ∀ t, Measurable (X t))
    (hf : ∀ ω, (K ∩ {t | X t ω = 0}).Finite) :
    Measurable (fun ω => (K ∩ {t | X t ω = 0}).ncard) := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfin : ∀ ω, {t : K | X t ω = 0}.Finite := by
    intro ω
    have h : ((Subtype.val : K → T) ⁻¹' (K ∩ {t | X t ω = 0})).Finite :=
      Set.Finite.preimage Subtype.val_injective.injOn (hf ω)
    have he : (Subtype.val : K → T) ⁻¹' (K ∩ {t | X t ω = 0}) =
        {t : K | X t ω = 0} := by
      ext t
      exact ⟨fun h => h.2, fun h => ⟨t.property,h⟩⟩
    rwa [he] at h
  have h := measurable_compact_zero_count (fun (t : K) ω => X t ω)
    (fun ω => (hc ω).comp continuous_subtype_val) (fun t => hm t) hfin
  have he : ∀ ω, {t : K | X t ω = 0}.ncard = (K ∩ {t | X t ω = 0}).ncard := by
    intro ω
    exact (ncard_subtype (fun t => t ∈ K) {t | X t ω = 0}).trans
      (congrArg Set.ncard (inter_comm _ _))
  simpa only [he] using h

def intervalZeroResidual (f : ℝ → ℝ) (a b t : ℝ) : ℝ :=
  |f t| + max (a-t) 0 + max (t-b) 0

theorem intervalZeroResidual_nonneg (f : ℝ → ℝ) (a b t : ℝ) :
    0 ≤ intervalZeroResidual f a b t :=
  add_nonneg (add_nonneg (abs_nonneg _) (le_max_right _ _)) (le_max_right _ _)

theorem intervalZeroResidual_eq_zero (f : ℝ → ℝ) (a b t : ℝ) :
    intervalZeroResidual f a b t = 0 ↔ t ∈ Icc a b ∧ f t = 0 := by
  constructor
  · intro h
    have h1 := abs_nonneg (f t)
    have h2 := le_max_right (a-t) (0 : ℝ)
    have h3 := le_max_right (t-b) (0 : ℝ)
    have h4 := le_max_left (a-t) (0 : ℝ)
    have h5 := le_max_left (t-b) (0 : ℝ)
    change |f t| + max (a-t) 0 + max (t-b) 0 = 0 at h
    refine ⟨⟨by linarith, by linarith⟩, abs_eq_zero.mp ?_⟩
    linarith
  · rintro ⟨⟨hat,htb⟩,hz⟩
    simp only [intervalZeroResidual,hz,abs_zero,max_eq_right (sub_nonpos.mpr hat),
      max_eq_right (sub_nonpos.mpr htb),add_zero]

theorem measurable_clipped_interval_zero_count {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => X t ω))
    (hm : ∀ t, Measurable (X t))
    (hf : ∀ ω K, IsCompact K → (K ∩ {t | X t ω = 0}).Finite)
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b) (N : ℕ) :
    Measurable (fun ω => (Icc (-(N : ℝ)) N ∩
      {t | t ∈ Icc (a ω) (b ω) ∧ X t ω = 0}).ncard) := by
  have h := measurable_compact_zero_count_on (Icc (-(N : ℝ)) N) isCompact_Icc
    (fun t ω => intervalZeroResidual (fun t => X t ω) (a ω) (b ω) t)
    (fun ω => ((hc ω).abs.add ((continuous_const.sub continuous_id).max continuous_const)).add
      ((continuous_id.sub continuous_const).max continuous_const))
    (fun t => ((hm t).abs.add ((ha.sub measurable_const).max measurable_const)).add
      ((measurable_const.sub hb).max measurable_const))
    (fun ω => (hf ω _ isCompact_Icc).subset (fun t ht =>
      ⟨ht.1,(intervalZeroResidual_eq_zero _ _ _ _).mp ht.2 |>.2⟩))
  simpa only [intervalZeroResidual_eq_zero] using h

theorem eventually_clipped_interval_eq (a b : ℝ) (s : Set ℝ) (hs : s ⊆ Icc a b) :
    ∀ᶠ N : ℕ in atTop, Icc (-(N : ℝ)) N ∩ s = s := by
  obtain ⟨N,hN⟩ := exists_nat_gt (max |a| |b|)
  filter_upwards [eventually_ge_atTop N] with n hn
  apply inter_eq_right.mpr
  intro t ht
  have hab := hs ht
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have ha := le_max_left |a| |b|
  have hb := le_max_right |a| |b|
  have ha' := neg_abs_le a
  have hb' := le_abs_self b
  exact ⟨by linarith [hab.1], by linarith [hab.2]⟩

theorem measurable_interval_zero_count {Ω : Type*} [MeasurableSpace Ω]
    (X : ℝ → Ω → ℝ) (hc : ∀ ω, Continuous (fun t => X t ω))
    (hm : ∀ t, Measurable (X t))
    (hf : ∀ ω K, IsCompact K → (K ∩ {t | X t ω = 0}).Finite)
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun ω => {t | t ∈ Icc (a ω) (b ω) ∧ X t ω = 0}.ncard) := by
  apply measurable_of_tendsto_metrizable
    (fun N => measurable_clipped_interval_zero_count X hc hm hf a b ha hb N)
  apply tendsto_pi_nhds.mpr
  intro ω
  have he := eventually_clipped_interval_eq (a ω) (b ω)
    {t | t ∈ Icc (a ω) (b ω) ∧ X t ω = 0} (fun _ ht => ht.1)
  apply tendsto_const_nhds.congr'
  filter_upwards [he] with N hN
  exact congrArg Set.ncard hN.symm

end KacLimitSet2611
