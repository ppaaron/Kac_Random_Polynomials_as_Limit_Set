import KacChapterSeven.DensityBounds

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

structure GroupSample (m b : Path) (L : ℝ) (n : ℕ) (z : GapWorld) : Prop where
  raw : validMarks (byLayer z.2)
  spliced : validMarks (byLayer (gapSplice L (gapTrim n) n z))
  lead : gapSplice L (gapTrim n) n z ∉ advanceFailure m n 6
  rows : gapSplice L (gapTrim n) n z ∉ clusterRowFailure m b 6 n

theorem good_group_sample {m b : Path} {L : ℝ} {n P : ℕ} {R : ℕ → Measure GapSample}
    (h : GapEnvironment m b L P n R) (hp : InwardParameters L m b) (hL : 30 ≤ L) (hn : 3 ≤ n) :
    ∃ F : Set GapWorld, (gapExperiment m R).real F ≤ (n:ℝ)^(-4:ℝ) ∧
      ∀ᵐ z ∂gapExperiment m R, z ∉ F → GroupSample m b L n z := by
  have hm := all_scales hp (by linarith)
  letI := h.prob
  letI := h.world hm
  letI := table_probability hm
  have hs := h.splice hm (gapTrim n)
  have hd : MeasurePreserving Prod.snd (gapExperiment m R) (tableLaw m) := measurePreserving_snd
  let F := gapSplice L (gapTrim n) n ⁻¹' (advanceFailure m n 6 ∪ clusterRowFailure m b 6 n)
  refine ⟨F,(preserved_bound hs _).trans ((measureReal_union_le _ _).trans
    ((add_le_add (advance_bound hp hL 6 hn) (cluster_row_tail hp hL 6 hn)).trans ?_)),?_⟩
  · have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
    rw [show (-6:ℝ) = -4-2 by norm_num,Real.rpow_sub (by linarith : (0:ℝ)<n),
      Real.rpow_two]
    rw [←add_div,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ n^2 by nlinarith)
      (Real.rpow_nonneg (Nat.cast_nonneg n) (-4:ℝ))
    linarith only [hh]
  have hv := (byLayer_preserving hm).quasiMeasurePreserving.ae (validMarks_ae hm)
  filter_upwards [hs.quasiMeasurePreserving.ae hv,hd.quasiMeasurePreserving.ae hv] with z hw hz
  intro hf
  exact ⟨hz,hw,fun he => hf (Or.inl he),fun he => hf (Or.inr he)⟩

def referenceRange (r₀ : ℕ) := Finset.Icc 1 (nearbyDepth r₀)

def allowanceD (m : Path) (L : ℝ) (M n i : ℕ) (z : GapWorld) :=
  (earlyPairs m M (groupCutoff L n) n i z.2).card

def allowanceF (m : Path) (L : ℝ) (r₀ n i : ℕ) (z : GapWorld) :=
  densityDefect m r₀ n (groupCutoff L n) z.2 i

def groupClaim (m b : Path) (L : ℝ) (M n i r₀ r : ℕ)
    (U : ℕ × ℕ → Set GapWorld) (z : GapWorld) :=
  groupCount m L M n i (gapPoints L n b z) < r ∧ (r = r₀ →
    groupCount m L M n i (gapPoints L n b z) ≤ 1.002*M+12*allowanceD m L M n i z+
      2*thresholdCharge (referenceRange r₀) U z i)

end KacChapterSeven
