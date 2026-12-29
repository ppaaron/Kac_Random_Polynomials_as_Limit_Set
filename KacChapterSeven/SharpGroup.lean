import KacChapterSeven.MarkTests

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def labelAllowance (M a D u : ℕ) := M+2*a+1+2*D+2*u

def labelInterval (M a D u : ℕ) :=
  (Finset.range (labelAllowance M a D u)).image
    (fun j : ℕ => (j:ℝ)-((M:ℝ)+a+D+u))

def baseBound (M a D u w : ℕ) := M+2*a+1+5*D+2*u+w

theorem sharp_retained {S E W : Finset ℝ} {M a D u : ℕ} {l : ℝ → ℝ} {δ : ℝ}
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < |x-y|)
    (hl : ∀ x ∈ S, l x ∈ labelInterval M a D u ∨ x ∈ W)
    (he : E.card ≤ 2*D) :
    D + (groupRetained S E l δ).card ≤ baseBound M a D u W.card := by
  let B := labelInterval M a D u
  have hb : B.card ≤ labelAllowance M a D u :=
    Finset.card_image_le.trans_eq (Finset.card_range _)
  have ha : ∀ x ∈ S, x ∈ E ∨ l x ∈ B ∪ W.image l := by
    intro x hx
    exact Or.inr (Finset.mem_union.mpr ((hl x hx).imp_right (fun h =>
      Finset.mem_image.mpr ⟨x,h,rfl⟩)))
  have hc := retained_separated ha hs
  have hu := Finset.card_union_le B (W.image l)
  have hw : (W.image l).card ≤ W.card := Finset.card_image_le
  unfold baseBound
  unfold labelAllowance at hb
  omega

theorem MarkTest.sharp_upper {ι : Type} {D : Finset ι} {p : ι → ℝ} {S W : Finset ℝ} {c l : ℝ → ℝ}
    {m : Path} {M i n a u : ℕ} {L X H δ b A : ℝ} {x : Path}
    (h : MarkTest D p S c l L X H δ b (groupLength M) (baseBound M a D.card u W.card))
    (hm : 0 < m i)
    (he : GroupRemainder (m i) L M n x A D p S c l b X (baseBound M a D.card u W.card))
    (hs : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ < |x-y|)
    (hl : ∀ x ∈ S, l x ∈ labelInterval M a D.card u ∨ x ∈ W)
    (ha : 2*(a:ℝ)+1 ≤ 0.002*M) :
    (realRootCount (kacPolynomial x n) (groupBand m L M i):ℝ) ≤
      1.002*M + 5*D.card + 2*u + W.card := by
  have ht := Nat.cast_le (α:=ℝ) |>.mpr
    (h.count_upper hm he (fun _ _ he => sharp_retained hs hl he))
  unfold baseBound at ht
  push_cast at ht
  linarith only [ha,ht]

def groupPad (M : ℕ) := ⌈10*Real.log M⌉₊

theorem groupPad_small :
    ∀ᶠ M : ℕ in atTop, 2*(groupPad M:ℝ)+1 ≤ 0.002*M := by
  have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<0.00005)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_ge_atTop 3000] with M hm hM
  simp only [Real.norm_eq_abs,Real.rpow_one,abs_of_nonneg (Real.log_natCast_nonneg _),
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)] at hm
  have ht := Real.log_natCast_nonneg M
  unfold groupPad
  linarith only [hm,Nat.ceil_lt_add_one (by positivity : 0 ≤ 10*Real.log M),
    show (3000:ℝ) ≤ M by exact_mod_cast hM]

end KacChapterSeven
