import KacChapterSeven.PrefixError

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open Polynomial KacLimitSet2611

def GroupData {ι : Type} (m b : Path) (L : ℝ) (i n r T : ℕ) (S : Finset ℝ) (l : ℝ → ℝ)
    (F : Finset ι) (q : ι → ℝ) (Q B C : ℝ) (z : GapWorld) :=
  ∀ σ : ℝ, |σ| = 1 →
    let x : Path := fun j => σ^j*gapPoints L n b z j
    GroupControl (m i) L |b i| Q B n r x S l (filterPoly F q) ∧
    GroupControl (m i) L |b i| Q C n r (x - samplePrefix b L n T σ z) S l (filterPoly F q)

theorem PrefixPicks.sub {m b : Path} {L w A : ℝ} {n T : ℕ} {l : ℝ → ℝ}
    {S V : Finset ℝ} {idx : ℝ → ℕ × ℕ} {E : Set GapWorld}
    (h : PrefixPicks m b L n T w A l S idx E) (hv : V ⊆ S) :
    PrefixPicks m b L n T w A l V idx E :=
  ⟨fun _ hh => h.live _ (hv hh),fun _ hh => h.layer _ (hv hh),fun _ hh => h.degree _ (hv hh),
    fun _ hh => h.position _ (hv hh),fun _ hh => h.height _ (hv hh),fun _ hh => h.present _ (hv hh)⟩

theorem LargeTest.exception {S : Finset ℝ} {l : ℝ → ℝ} {n M r N p k J t T i : ℕ}
    {L Q Y a b' h B H D C : ℝ} {ι : Type} {F : Finset ι} {q : ι → ℝ} {m b : Path}
    (u : LargeTest S l M r N p k J L Q Y a b' h B H D)
    (hp : InwardParameters L m b) (hL : 30 ≤ L) (hh : 0 < gapTrim n) (hA : 0 < |b i|)
    (ht : F.card ≤ r/10) (hq : ∀ j ∈ F, 0 ≤ q j)
    (hd : (2*p+1)*H + 4 ≤ D/2) (hc : C+p*Real.log (1+2*Y) ≤ -D)
    {idx : ℝ → ℕ × ℕ} {E : Set GapWorld}
    (ha : PrefixPicks m b L n T (m i) |b i| l S idx E)
    (he : MeasurableSet E) (hf : AfterStable t E) (hi : ∀ y ∈ S, t ≤ (idx y).1)
    (R : Measure GapArray) [IsProbabilityMeasure R] :
    ∃ W, LayerEvent ((R.prod (tableLaw m)).restrict E) t T W
      (N*(2*Real.exp (-(p*D/2)))) ∧
      ∀ z : GapWorld, z ∉ W → GroupData m b L i n r T S l F q Q B C z →
        groupCount m L M n i (gapPoints L n b z) < r := by
  obtain ⟨U,hu,hu',hv⟩ := u.choose ht hq
  choose! V hV using hv
  have hw := test_sweep_bound (idx:=fun _ => idx)
    (fun s hs => ha.sub (hV s hs).mem) hp hL hh hA u.mesh.width.le
    (fun x hx => (u.mesh.bounds x hx).1) hV u.loss hd R he hf
    (fun s hs y hy => hi y ((hV s hs).mem hy))
  have hj : ((testCenters h N).card:ℝ) ≤ N :=
    Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range N))
  refine ⟨_,hw.mono (mul_le_mul_of_nonneg_right hj (by positivity)),?_⟩
  have hm : 0 < m i := lt_of_lt_of_le (by norm_num) (all_scales hp (by linarith) i)
  have hg := u.degree
  have hdf := (filterPoly_degree F q).trans ht
  have hdu := (filterPoly_degree U id).trans hu'
  have hj' := natDegree_mul_le (p:=filterPoly F q) (q:=filterPoly U id)
  have hne := (u.mesh.degree (by omega : (filterPoly F q).natDegree+U.card ≤ r)
    (filterPoly_ne hq) hu).2
  intro z hz hg'
  have hs (σ : ℝ) (hσ : |σ| = 1) (hσ' : σ ∈ ({1,-1} : Finset ℝ)) :
      sideRoots (gapPoints L n b z) n σ (groupBand m L M i) < r := by
    unfold sideRoots
    rw [Nat.cast_lt]
    by_contra! hn
    obtain ⟨s,hs,hw'⟩ := u.small_values ht hq hu hu' hm hA.le (hg' σ hσ).1 hn
    obtain hmem := (hV s hs).mem
    have hy := (hV s hs).2.1
    have ht' := (hw' (V s) hmem hy).transfer (hg' σ hσ).2 u.mesh
      (by omega) hne (dvd_mul_right _ _) (u.grid.mem hs).2.1 hmem hy hA.le hc
    apply hz
    exact mem_iUnion₂.mpr ⟨s,hs,mem_iUnion₂.mpr ⟨σ,hσ',mem_iInter₂.mpr ht'⟩⟩
  exact max_lt (hs 1 (by norm_num) (by simp)) (hs (-1) (by norm_num) (by simp))

end KacChapterSeven
