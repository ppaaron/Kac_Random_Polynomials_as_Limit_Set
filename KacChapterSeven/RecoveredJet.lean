import KacChapterSeven.Recovery

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

theorem recovered_close {q r : ℝ} (hq : 0 < q) (hr : q < r) (hr₁ : 1/2 < r) (hr₂ : r < 1) :
    ∀ᶠ K in atTop, ∀ n : ℕ, K ≤ n → n < 2*K →
      ∀ x y g : Path, gaussianMatch K n x g → signedRootPrefix n g →
        recovered K n (powerCount r K) x y → shortClose n (shortEnd q K) y g := by
  have hr' := hq.trans hr
  filter_upwards [short_cut_size hr₁ hr₂, short_allowance, short_before_cut hq hr,
    (powerCount_growth hr').eventually finite_pair_compare,eventually_ge_atTop 1]
    with K hcut hall hb hcomp hK n hn hn' x y g hG hg hy
  intro σ hσ t ht
  have hm : powerCount r K ≤ n := hcut.1.trans hn
  have hp : 0 ≤ t :=
    (Real.rpow_nonneg (Real.log_natCast_nonneg _) 0.95).trans ht.1
  have ht' : |t| ≤ gaussianFiniteCoreEndpoint (powerCount r K) := by
    rw [abs_of_nonneg hp]
    exact ht.2.trans hb
  have hcoeff (i : ℕ) (hi : i ≤ n) :
      |signedKacCoefficients σ y i| ≤ (powerCount r K:ℝ)+1 := by
    rw [signedKacCoefficients,abs_mul,abs_pow,hσ,one_pow,one_mul]
    exact hy.1 i hi
  have hgb (i : ℕ) (hi : i ≤ n) :
      |signedKacCoefficients σ g i| ≤ (powerCount r K:ℝ)+1 :=
    ((hg σ hσ).bound (hK.trans hn) i hi).trans (hcut.2.2 _ hn hn')
  have hU : 0 ≤ padU K := by unfold padU padScale; positivity
  have he : 0 < padScale K^4 := by unfold padScale; positivity
  have hE : 0 ≤ 3*padE K := by unfold padE; positivity
  have hd := kacSechEval_value_and_deriv_sub_le_of_affine_sqrt_prefix hp hU hE
    (recovered_prefix hm hG hy hσ)
  exact (hcomp n hm _ _ hgb hcoeff t ht' _ _ (inv_anti₀ he hcut.2.1) hd).mono (hall _ hn hn' t ht.1)

end KacChapterSeven
