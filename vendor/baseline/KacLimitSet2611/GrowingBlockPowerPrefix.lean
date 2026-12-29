import KacLimitSet2611.WeakGrowingBlockSchedule
import KacLimitSet2611.FiniteBlockErrorMoments
import KacLimitSet2611.KacIntervalParity

/-! Join complete block errors and the single remaining partial block,
using polynomial coefficient envelopes in both marginals. -/
open Filter Finset
open scoped BigOperators

namespace KacLimitSet2611

theorem exists_global_power_bound_of_eventually {f : ℕ → ℝ} {a B : ℝ} (ha : 0≤a) (hB : 0≤B)
    (hb : ∀ᶠ n : ℕ in atTop, |f n| ≤ B*((n:ℝ)+1)^a) :
    ∃ C > (0:ℝ), ∀ n : ℕ, |f n| ≤ C*((n:ℝ)+1)^a := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let D := ∑ j∈range N, |f j|
  have hD : 0≤D := sum_nonneg (fun _ _ => abs_nonneg _)
  let C := 1+B+D
  have hC : 0<C := by dsimp [C]; linarith
  refine ⟨C,hC,?_⟩
  intro n
  have hw : 1 ≤ ((n:ℝ)+1)^a := by
    have hN₁ : 1 ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hN₁ ha
  by_cases hn : n < N
  · have hd : |f n| ≤ D := Finset.single_le_sum (f:=fun j => |f j|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr hn)
    exact (hd.trans (by dsimp [C]; linarith only [hB])).trans
      (le_mul_of_one_le_right hC.le hw)
  · exact (hN n (le_of_not_gt hn)).trans
      (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith only [hD]) (zero_le_one.trans hw))

theorem exists_power_prefix_bound_of_complete_blocks
    {ρ τ a A B : ℝ} (hρ : 0≤ρ) (hτ : 0≤τ) (ha : ρ+τ≤a) (hA : 0≤A) (hB : 0≤B)
    (x g : ∀ k, Fin (weakCouplingBlockLength ρ k) → ℝ)
    (hx : ∀ i, |concatenateGrowingBlocks (weakCouplingBlockLength_pos ρ) x i|≤A*((i:ℝ)+1)^τ)
    (hg : ∀ i, |concatenateGrowingBlocks (weakCouplingBlockLength_pos ρ) g i|≤B*((i:ℝ)+1)^τ)
    (hblock : ∀ᶠ n : ℕ in atTop,
      |∑ i∈range (growingBlockCoordinate (weakCouplingBlockLength_pos ρ) n).1,
        finiteBlockTotalError (x i,g i)| ≤ 2*(n:ℝ)^a) :
    ∃ C > (0:ℝ), ∀ n : ℕ,
      |kacSignedPrefixDifference (concatenateGrowingBlocks (weakCouplingBlockLength_pos ρ) x)
        (concatenateGrowingBlocks (weakCouplingBlockLength_pos ρ) g) 1 n|≤C*((n:ℝ)+1)^a := by
  let d := weakCouplingBlockLength ρ
  let hd := weakCouplingBlockLength_pos ρ
  let W (i : ℕ) (j : Fin (d i)) := x i j-g i j
  have ha₀ : 0≤a := (add_nonneg hρ hτ).trans ha
  apply exists_global_power_bound_of_eventually ha₀
    (B:=2+2*(A+B)) (by positivity)
  filter_upwards [hblock] with n hblockN
  have hM : 0≤(A+B)*((n:ℝ)+1)^τ := by positivity
  have hdiff (j : ℕ) (hj : j<n) :
      |concatenateGrowingBlocks hd W j| ≤ (A+B)*((n:ℝ)+1)^τ := by
    change |concatenateGrowingBlocks hd x j-concatenateGrowingBlocks hd g j| ≤ _
    have hp : ((j:ℝ)+1)^τ ≤ ((n:ℝ)+1)^τ :=
      Real.rpow_le_rpow (by positivity) (add_le_add_left (Nat.cast_le.mpr hj.le) 1) hτ
    calc
      _ ≤ |concatenateGrowingBlocks hd x j|+|concatenateGrowingBlocks hd g j| := abs_sub _ _
      _ ≤ A*((n:ℝ)+1)^τ+B*((n:ℝ)+1)^τ := add_le_add
        ((hx j).trans (mul_le_mul_of_nonneg_left hp hA)) ((hg j).trans (mul_le_mul_of_nonneg_left hp hB))
      _ = _ := by ring
  have hPart := abs_growingBlockPrefix_le hd W hM hdiff
  let k := (growingBlockCoordinate hd n).1
  have hL : (d k:ℝ) ≤ 2*((n:ℝ)+1)^ρ := (weakCouplingBlockLength_bounds hρ k).2.trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (add_le_add_left (Nat.cast_le.mpr (growingBlockCoordinate_le_self hd n)) 1) hρ) (by norm_num))
  have hPart' : |growingBlockPrefix hd W n| ≤ 2*(A+B)*((n:ℝ)+1)^a := by
    apply hPart.trans
    calc
      _ ≤ (2*((n:ℝ)+1)^ρ)*((A+B)*((n:ℝ)+1)^τ) := mul_le_mul_of_nonneg_right hL hM
      _ = 2*(A+B)*((n:ℝ)+1)^(ρ+τ) := by rw [Real.rpow_add (by positivity)]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_left (Nat.cast_nonneg _)) ha) (by positivity)
  have hsum : |∑ i∈range k,finiteBlockTotalError (x i,g i)| ≤ 2*((n:ℝ)+1)^a :=
    hblockN.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one) ha₀) (by norm_num))
  simp only [kacSignedPrefixDifference,one_pow,one_mul]
  change |∑ i∈range n, concatenateGrowingBlocks hd W i| ≤ _
  rw [sum_range_concatenateGrowingBlocks hd W]
  exact (abs_add_le _ _).trans ((add_le_add hsum hPart').trans_eq (by ring))

end KacLimitSet2611

