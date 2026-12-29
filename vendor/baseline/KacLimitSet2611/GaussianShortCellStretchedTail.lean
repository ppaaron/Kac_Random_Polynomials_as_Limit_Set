import KacLimitSet2611.GaussianShortCellTail
import KacLimitSet2611.GaussianSampleFactorAsymptotic
import KacLimitSet2611.GaussianEndpointParameters

/-! Stretched-exponential local Gaussian zero-count tails are summable
over all degrees and all short cells in a deterministic cover. -/
open Filter MeasureTheory Set
open scoped Topology BigOperators

namespace KacLimitSet2611

theorem exists_gaussian_shortCell_stretched_count_tail (L : ℝ)
    (hL : 0<L) (hL₁ : L≤1) :
    ∃ B > (0:ℝ), ∃ c > (0:ℝ), ∀ᶠ h : ℕ in atTop,
      ∀ a b : ℝ, a≤b → b-a≤L →
        gaussianCoefficientMeasure.real {ω | h≤gaussianIntervalZeroCount a b ω} ≤
          B*Real.exp (-c*((h:ℝ)*Real.sqrt (h:ℝ))) := by
  let R := (1+Real.tanh L)/2
  let q := Real.tanh L/R
  let C₀ := (Real.exp 2+1)/(2*L)
  let M := ∑' j : ℕ, ((j:ℝ)+1)*R^j
  let D := 2*(1+M)
  have htan₀ : 0<Real.tanh L := by simpa only [Real.tanh_zero] using real_tanh_strictMono hL
  have htan₁ := Real.tanh_lt_one L
  have hR : Real.tanh L<R := by unfold R; linarith
  have hR₁ : R<1 := by unfold R; linarith
  have hR₀ : 0<R := htan₀.trans hR
  have hq : 0<q := div_pos htan₀ hR₀
  have hq₁ : q<1 := (div_lt_one hR₀).mpr hR
  have hM : 0 ≤ M := tsum_nonneg (fun _ => by positivity)
  have hD : 0<D := by unfold D; positivity
  have hC₀ : 1≤C₀ := by
    unfold C₀
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hL₁,Real.one_le_exp (by norm_num : (0:ℝ)≤2)]
  obtain ⟨C,hC,htail⟩ := exists_gaussianShortCell_count_measureReal_le L R hL hL₁ hR hR₁
  let c := min ((-Real.log q)/4) 1
  have hc : 0<c := lt_min (div_pos (neg_pos.mpr (Real.log_neg hq hq₁)) (by norm_num)) zero_lt_one
  refine ⟨C+1,by positivity,c,hc,?_⟩
  filter_upwards [eventually_gaussian_sampleFactor_le_stretched_exp hC₀ hD hq hq₁,
    eventually_ge_atTop (1:ℕ)] with h hs hh a b hab hbl
  let x := (h:ℝ)
  let m := gaussianCellSampleCount h
  have hx : 1≤x := Nat.one_le_cast.mpr hh
  have hx₀ : 0≤x := zero_le_one.trans hx
  have hs' : (C₀*((m:ℝ)+1))^(m*m)*(D*x^2*q^h)^m ≤
      Real.exp (-((-Real.log q)/4)*(x*Real.sqrt x)) := hs
  have htail' := htail (x^2) (by nlinarith only [hx,mul_nonneg (sub_nonneg.mpr hx) hx₀])
    a b hab hbl h m
  change _ ≤ C*Real.exp (-(x^2))+(C₀*((m:ℝ)+1))^(m*m)
    *(2*(x^2*M*q^h))^m at htail'
  refine htail'.trans ?_
  have hxS : Real.sqrt x≤x := Real.sqrt_le_iff.mpr
    ⟨hx₀,by nlinarith only [mul_nonneg (sub_nonneg.mpr hx) hx₀]⟩
  have hE : Real.exp (-(x^2))≤Real.exp (-c*(x*Real.sqrt x)) := by
    apply Real.exp_le_exp.mpr
    have h₁ := mul_le_mul_of_nonneg_left hxS hx₀
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right ((-Real.log q)/4) 1)
      (mul_nonneg hx₀ (Real.sqrt_nonneg x))
    nlinarith only [h₁,h₂]
  have hS : (C₀*((m:ℝ)+1))^(m*m)*(2*(x^2*M*q^h))^m ≤
      Real.exp (-c*(x*Real.sqrt x)) := by
    calc
      _ ≤ (C₀*((m:ℝ)+1))^(m*m)*(D*x^2*q^h)^m := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        have h := mul_le_mul_of_nonneg_right (show (2:ℝ)*M≤D by unfold D; linarith)
          (mul_nonneg (sq_nonneg x) (pow_nonneg hq.le h))
        nlinarith only [h]
      _ ≤ Real.exp (-((-Real.log q)/4)*(x*Real.sqrt x)) := hs'
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right (min_le_left ((-Real.log q)/4) 1)
          (mul_nonneg hx₀ (Real.sqrt_nonneg x))
        simpa only [neg_mul] using neg_le_neg h
  exact (add_le_add (mul_le_mul_of_nonneg_left hE hC) hS).trans_eq (by ring)

noncomputable def gaussianMainCellRootThreshold (n : ℕ) : ℕ :=
  ⌈(Real.log ((n:ℝ)+1))^(3/4:ℝ)⌉₊

theorem tendsto_gaussianMainCellRootThreshold_atTop :
    Tendsto gaussianMainCellRootThreshold atTop atTop := by
  apply tendsto_atTop.mpr
  intro N
  have h := (tendsto_rpow_atTop (show (0:ℝ)<3/4 by norm_num)).comp tendsto_log_degree_succ_atTop
  filter_upwards [h.eventually (eventually_ge_atTop (N:ℝ))] with n hn
  exact Nat.cast_le.mp (hn.trans (Nat.le_ceil _))

theorem eventually_exp_neg_gaussianMainCellRootThreshold_le_inv_power {c : ℝ} (hc : 0<c) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      Real.exp (-c*((gaussianMainCellRootThreshold n:ℝ)*
        Real.sqrt (gaussianMainCellRootThreshold n:ℝ))) ≤ ((((n:ℝ)+1)^p)⁻¹) := by
  have h := (tendsto_rpow_atTop (show (0:ℝ)<1/8 by norm_num)).comp tendsto_log_degree_succ_atTop
  filter_upwards [h.eventually (eventually_ge_atTop ((p:ℝ)/c)),
    tendsto_log_degree_succ_atTop.eventually (eventually_gt_atTop 0)] with n hn hn₀
  let L := Real.log ((n:ℝ)+1)
  let H := (gaussianMainCellRootThreshold n:ℝ)
  have hL : 0<L := hn₀
  have hH : L^(3/4:ℝ)≤H := Nat.le_ceil _
  have hs : L^(3/8:ℝ)≤Real.sqrt H := by
    have h := Real.sqrt_le_sqrt hH
    rw [Real.sqrt_eq_rpow,←Real.rpow_mul hL.le] at h
    norm_num at h
    exact h
  have hM : L*L^(1/8:ℝ)≤H*Real.sqrt H := by
    have h := mul_le_mul hH hs (Real.rpow_nonneg hL.le _) (Nat.cast_nonneg _)
    rw [←Real.rpow_add hL] at h
    have he : L*L^(1/8:ℝ)=L^((3/4:ℝ)+(3/8:ℝ)) := by
      conv_lhs => lhs; rw [←Real.rpow_one L]
      rw [←Real.rpow_add hL]
      congr 1
      norm_num
    rwa [he]
  have hA : (p:ℝ)≤c*L^(1/8:ℝ) := by
    have h := (div_le_iff₀ hc).mp hn
    simpa only [L,mul_comm] using h
  have hB : (p:ℝ)*L≤c*(H*Real.sqrt H) := by
    exact (mul_le_mul_of_nonneg_right hA hL.le).trans
      ((by ring : c*L^(1/8:ℝ)*L=c*(L*L^(1/8:ℝ))).le.trans
        (mul_le_mul_of_nonneg_left hM hc.le))
  change Real.exp (-c*(H*Real.sqrt H)) ≤ _
  calc
    _ ≤ Real.exp (-((p:ℝ)*L)) := Real.exp_le_exp.mpr (by linarith only [hB])
    _ = _ := by rw [Real.exp_neg,Real.exp_nat_mul (n:=p),show Real.exp L=(n:ℝ)+1 from
        Real.exp_log (by positivity)]

end KacLimitSet2611

