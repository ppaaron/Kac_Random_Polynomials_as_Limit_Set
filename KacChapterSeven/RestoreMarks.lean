import KacChapterSeven.EdgeProbability

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

open KacLimitSet2611

def markAmplitude (w y : ℝ) := (w/y)^(3999+1)

def restoreOne (w m Y z u : ℝ) :=
  (if z ≤ w then u*(markAmplitude w z-1) else Y)-m

def restored (w m : ℝ) (Y : Path) (v : Path × Path) : Path :=
  fun i => restoreOne w m (Y i) (v.1 i) (v.2 i)

def injected (w : ℝ) (v : Path × Path) : Path :=
  fun i => if v.1 i ≤ w then v.2 i * markAmplitude w (v.1 i) else 0

def correction (w : ℝ) (Y : Path) (v : Path × Path) : Path :=
  fun i => if v.1 i ≤ w then -(Y i + v.2 i) else 0

def markPoint (p : ℝ) := (1-p)^(3999+1)

theorem markPoint_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    0 < markPoint p ∧ markPoint p ≤ 1-p ∧ 1-4000*p ≤ markPoint p := by
  have h := sub_pos.mpr hp'
  refine ⟨pow_pos h _,?_,?_⟩
  · simpa only [pow_one] using pow_le_pow_of_le_one h.le (sub_le_self _ hp.le)
      (by decide : 1 ≤ 3999+1)
  · have hv := one_add_mul_le_pow (by linarith : -2 ≤ -p) (3999+1)
    push_cast at hv
    change _ ≤ (1-p)^(3999+1)
    rw [sub_eq_add_neg (1:ℝ) p]
    apply le_trans _ hv
    exact le_of_eq (by ring)

theorem restored_split (w m : ℝ) (Y : Path) (v : Path × Path) (i : ℕ) :
    restored w m Y v i = (Y i - m) + correction w Y v i + injected w v i := by
  unfold restored restoreOne correction injected
  split_ifs <;> ring

theorem measurable_restore (w m : ℝ) :
    Measurable (fun x : Path × (Path × Path) => restored w m x.1 x.2) := by
  apply measurable_pi_lambda
  intro i
  unfold restored restoreOne markAmplitude
  exact (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (by fun_prop) (by fun_prop)).sub_const _

theorem injected_term (p w σ : ℝ) (x u : Path) (i : ℕ) (hi : x i ≤ w) :
    injected w (x,u) i * (σ * markPoint p)^i =
      (σ^i * u i) * markAmplitude w (raceTime (geoRate p) i x) := by
  rw [injected,if_pos hi,mul_pow,markPoint,←pow_mul,Nat.mul_comm,pow_mul]
  change u i * markAmplitude w (x i) * (σ^i * (geoRate p i)^(3999+1)) = _
  unfold markAmplitude raceTime
  rw [div_div_eq_mul_div, mul_div_right_comm, mul_pow]
  ac_rfl

end KacChapterSeven
