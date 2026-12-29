import KacFiniteMomentLimitSet.CompactDeletedRootBudget

set_option autoImplicit false

open Filter
open scoped Topology

namespace KacFiniteMomentLimitSet

set_option maxHeartbeats 1600000 in
theorem compactDeletedRootBudget_div_tendsto
    {ι : Type*} {l : Filter ι} (T L : ι → ℝ) (k V ℓ : ι → ℕ)
    (hT : Tendsto T l atTop) (hL : ∀ᶠ i in l, 0 < L i)
    (hLogL : Tendsto (fun i => Real.log (L i) / T i) l (𝓝 0))
    (hk : Tendsto (fun i => (k i : ℝ) / T i) l (𝓝 0))
    (hEntropy : Tendsto (fun i => (((k i : ℝ) + 1) * Real.log ((k i : ℝ) + 2)) / T i) l (𝓝 0))
    (hPrefix : Tendsto (fun i => Real.log ((k i : ℝ) + (V i : ℝ) + 1) / T i) l (𝓝 0))
    {a b c r : ℝ} (hb : 0 < b)
    (hℓ : Tendsto (fun i => (ℓ i : ℝ) / T i) l (𝓝 a)) :
    Tendsto (fun i => compactDeletedRootBudget (L i) b c r (k i) (V i) (ℓ i) / T i) l
      (𝓝 (a * (1 + (-Real.log (1 - Real.exp (-c))) / (-Real.log (r / Real.exp (-2 * c)))))) := by
  let D := -Real.log (r / Real.exp (-2 * c))
  let G := -Real.log (1 - Real.exp (-c))
  have hOne : Tendsto (fun i => (1 : ℝ) / T i) l (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have hLogb : Tendsto (fun i => Real.log b / T i) l (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have hC : Tendsto (fun i => c / T i) l (𝓝 0) := tendsto_const_nhds.div_atTop hT
  have hKplus : Tendsto (fun i => ((k i : ℝ) + 1) / T i) l (𝓝 0) := by
    simpa only [add_div, zero_add] using hk.add hOne
  have hLplus : Tendsto (fun i => ((ℓ i : ℝ) + 1) / T i) l (𝓝 a) := by
    simpa only [add_div, add_zero] using hℓ.add hOne
  let N (i : ι) := Real.log (L i) / T i - Real.log b / T i +
    Real.log ((k i : ℝ) + (V i : ℝ) + 1) / T i +
    (((k i : ℝ) + 1) * Real.log ((k i : ℝ) + 2)) / T i +
    (((k i : ℝ) + 1) / T i) * |Real.log c| + c / T i +
    (((ℓ i : ℝ) + 1) / T i) * G
  have hN : Tendsto N l (𝓝 (a * G)) := by
    have h := (((((hLogL.sub hLogb).add hPrefix).add hEntropy).add
      (hKplus.mul_const |Real.log c|)).add hC).add (hLplus.mul_const G)
    simpa only [N, sub_zero, zero_add, zero_mul, add_zero] using h
  have hFinal := (hk.add hℓ).add (hN.div_const D)
  have hEq : ∀ᶠ i in l, (k i : ℝ) / T i + (ℓ i : ℝ) / T i + N i / D =
      compactDeletedRootBudget (L i) b c r (k i) (V i) (ℓ i) / T i := by
    filter_upwards [hL] with i hLi
    dsimp only [N, D, G, compactDeletedRootBudget]
    rw [Real.log_mul (div_ne_zero hLi.ne' hb.ne') (by positivity : (k i : ℝ) + (V i : ℝ) + 1 ≠ 0),
      Real.log_div hLi.ne' hb.ne']
    ring
  have h := hFinal.congr' hEq
  convert h using 1
  dsimp only [D, G]
  ring

end KacFiniteMomentLimitSet
