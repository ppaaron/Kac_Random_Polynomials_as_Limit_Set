import Mathlib

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal Real

noncomputable section
namespace KacChapterSeven

/-- The common law conditions. Failure of integrability of the square means
infinite second moment. A real Bochner integral alone cannot express this. -/
def HeavyLaw (ν : Measure ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ ν ≪ volume ∧ Integrable (fun x : ℝ => x) ν ∧
    (∫ x : ℝ, x ∂ν) = 0 ∧ ¬ Integrable (fun x : ℝ => x ^ 2) ν

/-- The paper's index s is k+1 throughout the first and third constructions. -/
def scale : ℕ → ℝ
  | 0 => 2
  | k+1 => Real.exp (Real.exp (scale k))

def alpha : ℝ := 1 / 4000

def symmetricPart (a : ℝ) : Measure ℝ :=
  (volume.restrict (Icc (-a) a)).withDensity
    (fun x => ENNReal.ofReal ((1 + |x|) ^ (-(1 + alpha))))

def positivePart (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (Real.exp (-2 * a)) • (volume.restrict (Ioo 0 (Real.exp a)))

/-- Unnormalised layer measure, with the two summands of the specified density. -/
def outwardLayer (k : ℕ) : Measure ℝ :=
  ENNReal.ofReal (scale k)⁻¹ • (symmetricPart (scale k) + positivePart (scale k))

def rawOutward : Measure ℝ := Measure.sum outwardLayer

def outwardY : Measure ℝ := (rawOutward univ)⁻¹ • rawOutward

def outwardLaw : Measure ℝ :=
  outwardY.map (fun x => x - ∫ y, y ∂outwardY)

/-- The (zero-based) first index of the cluster with k+1 ordinary layers.
One further layer balances the mean. -/
def firstLayer : ℕ → ℕ
  | 0 => 0
  | k+1 => firstLayer k + (k+1) + 1

/-- For each layer, take an independent Bernoulli and a uniform variable.
Lebesgue measure on [1,2] already has mass one. -/
def markLaw (m : ℝ) : Measure (ℝ × ℝ) :=
  ((ENNReal.ofReal (1 / m) • Measure.dirac (1 : ℝ)) +
   (ENNReal.ofReal (1 - 1 / m) • Measure.dirac (0 : ℝ))).prod
    (volume.restrict (Icc (1 : ℝ) 2))

abbrev MarkSpace := ℝ × (ℕ → ℝ × ℝ)

def markSpaceLaw (m : ℕ → ℝ) : Measure MarkSpace :=
  (gaussianReal 0 1).prod (Measure.infinitePi (fun i => markLaw (m i)))

def markTerm (b : ℕ → ℝ) (w : MarkSpace) (i : ℕ) : ℝ :=
  b i * (w.2 i).1 * (w.2 i).2

def prefixSD (m b : ℕ → ℝ) (r : ℕ) : ℝ :=
  Real.sqrt (variance (fun w : MarkSpace => w.1 + ∑ i ∈ Finset.range r, markTerm b w i)
    (markSpaceLaw m))

def InwardParameters (L : ℝ) (m b : ℕ → ℝ) : Prop :=
  m 0 = Real.exp 4.1 ∧ ∀ k : ℕ,
    let r := firstLayer k
    let t := r + (k+1)
    (∀ j : ℕ, j ≤ k+1 → m (r+j) = m r * Real.exp (4.1 * j)) ∧
    m (t+1) = m t * Real.exp (4 * L * ((k : ℝ)+1)) ∧
    (∀ j : ℕ, j < k+1 → b (r+j) =
      (-Real.exp L)^j * Real.exp L * prefixSD m b r * Real.sqrt (m r)) ∧
    b t = -(m t) * ∑ i ∈ Finset.Ico r t, b i / m i

def inwardLaw (m b : ℕ → ℝ) : Measure ℝ :=
  (markSpaceLaw m).map (fun w => w.1 + ∑' i, markTerm b w i)

def SparseParameters (h L : ℕ → ℝ) : Prop :=
  (∀ s : ℕ, 0 < h s ∧ h s ≤ 1 ∧ (2:ℝ)^(s+1) ≤ L s) ∧
  Tendsto (fun n => ∑ s ∈ Finset.range n, h s) atTop atTop

def layerLaw (h L : ℝ) : Measure ℝ :=
  ENNReal.ofReal (h / (2 * L^2)) • Measure.dirac L +
  ENNReal.ofReal (h / (2 * L^2)) • Measure.dirac (-L) +
  ENNReal.ofReal (1 - h / L^2) • Measure.dirac (0 : ℝ)

abbrev LayerSpace := ℝ × (ℕ → ℝ)

def layerSpaceLaw (h L : ℕ → ℝ) : Measure LayerSpace :=
  (gaussianReal 0 1).prod (Measure.infinitePi (fun s => layerLaw (h s) (L s)))

def sparseLaw (h L : ℕ → ℝ) : Measure ℝ :=
  (layerSpaceLaw h L).map (fun w => w.1 + ∑' s, w.2 s)

def SmoothSymmetric (ν : Measure ℝ) : Prop :=
  ν.map (fun x => -x) = ν ∧
  (∃ f : ℝ → ℝ, ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f ∧ (∀ x, 0 ≤ f x) ∧
    ν = volume.withDensity (fun x => ENNReal.ofReal (f x))) ∧
  ∀ p : ℝ, 0 < p → p < 2 → Integrable (fun x : ℝ => |x| ^ p) ν

end KacChapterSeven
