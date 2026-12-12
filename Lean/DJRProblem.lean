import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Powerset
import Mathlib.Analysis.Complex.Basic

/-! Integral formulation. A least nonnegative admissible constant is exactly
the normalized restriction constant. Subsystems are normalized by their own size. -/
namespace DJR
open MeasureTheory Finset
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

def Bound (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (J : Finset (Fin m)) (p K : ℝ) : Prop :=
  ∀ a : Fin m → ℂ, (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ≤
    (K * (J.card : ℝ)^(1/2-1/p))^p * (∑ i ∈ J, ‖a i‖ ^ p)

def IsKStar (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (J : Finset (Fin m)) (p K : ℝ) : Prop :=
  IsLeast {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k} K

structure System (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (b : ℝ) : Prop where
  measurable : ∀ i, AEStronglyMeasurable (φ i) μ
  bounded : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b
  ortho : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0

/-- Probability of exceptions at most a given real number, on the uniform n-subsets. -/
def Mostly (m n : ℕ) (α : ℝ) (P : Finset (Fin m) → Prop) : Prop :=
  ∃ E : Finset (Finset (Fin m)), E ⊆ (univ : Finset (Fin m)).powersetCard n ∧
    (E.card : ℝ) / (m.choose n : ℝ) ≤ α ∧
    ∀ J ∈ (univ : Finset (Fin m)).powersetCard n, J ∉ E → P J

def rate (m n : ℕ) (h c : ℝ) : ℝ :=
  Real.exp (-c * h * Real.log (Real.exp 1 / ((n:ℝ) / m)))

/-- The upper tail (A), with an admissible population bound K. -/
def Upper (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (p ε C c : ℝ) : Prop :=
  ∀ (K : ℝ), 0 ≤ K → Bound μ φ univ p K →
  ∀ n : ℕ, 1 ≤ n → n ≤ m → ∀ h : ℝ, Real.sqrt n ≤ h → h ≤ n →
    Mostly m n (rate m n h c) fun J =>
      Bound μ φ J p ((1+ε)*Real.sqrt ((n:ℝ)/m)*K + C*(h/Real.sqrt n)^(1-2/p))

def targetSize (m : ℕ) (q p K : ℝ) : ℝ := ((m:ℝ)/K^2)^(q/p)

end
end DJR
