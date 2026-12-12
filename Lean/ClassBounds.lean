import WeightedBands
import DJRProblem
namespace DJR
open Finset Real
noncomputable section
abbrev Coords (m : ℕ) := Fin m → ℂ
def netBound {m : ℕ} (Z : Set (Coords m)) (C R : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ T : Finset (Coords m), T.Nonempty ∧
    (↑T : Set (Coords m)) ⊆ Z ∧
    log T.card ≤ C*(R/u)^2 * log (exp 1 + (m:ℝ) * (u/R)^2) ∧
    ∀ z ∈ Z, ∃ y ∈ T, dist z y ≤ u

def portion {m : ℕ} (z : Coords m) (J : Finset (Fin m)) (r : ℝ) : ℝ :=
  ∑ i ∈ J, ‖z i‖ ^ r

def smallSets {m : ℕ} (Z : Set (Coords m)) (b p r : ℝ) : Prop :=
  ∀ z ∈ Z, ∀ S : Finset (Fin m), portion z S r ≤ b^r * (S.card:ℝ)^(1-r/p)

def bandsHold {m : ℕ} (Z : Set (Coords m)) (n : ℕ) (τ α ℓ A p r h : ℝ)
    (J : Finset (Fin m)) : Prop :=
  ∀ z ∈ Z, ∀ j : ℕ, bandScale n τ j < bandCut p r h ℓ →
    hits J (fun i => ‖z i‖) (bandScale n τ j) ≤
      α * hits univ (fun i => ‖z i‖) ((1-2*τ)*bandScale n τ j) +
      A*((1+(j:ℝ))/(bandScale n τ j)^2+h*ℓ)

def tailHolds {m : ℕ} (Z : Set (Coords m)) (ℓ A b p r h : ℝ) (J : Finset (Fin m)) : Prop :=
  ∀ z ∈ Z, (∑ i ∈ J with bandCut p r h ℓ < ‖z i‖, ‖z i‖^r) ≤
    (b^r * A^(1-r/p))*h^(1-r/p)

end
end DJR
