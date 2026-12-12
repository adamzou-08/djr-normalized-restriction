import Mostly
import ClassBounds
import GridCosts
import GridCount
import WeightedBandsDual
import GridApply

/-! Pass from one-level events to a common event for both truncated classes.
The two upper bounds on large coordinates are charged once each. -/

namespace DJR.GridCosts
open Finset Real
noncomputable section
variable {m n : ℕ} {τ ξ A C₁ C₂ b p r h L ℓ : ℝ}

theorem band_cut_le_one (hh : 1 ≤ h) (hl : 1 ≤ ℓ) (hp : 0 < p) (hr : 0 < r) :
    bandCut p r h ℓ ≤ 1 := by
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hl
  have hh' := rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr (by positivity : 0 ≤ 1/p))
  have hl' := rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr (by positivity : 0 ≤ 1/r))
  exact (mul_le_of_le_one_left (rpow_pos_of_pos hℓ _).le hh').trans hl'

/-- Combine both uniform grid estimates and both tails with the correct
population-to-sample scaling for every n-subset on the common event. -/
theorem grid_join (Z₁ Z₂ : Set (Coords m)) (hm : 0 < m) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hl : L = log (exp 1 / ((n:ℝ)/m))) (hh : 1 ≤ h) (hnh : (n:ℝ) ≤ h^2)
    (hp : 2 < p) (hr : 1 < r) (hr2 : r < 2) (ht : 0 < τ) (ht' : τ < 1/4)
    (hx : 0 < ξ) (hc1 : 0 < C₁) (hc2 : 0 < C₂)
    (hA : gridBudget p r τ ξ C₁ C₂ ≤ A) (ha : 0 < A)
    (h1 : netBound Z₁ C₁ 1) (h2 : netBound Z₂ C₂ (((n:ℝ)/m)^ξ))
    (hs : ∀ z ∈ Z₁, ∑ i, ‖z i‖^2 ≤ ((n:ℝ)/m)^(-(1/4:ℝ)*(2-r)))
    (htail₁ : Mostly m n (exp (-(unionCost τ)*h*L)) (tailHolds Z₁ 1 A b p r h))
    (htail₂ : Mostly m n (exp (-(unionCost τ)*h*L)) (tailHolds Z₂ L A b p r h)) :
    Mostly m n (rate m n h 1) fun J =>
      (∀ z ∈ Z₁, BandGood J (fun i => ‖z i‖) p r h 1 τ A 0 (b^r*A^(1-r/p))) ∧
      (∀ z ∈ Z₂, BandGood J (fun i => ‖z i‖) p r h L τ A
        ((1+τ)*((J.card:ℝ)/m)) (b^r*A^(1-r/p))) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hL := log_density (div_pos hn0 hm0) ((div_le_one hm0).mpr (by exact_mod_cast hnm)) hl
  obtain ⟨N,hN,hcost⟩ := layer_count ht hh hL hnh hn1
  have hi := grid_apply Z₁ Z₂ hm hn hnm hl hh hnh hp hr hr2 ht ht' hx hc1 hc2 hA ha h1 h2 hs
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hi₁ : ∀ j, bandScale n τ j < bandCut p r h 1 → j < N :=
    fun j hj => hN j (hj.trans_le (band_cut_le_one hh le_rfl hp0 hr0))
  have hi₂ : ∀ j, bandScale n τ j < bandCut p r h L → j < N :=
    fun j hj => hN j (hj.trans_le (band_cut_le_one hh hL hp0 hr0))
  have hg₁ := Mostly.all_grid (exp_pos _).le hi₁ (fun j _ => (hi j).1)
  have hg₂ := Mostly.all_grid (exp_pos _).le hi₂ (fun j _ => (hi j).2)
  apply ((hg₁.both hg₂).both (htail₁.both htail₂)).weaken
  · unfold rate
    rw [← hl]
    exact le_trans (le_of_eq (by ring)) hcost
  · intro J hJ hboth
    obtain ⟨⟨hg1,hg2⟩,ht1,ht2⟩ := hboth
    constructor
    · intro z hz
      refine ⟨?_, ht1 z hz⟩
      rw [hJ]
      intro j hj
      rw [zero_mul, zero_add]
      exact hg1 j hj z hz
    · intro z hz
      refine ⟨?_, ht2 z hz⟩
      rw [hJ]
      exact fun j hj => hg2 j hj z hz

#print axioms grid_join
end
end DJR.GridCosts
