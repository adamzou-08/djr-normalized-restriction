import ClassBounds
import GridCosts
import GridCount
import SampleTailNet

/-! The two one-level estimates in (I), including the choice of constants
which absorbs the size of each of the two intrinsic nets. -/
namespace DJR.GridCosts
open Finset Real
noncomputable section

variable {m n : ℕ} {h L τ ξ p r C₁ C₂ A δ u : ℝ}

def gridBudget (_p _r τ ξ C₁ C₂ : ℝ) : ℝ :=
  max (4 * exp 1 * exp (1/2))
    (max (2 * max (C₁ * gridConstant τ 0) (unionCost τ))
         (max (C₂ * gridConstant τ ξ * weight (2*ξ) 1) (unionCost τ) / log (1+τ)))

theorem gridBudget_pos (p r τ ξ C₁ C₂ : ℝ) : 0 < gridBudget p r τ ξ C₁ C₂ :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem grid_hits (z : Coords m) (hu : 0 < u) (ht' : τ < 1/4) :
    hits univ (fun i => ‖z i‖) ((1-τ)*u) ≤ 4 * (∑ i, ‖z i‖^2) / u^2 := by
  let S := univ.filter fun i => (1-τ)*u < ‖z i‖
  have h1 : (S.card:ℝ) * (u/2)^2 ≤ ∑ i ∈ S, ‖z i‖^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) ?_ 2
    have hi' := (mem_filter.mp hi).2
    linarith [mul_le_mul_of_nonneg_right ht'.le hu.le]
  have h2 : (S.card:ℝ) * (u/2)^2 ≤ ∑ i, ‖z i‖^2 :=
    h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _))
  change (S.card:ℝ) ≤ _
  exact (le_div_iff₀ (by positivity : 0 < u^2)).mpr (by linarith)

theorem hits_base (z : Coords m) (hu : 0 < u) (ht' : τ < 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (hh : 1 ≤ h) (hr : 1 < r) (hA : 4 * exp 1 * exp (1/2) ≤ A)
    (hs : ∑ i, ‖z i‖^2 ≤ δ^(-(1/4:ℝ)*(2-r))) (j : ℕ) :
    exp 1 * δ * hits univ (fun i => ‖z i‖) ((1-τ)*u) ≤
      exp (-(L/2)) * (A*((1+(j:ℝ))/u^2+h*1)) := by
  have ha : 0 ≤ A := le_trans (by positivity) hA
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hdb := grid_base (show (1/4:ℝ)*(2-r) ≤ 1/2 by linarith) hδ hδ' hl
  rw [← neg_mul, neg_div] at hdb
  have hx : 1/u^2 ≤ (1+(j:ℝ))/u^2+h*1 := by
    exact le_trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (Nat.cast_nonneg j)) (sq_nonneg u))
      (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ exp 1 * δ * (4 * δ^(-(1/4:ℝ)*(2-r)) / u^2) :=
      mul_le_mul_of_nonneg_left ((grid_hits z hu ht').trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
          (sq_nonneg _))) (by positivity)
    _ = 4 * exp 1 * (δ * δ^(-(1/4:ℝ)*(2-r))) * (1/u^2) := by ring
    _ ≤ 4 * exp 1 * (exp (1/2) * exp (-(L/2))) * (1/u^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdb (by positivity)) (by positivity)
    _ = exp (-(L/2)) * (4 * exp 1 * exp (1/2) * (1/u^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hA hx (by positivity) ha) (exp_pos _).le

theorem cost_first {N : ℝ} (j : ℕ)
    (hL : 1 ≤ L) (hh : 1 ≤ h)
    (hA : 2 * max (C₁ * gridConstant τ 0) (unionCost τ) ≤ A)
    (hN : N ≤ C₁ * (gridConstant τ 0 * (1 + (j:ℝ)) * (1/u^2) * L)) :
    N - L/2 * (A*((1+(j:ℝ))/u^2+h*1)) ≤ -(unionCost τ)*h*L := by
  have h1 : C₁ * gridConstant τ 0 ≤ A/2 := by
    linarith [le_max_left (C₁ * gridConstant τ 0) (unionCost τ)]
  have h2 : unionCost τ ≤ A/2 := by
    linarith [le_max_right (C₁ * gridConstant τ 0) (unionCost τ)]
  have hL0 := zero_lt_one.trans_le hL
  have hh0 := zero_lt_one.trans_le hh
  have hx := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1+(j:ℝ))*(1/u^2)*L by positivity)
  have hy := mul_le_mul_of_nonneg_right h2 (show 0 ≤ h*L by positivity)
  rw [show (1+(j:ℝ))/u^2 = (1+j) * (1/u^2) by ring]; linarith

theorem cost_second {N : ℝ} (j : ℕ)
    (hL : 1 ≤ L) (hh : 1 ≤ h) (ht : 0 < τ)
    (hA : max (C₂ * gridConstant τ ξ * weight (2*ξ) 1) (unionCost τ) / log (1+τ) ≤ A)
    (hN : N ≤ C₂ * (gridConstant τ ξ * weight (2*ξ) 1 * (1+(j:ℝ)) * (1/u^2))) :
    N - log (1+τ) * (A*((1+(j:ℝ))/u^2+h*L)) ≤ -(unionCost τ)*h*L := by
  have hm := (div_le_iff₀ (log_pos (show 1 < 1+τ by linarith))).mp hA
  obtain ⟨h1,h2⟩ := max_le_iff.mp hm
  have hL0 := zero_lt_one.trans_le hL
  have hh0 := zero_lt_one.trans_le hh
  have hx := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1+(j:ℝ))*(1/u^2) by positivity)
  have hy := mul_le_mul_of_nonneg_right h2 (show 0 ≤ h*L by positivity)
  rw [show (1+(j:ℝ))/u^2 = (1+j) * (1/u^2) by ring]; linarith

/-- The two estimates on one mesh level, each one uniform over the class.
The right-hand side in the second class retains the count for z itself. -/
theorem grid_apply (Z₁ Z₂ : Set (Coords m)) (hm : 0 < m) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hl : L = log (exp 1 / ((n:ℝ)/m))) (hh : 1 ≤ h) (_hnh : (n:ℝ) ≤ h^2)
    (_hp : 2 < p) (hr : 1 < r) (_hr2 : r < 2) (ht : 0 < τ) (ht' : τ < 1/4)
    (hx : 0 < ξ) (hc1 : 0 < C₁) (hc2 : 0 < C₂)
    (hA : gridBudget p r τ ξ C₁ C₂ ≤ A) (ha : 0 < A)
    (h1 : netBound Z₁ C₁ 1) (h2 : netBound Z₂ C₂ (((n:ℝ)/m)^ξ))
    (hs : ∀ z ∈ Z₁, ∑ i, ‖z i‖^2 ≤ ((n:ℝ)/m)^(-(1/4:ℝ)*(2-r))) (j : ℕ) :
    (Mostly m n (exp (-(unionCost τ)*h*L)) (fun J => ∀ z ∈ Z₁,
      hits J (fun i => ‖z i‖) (bandScale n τ j) ≤
        A*((1+(j:ℝ))/(bandScale n τ j)^2+h*1))) ∧
    (Mostly m n (exp (-(unionCost τ)*h*L)) (fun J => ∀ z ∈ Z₂,
      hits J (fun i => ‖z i‖) (bandScale n τ j) ≤
        (1+τ)*((n:ℝ)/m)*hits univ (fun i => ‖z i‖) ((1-2*τ)*bandScale n τ j)
          + A*((1+(j:ℝ))/(bandScale n τ j)^2+h*L))) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hδ := div_pos hn0 hm0
  have hδ' : (n:ℝ)/m ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hnm)
  have hL := log_density hδ hδ' hl
  have ht1 : τ ≤ 1 := by linarith
  let u := bandScale n τ j
  have hu : 0 < u := by unfold u bandScale; positivity
  obtain ⟨hA0,hA12⟩ := max_le_iff.mp hA
  obtain ⟨hA1,hA2⟩ := max_le_iff.mp hA12
  constructor
  · obtain ⟨T,hT,hsub,hcard,hcov⟩ := h1 (τ*u) (mul_pos ht hu)
    have hc := grid_first ht ht1 hm0 hn0 rfl hδ' hl j
      (show u = (n:ℝ)^(-(1/2:ℝ))*(1+τ)^j from rfl)
    rw [mul_assoc C₁] at hcard
    have hx' := cost_first j hL hh hA1 (hcard.trans (mul_le_mul_of_nonneg_left hc hc1.le))
    have hh0 : 0 < h := zero_lt_one.trans_le hh
    have hB : 0 < A*((1+(j:ℝ))/u^2+h*1) := by positivity
    apply net_first hm hnm Z₁ T hT hcov hB (by linarith : 0 ≤ L)
    · change log T.card ≤ A*((1+(j:ℝ))/u^2+h*1)*L/2-unionCost τ*h*L
      linarith only [hx']
    · intro z hz
      rw [div_le_iff₀ hB, neg_div]
      exact hits_base z hu ht' hδ hδ' hl hh hr hA0 (hs z (hsub hz)) j
  · obtain ⟨T,hT,_,hcard,hcov⟩ := h2 (τ*u) (mul_pos ht hu)
    have hc := grid_second hx ht ht1 hm0 hn0 rfl hδ' hl j
      (show u = (n:ℝ)^(-(1/2:ℝ))*(1+τ)^j from rfl)
    rw [mul_assoc C₂] at hcard
    have hx' := cost_second j hL hh ht hA2 (hcard.trans (mul_le_mul_of_nonneg_left hc hc2.le))
    apply net_second hm hnm Z₂ T hT hcov ht
    change log T.card ≤ log (1+τ)*(A*((1+(j:ℝ))/u^2+h*L))-unionCost τ*h*L
    linarith only [hx']

#print axioms grid_apply
end
end DJR.GridCosts
