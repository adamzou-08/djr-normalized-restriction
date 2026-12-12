import ClassBounds
import GridCosts
import GridCount
import Mostly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! A restricted-mass argument in place of Hausdorff--Young.
Only the estimates obtained by applying the elementary q=2 bound on
every subfamily are used. -/
namespace DJR
open Finset Real GridCosts
noncomputable section

variable {m n : ℕ} {p r b τ h L ℓ ξ A C : ℝ}

theorem hit_size {z : Coords m} {v : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hb : 0 < b) (hv : 0 < v)
    (hs : ∀ S : Finset (Fin m), portion z S r ≤ b^r * (S.card:ℝ)^(1-r/p)) :
    hits univ (fun i => ‖z i‖) v ≤ (b/v)^p := by
  let S := univ.filter fun i => v < ‖z i‖
  let x : ℝ := S.card
  change x ≤ _
  by_cases hx : x = 0
  · rw [hx]; positivity
  have hpos : 0 < x := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hx)
  have he : x * v^r ≤ b^r * x^(1-r/p) := by
    apply le_trans _ (hs S)
    calc
      _ = ∑ _i ∈ S, v^r := by simp [x]
      _ ≤ portion z S r := sum_le_sum fun _ hi =>
        rpow_le_rpow hv.le (mem_filter.mp hi).2.le hr.le
  have hx' : x^(r/p) ≤ (b/v)^r := by
    rw [div_rpow hb.le hv.le, le_div_iff₀ (rpow_pos_of_pos hv _)]
    rw [rpow_sub hpos, rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity)] at he
    apply le_of_mul_le_mul_left _ hpos
    linarith only [he]
  apply le_of_not_gt
  intro hgt
  have hh := rpow_lt_rpow (by positivity : 0 ≤ (b/v)^p) hgt (div_pos hr hp)
  rw [← rpow_mul (by positivity : 0 ≤ b/v), show p*(r/p)=r by field_simp] at hh
  exact (not_lt.mpr hx') hh

theorem hit_cutoff {z : Coords m}
    (hp : 0 < p) (hr : 0 < r) (hb : 0 < b) (ht : τ < 1/4)
    (hh : 0 < h) (hl : 0 < ℓ)
    (hs : ∀ S : Finset (Fin m), portion z S r ≤ b^r * (S.card:ℝ)^(1-r/p)) :
    hits univ (fun i => ‖z i‖) ((1-τ)*bandCut p r h ℓ) ≤
    (2*b)^p * h * ℓ^(p/r) := by
  have h1 : 0 < 1-τ := by linarith
  have hu : 0 < bandCut p r h ℓ := by unfold bandCut; positivity
  refine (hit_size hp hr hb (mul_pos h1 hu) hs).trans ?_
  have hv : b/(1-τ) ≤ 2*b := by
    apply (div_le_iff₀ h1).mpr
    nlinarith
  rw [div_mul_eq_div_div]
  calc
    _ ≤ (2*b / bandCut p r h ℓ)^p := by gcongr
    _ = _ := by
      rw [div_rpow (by positivity) hu.le, bandCut, mul_rpow (by positivity : 0 ≤ h^(-(1/p))) (by positivity),
          ← rpow_mul hh.le, ← rpow_mul hl.le, show -(1/p)*p = -1 by field_simp,
          show -(1/r)*p = -(p/r) by ring, rpow_neg_one, rpow_neg hl.le]
      field_simp

def tailBudget (p r b τ ξ C₁ C₂ : ℝ) : ℝ :=
  max (exp 1 * (2*b)^p * tailFactor (p/r))
    (2 * (unionCost τ + max (C₁ * (gridConstant τ 0 * cutoffFactor p))
      (C₂ * (gridConstant τ ξ * weight (2*ξ) (2/r) * cutoffFactor p))))

theorem tail_rate {z : Coords m} {δ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hb : 0 < b) (ht : τ < 1/4)
    (hh : 0 < h) (hl : 0 < ℓ) (hle : ℓ ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hL : L = log (exp 1 / δ)) (ha : 0 < A)
    (hA : exp 1 * (2*b)^p * tailFactor (p/r) ≤ A)
    (hs : ∀ S : Finset (Fin m), portion z S r ≤ b^r * (S.card:ℝ)^(1-r/p)) :
    exp 1 * δ * hits univ (fun i => ‖z i‖) ((1-τ)*bandCut p r h ℓ) / (A*h) ≤
    exp (-L/2) := by
  have hhits := hit_cutoff hp hr hb ht hh hl hs
  have hmain := tail_base (div_pos hp hr) hd hd' hL
  rw [div_le_iff₀ (by positivity : 0 < A*h)]
  calc
    _ ≤ exp 1 * δ * ((2*b)^p * h * L^(p/r)) := by
      refine (mul_le_mul_of_nonneg_left hhits (by positivity : 0 ≤ exp 1*δ)).trans ?_
      gcongr
    _ = exp 1 * (2*b)^p * h * (δ * L^(p/r)) := by ring
    _ ≤ exp 1 * (2*b)^p * h * (tailFactor (p/r) * exp (-L/2)) := by gcongr
    _ = exp (-L/2) * (exp 1 * (2*b)^p * tailFactor (p/r) * h) := by ring
    _ ≤ _ := by gcongr

end
end DJR
