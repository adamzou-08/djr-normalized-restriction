import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Real powers used in the dyadic reparametrization and at the cutoff. -/
namespace DJR
noncomputable section

theorem ratio_range {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    1 < (2:ℝ)^r ∧ (2:ℝ)^r < 4 := by
  constructor
  · exact Real.one_lt_rpow (by norm_num) hr
  · have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) hr'
    norm_num at h
    exact h

theorem level_power {u : ℝ} (hu : 0 ≤ u) (r : ℝ) (j : ℕ) :
    (u * 2^j)^r = u^r * ((2:ℝ)^r)^j := by
  rw [Real.mul_rpow hu (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

/-- Exact cancellation of the logarithm in (13) with ℓ = log m. -/
theorem cutoff_cancel {h ℓ r p : ℝ} (hh : 0 < h) (hl : 0 < ℓ)
    (hr : 0 < r) :
    h * ℓ * (h ^ (-(1/p)) * ℓ ^ (-(1/r)))^r = h ^ (1-r/p) := by
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hh.le, ← Real.rpow_mul hl.le,
      show -(1/p)*r = -(r/p) by ring,
      show -(1/r)*r = -1 by field_simp,
      Real.rpow_neg_one, Real.rpow_sub hh, Real.rpow_one, Real.rpow_neg hh.le]
  field_simp

/-- First and last scales in (13), for r = p/(p-1). -/
theorem small_scale {p h n : ℝ} (hp : 2 < p) (hh : 0 < h) (hn : 0 < n)
    (hn2 : n ≤ h^2) :
    n * (n ^ (-(1/2:ℝ))) ^ (p/(p-1)) ≤ h ^ (1-(p/(p-1))/p) := by
  have hp' : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  have hexp : 0 ≤ 1 - p/(p-1)/2 := by
    have ha : p/(p-1) ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
    linarith
  calc
    _ = n ^ (1-p/(p-1)/2) := by
      rw [← Real.rpow_mul hn.le, show -(1 / 2 : ℝ) * (p/(p-1)) = -(p/(p-1)/2) by ring,
          sub_eq_add_neg (1:ℝ), Real.rpow_add hn, Real.rpow_one]
    _ ≤ (h^2) ^ (1-p/(p-1)/2) := Real.rpow_le_rpow hn.le hn2 hexp
    _ = _ := by
      rw [← Real.rpow_natCast_mul hh.le]
      congr 1
      push_cast
      field_simp
      ring

#print axioms cutoff_cancel
#print axioms small_scale
end
end DJR
