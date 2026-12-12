import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Power-sum comparisons and normalization for the diagonal estimates. -/
namespace DJR.Interpolation
variable {p q b K : ℝ} {m : ℕ}

/-- Generalized mean inequality in the exact form used below. -/
theorem coefficient_comparison (hpq : q ≤ p) (hq : 0 < q)
    (J : Finset (Fin m)) (a : Fin m → ℂ) :
    ∑ i ∈ J, ‖a i‖ ^ q ≤
      (J.card : ℝ) ^ (1-q/p) * (∑ i ∈ J, ‖a i‖ ^ p) ^ (q/p) := by
  have hp := hq.trans_le hpq
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg J (f := fun i => ‖a i‖ ^ q)
    ((one_le_div hq).mpr hpq) (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hsum : ∀ i : Fin m, (‖a i‖ ^ q) ^ (p / q) = ‖a i‖ ^ p := by
    intro i
    rw [← Real.rpow_mul (norm_nonneg _), show q * (p/q) = p by field_simp]
  simp_rw [hsum] at h
  have h' := Real.rpow_le_rpow (by positivity) h (show 0 ≤ q/p by positivity)
  rw [← Real.rpow_mul (by positivity), show (p / q) * (q / p) = 1 by field_simp,
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), show (p/q - 1) * (q/p) = 1-q/p by field_simp] at h'
  exact h'

/-- Diagonal interpolation has no numerical loss. -/
theorem normalize_interpolation {n S : ℝ}
    (hpq : q ≤ p) (hq : 0 < q) (hn : 0 < n) (hS : 0 ≤ S) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    (b * (n ^ (1-1/p) * S ^ (1/p))) ^ (p-q) *
      ((K * n ^ (1/2-1/q)) ^ q * (n ^ (1-q/p) * S ^ (q/p))) =
    (b ^ (1-q/p) * n ^ ((1-q/p)/2) * K ^ (q/p) * n ^ (1/2-1/p)) ^ p * S := by
  have hp := hq.trans_le hpq
  rw [Real.mul_rpow hb (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hK (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_mul hn.le, ← Real.rpow_mul hS, ← Real.rpow_mul hn.le,
    ← Real.rpow_mul hb, ← Real.rpow_mul hn.le, ← Real.rpow_mul hK,
    ← Real.rpow_mul hn.le]
  have hs : S ^ (1/p * (p-q)) * S ^ (q/p) = S := by
    rw [← Real.rpow_add_of_nonneg hS (mul_nonneg (by positivity) (sub_nonneg.mpr hpq))
      (by positivity), show 1/p*(p-q)+q/p = 1 by field_simp; ring, Real.rpow_one]
  have hn' : n ^ ((1-1/p)*(p-q)) * n ^ ((1/2-1/q)*q) * n ^ (1-q/p) =
      n ^ (((1-q/p)/2)*p) * n ^ ((1/2-1/p)*p) := by
    rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
    congr 1
    field_simp
    ring
  rw [show (1-q/p)*p = p-q by field_simp, show q/p*p = q by field_simp]
  linear_combination (b^(p-q)*K^q*n^((1-1/p)*(p-q))*n^((1/2-1/q)*q)*n^(1-q/p)) * hs
    + (b^(p-q)*K^q*S) * hn'

end DJR.Interpolation
