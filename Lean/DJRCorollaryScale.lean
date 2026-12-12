import DJRProblem
import Mostly
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative constants in passing from the upper tail to the selection
conjecture. The endpoint q = p needs no lower growth condition on K. -/

open Finset MeasureTheory
namespace DJR.Selection
noncomputable section

variable {p q b K C c : ℝ} {m n : ℕ}

/-- Coarse cap on any admissible minimum, including small m. -/
theorem cap_scale {x : ℝ} (hb : 1 ≤ b) (hx : 1 ≤ x) (hq : 2 ≤ q) :
    b^(1-2/q) * x^((1-2/q)/2) ≤ b * Real.sqrt x := by
  have hb0 : 0 < b := by linarith
  have hq0 : 0 < q := by linarith
  have ht : 0 ≤ 2/q := by positivity
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hb
    (show 1-2/q ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity) hb0.le

/-- A uniform range for the real target size. -/
theorem size_range (hm : 1 ≤ m) (hb : 1 ≤ b) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hK : 1 ≤ K) (hcap : K ≤ b^(1-2/q) * (m:ℝ)^((1-2/q)/2)) :
    (b^2)⁻¹ ≤ targetSize m q p K ∧ targetSize m q p K ≤ (m:ℝ) := by
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hb0 : 0 < b := by linarith
  have hK0 : 0 < K := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q/p ≤ 1 := (div_le_one hp0).mpr hpq
  have hb2 : 1 ≤ b^2 := by nlinarith
  have hK2 : 1 ≤ K^2 := by nlinarith
  have hK2' : K^2 ≤ b^2*m := by
    have hu := pow_le_pow_left₀ hK0.le (hcap.trans (cap_scale hb hm1 hq)) 2
    rwa [mul_pow, Real.sq_sqrt hm0.le] at hu
  have hl : (b^2)⁻¹ ≤ (m:ℝ)/K^2 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (m:ℝ)]
    exact hK2'
  have hu : (m:ℝ)/K^2 ≤ m := div_le_self hm0.le hK2
  unfold targetSize
  constructor
  · have hbi : (b^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb2
    exact (le_trans (le_of_eq (Real.rpow_one _).symm)
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) hbi hq1)).trans
      (Real.rpow_le_rpow (by positivity) hl (by positivity))
  · exact (Real.rpow_le_rpow (by positivity) hu (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hm1 hq1).trans_eq (Real.rpow_one _))

theorem scale_identity {M K a : ℝ} (hM : 0 < M) (hK : 0 < K) (b : ℝ) :
    Real.sqrt (((M/K^2)^a)/M) * (b^(1-a)*M^((1-a)/2)*K^a) = b^(1-a) := by
  have he : Real.sqrt ((M/K^2)^a) = (Real.sqrt M)^a / K^a := by
    calc
      _ = (Real.sqrt (M/K^2))^a := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm a]
      _ = _ := by rw [Real.sqrt_div hM.le, Real.sqrt_sq hK.le,
                       Real.div_rpow (Real.sqrt_nonneg _) hK.le]
  have hpow : (Real.sqrt M)^a*M^((1-a)/2) = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le, ← Real.rpow_add hM]
    congr 1
    ring
  rw [Real.sqrt_div (by positivity), he]
  calc
    _ = b^(1-a) * ((Real.sqrt M)^a*M^((1-a)/2)) / Real.sqrt M := by
      field_simp
    _ = _ := by rw [hpow, mul_div_cancel_right₀ _ (by positivity)]

theorem selection_scale (hm : 1 ≤ m) (hb : 1 ≤ b) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hK : 1 ≤ K) (hn : (n:ℝ) ≤ targetSize m q p K) :
    Real.sqrt ((n:ℝ)/m) * (b^(1-q/p)*(m:ℝ)^((1-q/p)/2)*K^(q/p)) ≤ b := by
  have hb0 : 0 < b := by linarith
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hK0 : 0 < K := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqm := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hn hm0.le)
  apply (mul_le_mul_of_nonneg_right hqm (by positivity :
    0 ≤ b^(1-q/p)*(m:ℝ)^((1-q/p)/2)*K^(q/p))).trans
  rw [targetSize, scale_identity hm0 hK0]
  exact (Real.rpow_le_rpow_of_exponent_le hb (sub_le_self _ (by positivity))).trans_eq
    (Real.rpow_one _)

theorem rate_lt_one (hm : n ≤ m) (hn : 1 ≤ n) (hc : 0 < c) :
    rate m n (Real.sqrt n) c < 1 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd : (n:ℝ)/m ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hm)
  have hl := Real.log_pos ((one_lt_div (div_pos hn0 hm0)).mpr
      (hd.trans_lt (Real.one_lt_exp_iff.mpr zero_lt_one)))
  unfold rate
  rw [Real.exp_lt_one_iff, neg_mul, neg_mul]
  exact neg_neg_of_pos (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)}

theorem enlarge_bound {K' : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) (hle : K ≤ K')
    (w : Bound μ φ J p K) : Bound μ φ J p K' := by
  intro a
  exact (w a).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hle (by positivity)) hp) (by positivity))

/-- At h = √n the additive error is C. -/
theorem at_sqrt (hb : 1 ≤ b) (hp : 2 < p) (hC : 0 < C) (hc : 0 < c)
    (hA : Upper μ φ p (1/2) C c)
    (hK : 0 ≤ K) (hbound : Bound μ φ univ p K)
    (hn : 1 ≤ n) (hm : n ≤ m) (hscale : Real.sqrt ((n:ℝ)/m) * K ≤ b) :
    ∃ J : Finset (Fin m), J.card = n ∧ Bound μ φ J p (C + 2*b) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hle : Real.sqrt (n:ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (.inr hn1)
  have h := hA K hK hbound n hn hm (Real.sqrt n) le_rfl hle
  obtain ⟨J,hcard,hJ⟩ := Mostly.exists_good hm (rate_lt_one hm hn hc) h
  rw [div_self (Real.sqrt_pos_of_pos hn0).ne', Real.one_rpow, mul_one] at hJ
  exact ⟨J,hcard,enlarge_bound (by linarith) (by positivity) (by linarith) hJ⟩

end
end DJR.Selection
