import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A uniform cutoff on the number of active levels and the resulting
failure probability of the union over the levels and the two classes. -/
namespace DJR.GridCosts
noncomputable section
open Real

variable {n h L τ : ℝ}

def unionCost (τ : ℝ) : ℝ := 7 + 2/τ

theorem unionCost_pos (hτ : 0 < τ) : 0 < unionCost τ := by
  unfold unionCost
  positivity

theorem layer_count (hτ : 0 < τ) (hh : 1 ≤ h) (hL : 1 ≤ L) (hnh : n ≤ h^2) (hn : 1 ≤ n) :
    ∃ N : ℕ, (∀ j : ℕ, n^(-(1/2:ℝ))*(1+τ)^j < 1 → j<N) ∧
    (2*(N:ℝ)+2) * exp (-(unionCost τ)*h*L) ≤ exp (-1*h*L) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨⌈h/τ⌉₊+1, ?_, ?_⟩
  · intro j hj
    have hpow : n^(1/2:ℝ) ≤ h := by
      have hb := rpow_le_rpow hn0.le hnh (by norm_num : (0:ℝ) ≤ 1/2)
      rwa [← rpow_two h, ← rpow_mul hh0.le, show (2:ℝ)*(1/2)=1 by norm_num, rpow_one] at hb
    rw [rpow_neg hn0.le, inv_mul_lt_iff₀ (rpow_pos_of_pos hn0 _), mul_one] at hj
    have hB := one_add_mul_le_pow (show -2 ≤ τ by linarith) j
    have hbound : (j:ℝ) ≤ h/τ := (le_div_iff₀ hτ).mpr (by linarith)
    exact Nat.lt_succ_of_le (by exact_mod_cast hbound.trans (Nat.le_ceil (h/τ)))
  · push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ h/τ by positivity)
    have h2 : 2 * ((⌈h/τ⌉₊:ℝ)+1) + 2 ≤ (6+2/τ)*h*L := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hL)
      rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
      linarith
    refine (mul_le_mul_of_nonneg_right
      (h2.trans (show (6+2/τ)*h*L ≤ exp ((6+2/τ)*h*L) by
        linarith [Real.add_one_le_exp ((6+2/τ)*h*L)])) (exp_pos _).le).trans ?_
    rw [← exp_add, unionCost]
    exact le_of_eq (congrArg exp (by ring))
#print axioms layer_count
end
end DJR.GridCosts
