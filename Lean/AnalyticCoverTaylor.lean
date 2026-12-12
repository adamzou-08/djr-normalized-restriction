import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Pointwise smoothness for an even-power greedy potential. An even integer
exponent above the Hölder conjugate suffices on a probability space.
The polynomial expansion below avoids differentiating under the integral.
-/
noncomputable section
open scoped ComplexConjugate
namespace DJR.AnalyticCover

private theorem pow_perturb (n : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y D W y : ℝ,
      0 ≤ X → 0 ≤ Y → 0 ≤ y → y ≤ 1 →
      Y = X + y * D + y^2 * W →
      |D| ≤ A * (1 + X) → |W| ≤ A * (1 + X) →
      Y^n ≤ X^n + y * n * X^(n-1) * D + C * y^2 * (1 + X)^n := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intros
    simp
    positivity
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    have Apos : 0 < A := by linarith
    refine ⟨A + n * A * (2*A) + C * (1+2*A), by positivity, ?_⟩
    intro X Y D W y hX hY hy hy' heq hD hW
    have hT : 0 ≤ 1+X := by positivity
    have hDelta : |D + y * W| ≤ 2*A*(1+X) := by
      calc
        _ ≤ |D| + |y * W| := abs_add_le _ _
        _ ≤ A*(1+X)+1*(A*(1+X)) := by
          rw [abs_mul,abs_of_nonneg hy]
          exact add_le_add hD (mul_le_mul hy' hW (abs_nonneg _) zero_le_one)
        _ = _ := by ring
    have hY' : Y ≤ (1+2*A)*(1+X) := by
      have ey : Y = X + y*(D+y*W) := by rw [heq]; ring
      rw [ey]
      linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hDelta) hy,
        mul_le_mul_of_nonneg_right hy' (show 0 ≤ 2*A*(1+X) by positivity)]
    have hX' : X^n ≤ (1+X)^n := pow_le_pow_left₀ hX (by linarith) _
    have wh : X^n * W ≤ A*(1+X)^(n+1) := by
      calc
        _ ≤ X^n * (A*(1+X)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hW) (by positivity)
        _ ≤ (1+X)^n * (A*(1+X)) := mul_le_mul_of_nonneg_right hX' (by positivity)
        _ = _ := by ring
    have dh : (n:ℝ) * X^(n-1) * D * (D+y*W) ≤ n*A*(2*A)*(1+X)^(n+1) := by
      cases n with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one]
        have hpow : X^k ≤ (1+X)^k := pow_le_pow_left₀ hX (by linarith) _
        calc
          _ ≤ |(↑(k+1):ℝ) * X^k * D * (D+y*W)| := le_abs_self _
          _ = (↑(k+1):ℝ) * X^k * |D| * |D+y*W| := by
            rw [abs_mul, abs_mul,abs_of_nonneg (by positivity : 0 ≤ (↑(k+1):ℝ)*X^k)]
          _ ≤ (↑(k+1):ℝ) * (1+X)^k * (A*(1+X)) * (2*A*(1+X)) := by gcongr
          _ = _ := by ring
    have eq : (n:ℝ)*X^(n-1)*X = n*X^n := by
      cases n with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ]; ring
    have rem : C*y^2*(1+X)^n * Y ≤ C * (1+2*A)*y^2*(1+X)^(n+1) := by
      exact (mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ C*y^2*(1+X)^n)).trans_eq (by ring)
    rw [pow_succ Y]
    apply (mul_le_mul_of_nonneg_right (h X Y D W y hX hY hy hy' heq hD hW) hY).trans
    rw [add_mul]
    apply (add_le_add le_rfl rem).trans
    have main : (X^n + y * n * X^(n-1) * D)*Y =
        X^(n+1) + y * (n+1:ℕ) * X^n * D +
        y^2 * (X^n*W + n*X^(n-1)*D*(D+y*W)) := by
      rw [heq, Nat.cast_succ]
      linear_combination y * D * eq
    rw [main, Nat.succ_sub_one]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add wh dh) (sq_nonneg y)]


private theorem pow_add_one_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)^n ≤ 2^n * (1 + x^n) := by
  rcases le_total x 1 with h|h
  · apply (pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2 by linarith) n).trans
    exact le_mul_of_one_le_right (by positivity) (by simp [pow_nonneg hx])
  · apply (pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2*x by linarith) n).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def grad (n : ℕ) (g : ℂ) : ℂ :=
  ((2 * n * (‖g‖^2)^(n-1):ℝ):ℂ) * g

def energy (n : ℕ) (g : ℂ) : ℝ := (‖g‖^2)^n

theorem energy_nonneg (n : ℕ) (g : ℂ) : 0 ≤ energy n g := by
  unfold energy
  positivity

/-- Even powers of the complex modulus satisfy a uniform quadratic step bound. -/
theorem taylor (n : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g v : ℂ, ‖v‖ ≤ b → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
    energy n (g + y * v) ≤ energy n g + y * (grad n g * conj v).re +
      C * y^2 * (1 + energy n g) := by
  obtain ⟨C,hC,h⟩ := pow_perturb n (1+b^2) (by nlinarith)
  refine ⟨C * 2^n, by positivity, ?_⟩
  intro g v hv y hy hy'
  have hv2 : ‖v‖^2 ≤ b^2 := by gcongr
  have hbg : ‖g‖^2 + ‖v‖^2 ≤ (1+b^2)*(1+‖g‖^2) := by nlinarith [sq_nonneg (b*‖g‖)]
  have hd : |2 * (g * conj v).re| ≤ (1+b^2)*(1+‖g‖^2) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hreal := Complex.abs_re_le_norm (g * conj v)
    rw [Complex.norm_mul,Complex.norm_conj] at hreal
    nlinarith [sq_nonneg (‖g‖-‖v‖)]
  have heq : ‖g + (y:ℂ) * v‖^2 =
      ‖g‖^2 + y * (2 * (g * conj v).re) + y^2 * ‖v‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_add,Complex.normSq_ofReal,
      map_mul,Complex.conj_ofReal]
    rw [show g * ((y:ℂ) * conj v) = (y:ℂ) * (g * conj v) by ring, Complex.re_ofReal_mul]
    ring
  have hw : |‖v‖^2| ≤ (1+b^2)*(1+‖g‖^2) := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  apply (h _ _ _ _ _ (sq_nonneg _) (sq_nonneg _) hy hy' heq hd hw).trans
  unfold energy grad
  rw [mul_assoc (_ : ℂ) g (conj v), Complex.re_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left (pow_add_one_le n (sq_nonneg ‖g‖))
    (show 0 ≤ C*y^2 by positivity)]

theorem point_young {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : Real.conjExponent s ≤ (↑(2*n) : ℝ))
    (f g : ℂ) (R : ℝ) (hR : 0 < R) :
    ‖f‖/R * ‖g‖ ≤ ‖f‖^s/R^s + (1 + energy n g) := by
  have hs' := Real.HolderConjugate.conjExponent hs
  have ht := (Real.holderConjugate_iff.mp hs'.symm).1
  apply (Real.young_inequality_of_nonneg (by positivity) (norm_nonneg g) hs').trans
  apply add_le_add
  · rw [Real.div_rpow (norm_nonneg _) hR.le]
    exact div_le_self (by positivity) hs.le
  · apply (div_le_self (by positivity) ht.le).trans
    rcases le_total ‖g‖ 1 with h|h
    · exact (Real.rpow_le_one (norm_nonneg g) h (by linarith)).trans (le_add_of_nonneg_right (energy_nonneg n g))
    · apply (Real.rpow_le_rpow_of_exponent_le h hn).trans
      rw [Real.rpow_natCast,pow_mul]
      exact le_add_of_nonneg_left zero_le_one

end DJR.AnalyticCover
