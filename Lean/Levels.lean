import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! The deterministic multiscale argument in Section 5. The entries aᵢ are
already raised to the power r. Write R = 2^r, v = u₀^r and bᵢ = 4^r aᵢ.
The lemma allows any nonnegative b, and constants independent of the level. -/
open Finset
namespace DJR
noncomputable section

def layers (v R t : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ range K, if v * R^j < t then v * R^j else 0

theorem layers_nonneg {v R : ℝ} (hv : 0 ≤ v) (hR : 0 ≤ R) (t : ℝ) (K : ℕ) :
    0 ≤ layers v R t K := by
  unfold layers
  apply sum_nonneg
  intro j _
  split <;> positivity

theorem layers_total {v R : ℝ} (hv : 0 ≤ v) (hR : 1 < R) (t : ℝ) (K : ℕ) :
    (R-1) * layers v R t K ≤ v * (R^K - 1) := by
  have hR' : 0 ≤ R := by linarith
  have h : layers v R t K ≤ ∑ j ∈ range K, v * R^j := by
    apply sum_le_sum
    intro j _
    split <;> first | exact le_rfl | positivity
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hR.le)).trans
  rw [← Finset.mul_sum, mul_left_comm, mul_geom_sum]

theorem layers_charge {v R t : ℝ} (hv : 0 ≤ v) (hR : 1 < R) (ht : 0 ≤ t) (K : ℕ) :
    layers v R t K ≤ R/(R-1) * t := by
  have hr : 0 < R := by linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hR)).mpr
  rw [mul_comm]
  induction K with
  | zero => simpa [layers] using mul_nonneg hr.le ht
  | succ K ih =>
    by_cases he : v * R^K < t
    · have hu := layers_total hv hR t (K+1)
      rw [pow_succ] at hu
      nlinarith [mul_le_mul_of_nonneg_left he.le hr.le]
    · unfold layers at *
      rw [sum_range_succ, ite_eq_right he, add_zero]
      exact ih

theorem layers_capture {v R : ℝ} (hv : 0 ≤ v) (hR : 1 < R) (t : ℝ) (K : ℕ) :
    t ≤ v + R * layers v R t K + (if v * R^K < t then t else 0) := by
  have hr : 0 < R := by linarith
  have ht (j : ℕ) : t ≤ v * R^j → t ≤ v + R * layers v R t j := by
    induction j with
    | zero => simp [layers]
    | succ j ih =>
      intro h
      unfold layers
      rw [sum_range_succ]
      by_cases he : v * R^j < t
      · rw [ite_eq_left he]
        rw [pow_succ] at h
        have hh := mul_nonneg hr.le (layers_nonneg hv hr.le t j)
        unfold layers at hh
        linarith
      · rw [ite_eq_right he, add_zero]
        exact ih (le_of_not_gt he)
  split
  · exact le_add_of_nonneg_left (add_nonneg hv (mul_nonneg hr.le (layers_nonneg hv hr.le t K)))
  · rename_i h
    rw [add_zero]
    exact ht K (le_of_not_gt h)

variable {ι : Type*}

def hits (S : Finset ι) (a : ι → ℝ) (u : ℝ) : ℝ :=
  ((S.filter fun i => u < a i).card : ℝ)

theorem layer_swap (S : Finset ι) (a : ι → ℝ) (v R : ℝ) (K : ℕ) :
    ∑ i ∈ S, layers v R (a i) K =
      ∑ j ∈ range K, v * R^j * hits S a (v * R^j) := by
  unfold layers hits
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem inverse_square_sum {R : ℝ} (hR : 1 < R) (hR4 : R < 4) (K : ℕ) :
    (∑ j ∈ range K, (R / 4)^j) ≤ 1/(1-R/4) := by
  have hr : 0 ≤ R/4 := by linarith
  apply (le_div_iff₀ (by linarith : 0 < 1-R/4)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hr K)

theorem constant_sum {R : ℝ} (hR : 1 < R) (K : ℕ) :
    (∑ j ∈ range K, R^j) ≤ R^K / (R-1) := by
  apply (le_div_iff₀ (sub_pos.mpr hR)).mpr
  rw [geom_sum_mul]
  exact sub_le_self _ zero_le_one

/-- Transfer from a center w at threshold u/2 to a coordinate vector a at u.
The closeness condition is on magnitudes, hence also follows from complex
sup-norm distance at most u/4 by the reverse triangle inequality. -/
theorem center_transfer (J U : Finset ι) (a w : ι → ℝ) {u α B : ℝ}
    (hα : 0 ≤ α) (hdist : ∀ i, |a i - w i| ≤ u/4)
    (h : hits J w (u/2) ≤ α * hits U w (u/2) + B) :
    hits J a u ≤ α * hits U a (u/4) + B := by
  have left : hits J a u ≤ hits J w (u/2) := by
    unfold hits
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hJ, hv⟩ := mem_filter.mp hi
    have hi' := (abs_le.mp (hdist i)).2
    exact mem_filter.mpr ⟨hJ,by linarith [abs_nonneg (a i - w i), hdist i]⟩
  have right : hits U w (u/2) ≤ hits U a (u/4) := by
    unfold hits
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hU, hv⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hU,by linarith [(abs_le.mp (hdist i)).1]⟩
  exact (left.trans h).trans (add_le_add (mul_le_mul_of_nonneg_left right hα) le_rfl)
  
/-- Deterministic layer summation from (11) or (12). No factor in the bound
counts the number of levels K. The last term uses the threshold v R^K. -/
theorem sum_levels (J U : Finset ι) (a b : ι → ℝ) (K : ℕ) {v R α β γ : ℝ}
    (hv : 0 ≤ v) (hR : 1 < R) (hR4 : R < 4)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hb : ∀ i ∈ U, 0 ≤ b i)
    (level : ∀ j ∈ range K, hits J a (v * R^j) ≤
      α * hits U b (v * R^j) + β / 4^j + γ) :
    ∑ i ∈ J, a i ≤ J.card * v +
      R * (α * (R / (R-1) * ∑ i ∈ U, b i) +
        v * β * (1 / (1-R/4)) + v * γ * (R^K / (R-1))) +
      ∑ i ∈ J with v * R^K < a i, a i := by
  have hr : 0 < R := by linarith
  have hs : ∑ i ∈ U, layers v R (b i) K ≤ R / (R-1) * ∑ i ∈ U, b i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => layers_charge hv hR (hb i hi) K
  have ht : ∑ i ∈ J, layers v R (a i) K ≤
      α * (R / (R-1) * ∑ i ∈ U, b i) +
        v * β * (1 / (1-R/4)) + v * γ * (R^K / (R-1)) := by
    calc
      _ = ∑ j ∈ range K, v * R^j * hits J a (v * R^j) := layer_swap J a v R K
      _ ≤ ∑ j ∈ range K, (α * (v * R^j * hits U b (v * R^j)) +
           v * β * (R/4)^j + v * γ * R^j) := by
        refine sum_le_sum fun j hj => ?_
        apply (mul_le_mul_of_nonneg_left (level j hj) (by positivity : 0 ≤ v * R^j)).trans
        rw [div_pow]
        exact le_of_eq (by ring)
      _ = α * (∑ i ∈ U, layers v R (b i) K) +
          v * β * (∑ j ∈ range K, (R/4)^j) + v * γ * (∑ j ∈ range K, R^j) := by
        rw [sum_add_distrib, sum_add_distrib, layer_swap U b v R K,
          mul_sum, mul_sum, mul_sum]
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs hα)
        (mul_le_mul_of_nonneg_left (inverse_square_sum hR hR4 K) (mul_nonneg hv hβ)))
        (mul_le_mul_of_nonneg_left (constant_sum hR K) (mul_nonneg hv hγ))
  have hw := sum_le_sum (s := J) (fun i _ => layers_capture hv hR (a i) K)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter] at hw
  exact hw.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hr.le)) le_rfl)

#print axioms center_transfer
#print axioms sum_levels
end
end DJR
