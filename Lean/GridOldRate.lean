import DJRCorollary
import DJRInterpolationLeast
import Mathlib.Algebra.Order.Floor.Semiring

/-! The original failure rate from the density-sensitive estimate.
For m ≥ b^(q−2) we can use the stated integer part without a small-size fallback.
-/
namespace DJR.Selection
open Finset MeasureTheory Real
noncomputable section

variable {m n : ℕ} {p q b C c K κ : ℝ}

theorem target_ge_one (hq : 2 ≤ q) (hpq : q ≤ p) (hb : 1 ≤ b)
    (hm : b^(q-2) ≤ (m:ℝ)) (hk : 1 ≤ K)
    (hcap : K ≤ b^(1-2/q) * (m:ℝ)^((1-2/q)/2)) :
    1 ≤ targetSize m q p K := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hb0 : 0 < b := by linarith
  have hm0 : 0 < (m:ℝ) := (rpow_pos_of_pos hb0 _).trans_le hm
  have hK0 : 0 < K := by linarith
  have hpow : b ^ (1-2/q) ≤ (m:ℝ)^(1/q) := by
    have ht := rpow_le_rpow (by positivity) hm (show 0 ≤ 1/q by positivity)
    rwa [← rpow_mul hb0.le, show (q-2)*(1/q)=1-2/q by field_simp] at ht
  have hK2 : K ≤ Real.sqrt m := by
    refine hcap.trans ((mul_le_mul_of_nonneg_right hpow (by positivity :
      0 ≤ (m:ℝ)^((1-2/q)/2))).trans ?_)
    rw [← rpow_add hm0, show 1/q+(1-2/q)/2 = 1/2 by ring, Real.sqrt_eq_rpow]
  have hK2' := pow_le_pow_left₀ hK0.le hK2 2
  rw [Real.sq_sqrt hm0.le] at hK2'
  exact one_le_rpow ((one_le_div (by positivity)).mpr hK2') (by positivity)

theorem density_rate {α : ℝ} (hm : 0 < m) (hn : 1 ≤ n)
    (hnm : (n:ℝ) ≤ (m:ℝ)^α) (hc : 0 < c) :
    rate m n (Real.sqrt n) c ≤ exp (-(c*(1-α))*Real.sqrt n*log m) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlog := log_le_log hn0 hnm
  rw [log_rpow hm0] at hlog
  have hb : (1-α) * log m ≤ log (exp 1 / ((n:ℝ)/m)) := by
    rw [log_div (exp_pos _).ne' (by positivity), log_exp, log_div hn0.ne' hm0.ne']
    linarith
  unfold rate
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ c * Real.sqrt n by positivity)]

theorem target_le_power (hm : 0 < m) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hK : 1 ≤ K) : targetSize m q p K ≤ (m:ℝ)^(q/p) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hK0 : 0 < K := by linarith
  exact rpow_le_rpow (by positivity) (div_le_self hm0.le (one_le_pow₀ hK)) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {φ : Fin m → Ω → ℂ}

theorem threshold_card (hq : 2 ≤ q) (hpq : q ≤ p) (hb : 1 ≤ b)
    (hm : b^(q-2) ≤ (m:ℝ)) (hφ : System μ φ b) (hK : IsKStar μ φ univ q K) :
    1 ≤ m ∧ 1 ≤ K ∧
    1 ≤ ⌊targetSize m q p K⌋₊ ∧
    ⌊targetSize m q p K⌋₊ ≤ m ∧
    (⌊targetSize m q p K⌋₊:ℝ) ≤ targetSize m q p K := by
  have hm' : 1 ≤ (m:ℝ) := (one_le_rpow hb (sub_nonneg.mpr hq)).trans hm
  have hm0 : 1 ≤ m := by exact_mod_cast hm'
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm0⟩,mem_univ _⟩
  obtain ⟨hk,hcap⟩ := Interpolation.isKStar_bounds hq hb hu hφ hK
  rw [card_univ, Fintype.card_fin] at hcap
  have ht := target_ge_one hq hpq hb hm hk hcap
  have hn := Nat.floor_le (zero_le_one.trans ht)
  exact ⟨hm0,hk,(Nat.one_le_floor_iff _).mpr ht,
    by exact_mod_cast hn.trans (size_range hm0 hb hq hpq hk hcap).2,hn⟩

/-- The probability conclusion of Corollary 2 in the circulated draft,
with an explicit population threshold and the exponent c(1−q/p). -/
theorem original_rate (hq : 2 ≤ q) (hpq : q < p) (hb : 1 ≤ b)
    (hm : b^(q-2) ≤ (m:ℝ)) (hC : 0 < C) (hc : 0 < c)
    (hφ : System μ φ b) (hA : Upper μ φ p (1/2) C c) (hK : IsKStar μ φ univ q K) :
    let n := ⌊targetSize m q p K⌋₊
    1 ≤ n ∧ n ≤ m ∧ 0 < c*(1-q/p) ∧
      Mostly m n (exp (-(c*(1-q/p))*Real.sqrt n*log m))
        (fun J => Bound μ φ J p (C+2*b)) := by
  intro n
  obtain ⟨hm0,hk,hn,hnm,ht⟩ := threshold_card hq hpq.le hb hm hφ hK
  have hp0 : 0 < p := by linarith
  have hsize : (n:ℝ) ≤ (m:ℝ)^(q/p) := ht.trans (target_le_power hm0 hq hpq.le hk)
  have hprob := mostly_selection_of_upper (hq.trans_lt hpq) hq hpq.le hb hm0 hC hφ hK hA hn ht
  exact ⟨hn,hnm, mul_pos hc (sub_pos.mpr ((div_lt_one hp0).mpr hpq)),
    hprob.weaken (density_rate hm0 hn hsize hc) (fun _ _ h => h)⟩

/-- At q = p the logarithmic rate of the original draft is recovered
under its polynomial growth hypothesis. The density rate itself
requires no such hypothesis. -/
theorem original_endpoint_rate (hp : 2 < p) (hb : 1 ≤ b)
    (hm : b^(p-2) ≤ (m:ℝ)) (hC : 0 < C) (hc : 0 < c)
    (hφ : System μ φ b) (hA : Upper μ φ p (1/2) C c) (hK : IsKStar μ φ univ p K)
    (hκ : 0 < κ) (hg : (m:ℝ)^κ ≤ K) :
    let n := ⌊targetSize m p p K⌋₊
    1 ≤ n ∧ n ≤ m ∧ 0 < 2*c*κ ∧
      Mostly m n (exp (-(2*c*κ)*Real.sqrt n*log m))
        (fun J => Bound μ φ J p (C+2*b)) := by
  intro n
  obtain ⟨hm0,_,hn,hnm,ht⟩ := threshold_card hp.le le_rfl hb hm hφ hK
  have hp0 : 0 < p := by linarith
  have hm1 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm0)
  have hsize : (n:ℝ) ≤ (m:ℝ)^(1-2*κ) := by
    refine ht.trans ?_
    rw [targetSize, div_self hp0.ne', rpow_one, rpow_sub hm1, rpow_one,
      mul_comm (2:ℝ) κ, rpow_mul hm1.le, rpow_two]
    exact div_le_div_of_nonneg_left hm1.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hg 2)
  have hprob := mostly_selection_of_upper hp hp.le le_rfl hb hm0 hC hφ hK hA hn ht
  have hr := density_rate hm0 hn hsize hc
  rw [show c * (1 - (1 - 2*κ)) = 2*c*κ by ring] at hr
  exact ⟨hn,hnm,by positivity,hprob.weaken hr (fun _ _ h => h)⟩

#print axioms original_rate
#print axioms original_endpoint_rate
end
end DJR.Selection
