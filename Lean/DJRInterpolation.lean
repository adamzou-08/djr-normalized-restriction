import DJRProblem
import DJRInterpolationBase
import DJRInterpolationScale
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Sharp diagonal interpolation and bounds for the normalized constants.
The proof uses power-sum monotonicity twice, directly in the integral
formulation. It does not require a general interpolation theorem. -/
open MeasureTheory

namespace DJR.Interpolation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)} {p q b K : ℝ}

/-- The same system at a larger exponent on both sides, without any loss. -/
theorem interpolate (hpq : q ≤ p) (hq : 2 ≤ q) (hb : 1 ≤ b) (hJ : J.Nonempty)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (hK : Bound μ φ J q K) (hKnonneg : 0 ≤ K) :
    Bound μ φ J p (b^(1-q/p)*(J.card:ℝ)^((1-q/p)/2)*K^(q/p)) := by
  intro a
  have hn : 0 < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hb0 : 0 ≤ b := by linarith
  let S := ∑ i ∈ J, ‖a i‖ ^ p
  have hS : 0 ≤ S := by unfold S; positivity
  let L := b * ((J.card:ℝ) ^ (1-1/p) * S ^ (1/p))
  have hL : 0 ≤ L := by unfold L; positivity
  let T := fun x => ∑ i ∈ J, a i * φ i x
  have sup_bound : ∀ᵐ x ∂μ, ‖T x‖ ≤ L := by
    filter_upwards [ae_all_iff.mpr hbound] with x hx
    calc
      ‖T x‖ ≤ ∑ i ∈ J, ‖a i * φ i x‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ J, b * ‖a i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)
      _ ≤ L := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hb0
        simpa only [Real.rpow_one] using coefficient_comparison
          (show 1 ≤ p by linarith) zero_lt_one J a
  have hqInt : Integrable (fun x => ‖T x‖ ^ q) μ :=
    finite_moment hq0.le hb hmeas hbound J a
  have hpInt : Integrable (fun x => ‖T x‖ ^ p) μ :=
    finite_moment hp0.le hb hmeas hbound J a
  calc
    (∫ x, ‖T x‖ ^ p ∂μ) ≤ ∫ x, L^(p-q) * ‖T x‖ ^ q ∂μ := by
      apply integral_mono_ae hpInt (hqInt.const_mul _)
      filter_upwards [sup_bound] with x hx
      change ‖T x‖ ^ p ≤ L ^ (p-q) * ‖T x‖ ^ q
      have he := Real.rpow_add_of_nonneg (norm_nonneg (T x)) (sub_nonneg.mpr hpq) hq0.le
      rw [sub_add_cancel] at he
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hpq)) (by positivity)
    _ = L^(p-q) * (∫ x, ‖T x‖ ^ q ∂μ) := integral_const_mul _ _
    _ ≤ L^(p-q) * ((K * (J.card : ℝ)^(1/2-1/q))^q *
        ((J.card : ℝ)^(1-q/p) * S^(q/p))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hK a).trans (mul_le_mul_of_nonneg_left
        (coefficient_comparison hpq hq0 J a) (by positivity))
    _ = _ := normalize_interpolation hpq hq0 hn hS hb0 hKnonneg

/-- The diagonal bound at exponent two is Parseval. -/
theorem bessel (hb : 1 ≤ b)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (north : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0)
    (J : Finset (Fin m)) : Bound μ φ J 2 1 := by
  intro a
  rw [parseval hb hmeas hbound north J a, sub_self, Real.rpow_zero, one_mul,
    Real.one_rpow, one_mul]

/-- The population cap also applies verbatim to any nonempty subfamily. -/
theorem cap (hp : 2 ≤ p) (hb : 1 ≤ b) (hJ : J.Nonempty)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (north : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0) :
    Bound μ φ J p (b^(1-2/p)*(J.card:ℝ)^((1-2/p)/2)) := by
  simpa only [Real.one_rpow, mul_one] using
    interpolate hp le_rfl hb hJ hmeas hbound (bessel hb hmeas hbound north J) zero_le_one

/-- Normalization lower bound from the all-ones vector and Jensen. -/
theorem one_le (hq : 2 ≤ q) (hb : 1 ≤ b) (hJ : J.Nonempty)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (north : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0)
    (hK : Bound μ φ J q K) (hKnonneg : 0 ≤ K) : 1 ≤ K := by
  let a := fun _ : Fin m => (1:ℂ)
  let T := fun x => ∑ i ∈ J, a i * φ i x
  let F := fun x => ‖T x‖ ^ (2:ℝ)
  have hn : 0 < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  have hq0 : 0 < q := by linarith
  have hFi : Integrable F μ := finite_moment (by norm_num) hb hmeas hbound J a
  have hint : (∫ x, F x ∂μ) = J.card := by
    unfold F T
    rw [parseval hb hmeas hbound north J a]
    simp [a]
  have hpow (x : Ω) : (F x)^(q/2) = ‖T x‖ ^ q := by
    unfold F
    rw [← Real.rpow_mul (norm_nonneg _), show 2*(q/2) = q by ring]
  have hgi : Integrable ((fun z : ℝ => z^(q/2)) ∘ F) μ := by
    simp only [Function.comp_def, hpow]
    exact finite_moment hq0.le hb hmeas hbound J a
  have hmean := (convexOn_rpow (show 1 ≤ q/2 by linarith)).map_integral_le
    (by fun_prop (disch := positivity)) isClosed_Ici
    (Filter.Eventually.of_forall (fun x => show 0 ≤ F x by unfold F; positivity))
    hFi hgi
  simp only [hint, hpow] at hmean
  have hK' : (J.card:ℝ)^(q/2) ≤ (K * (J.card:ℝ)^(1/2-1/q))^q * J.card := by
    refine hmean.trans ?_
    simpa only [a, norm_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] using hK a
  have hid : ((J.card:ℝ)^(1/2-1/q))^q * J.card = (J.card:ℝ)^(q/2) := by
    rw [← Real.rpow_mul hn.le, ← Real.rpow_add_one hn.ne']
    congr 1
    field_simp
    ring
  rw [Real.mul_rpow hKnonneg (by positivity), mul_assoc, hid] at hK'
  have hpowK : 1 ≤ K^q := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (q/2))
    rwa [one_mul]
  rw [← Real.one_rpow q] at hpowK
  exact (Real.rpow_le_rpow_iff zero_le_one hKnonneg hq0).mp hpowK

end DJR.Interpolation
