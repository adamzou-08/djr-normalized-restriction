import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integral estimates for finite complex systems. All norms of functions
are taken with respect to the original probability measure. -/
open MeasureTheory
open scoped ComplexConjugate

namespace DJR.Interpolation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {φ : Fin m → Ω → ℂ} {b : ℝ}

/-- All powers used in the argument have finite integrals. -/
theorem finite_moment {p : ℝ} (hp : 0 ≤ p) (_hb : 1 ≤ b)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (J : Finset (Fin m)) (a : Fin m → ℂ) :
    Integrable (fun x => ‖∑ i ∈ J, a i * φ i x‖ ^ p) μ := by
  have hm : AEStronglyMeasurable (fun x => ∑ i ∈ J, a i * φ i x) μ :=
    J.aestronglyMeasurable_fun_sum (fun i _ => aestronglyMeasurable_const.mul (hmeas i))
  apply Integrable.of_bound ((hm.norm.aemeasurable.pow_const p).aestronglyMeasurable)
    ((∑ i ∈ J, ‖a i‖ * b)^p)
  filter_upwards [ae_all_iff.mpr hbound] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply Real.rpow_le_rpow (norm_nonneg _) _ hp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

/-- Expand the square using integral orthogonality of the original family. -/
theorem parseval (hb : 1 ≤ b)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (north : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i = j then 1 else 0)
    (J : Finset (Fin m)) (a : Fin m → ℂ) :
    (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ (2:ℝ) ∂μ) = ∑ i ∈ J, ‖a i‖ ^ (2:ℝ) := by
  have hprod (i j : Fin m) : Integrable (fun x => φ i x * star (φ j x)) μ := by
    apply Integrable.of_bound ((hmeas i).mul (hmeas j).star) (b * b)
    filter_upwards [hbound i, hbound j] with x hi hj
    simp only [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star]
    exact mul_le_mul hi hj (norm_nonneg _) (by linarith)
  let T (i j : Fin m) (x : Ω) := (a i * star (a j)) * (φ i x * star (φ j x))
  have hi (i j : Fin m) : Integrable (T i j) μ := (hprod i j).const_mul _
  have hexpand (x : Ω) :
      (↑(‖∑ i ∈ J, a i * φ i x‖ ^ (2:ℝ)) : ℂ) = ∑ i ∈ J, ∑ j ∈ J, T i j x := by
    rw [Real.rpow_two, Complex.sq_norm, ← Complex.mul_conj]
    change (∑ i ∈ J, a i * φ i x) * star (∑ i ∈ J, a i * φ i x) = _
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul]
    unfold T
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [hexpand]
  rw [integral_finsetSum J (fun i _ => integrable_finsetSum J (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i him => ?_
  rw [integral_finsetSum J (fun j _ => hi i j)]
  simp only [T, integral_const_mul, north]
  rw [Finset.sum_eq_single_of_mem i him]
  · simp only [ite_true, mul_one, Real.rpow_two, Complex.sq_norm]
    exact Complex.mul_conj _
  · intro j _ hji
    simp [Ne.symm hji]

end DJR.Interpolation
