import DJRInterpolationActual
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! A reader-facing characterization of the restriction constant. The
coefficient functions here have domain the chosen subsystem itself. The two
norms are Mathlib's lpNorm on the probability space and on counting measure.
We supply MemLp certificates so there is no appeal to a default value of a
norm outside its domain. -/
open MeasureTheory
namespace DJR
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)} {p b K : ℝ}

/-- The synthesis of each finite coefficient vector belongs to the asserted
space, even before applying the restriction bound. -/
theorem synthesis_memLp (hφ : System μ φ b) (a : J → ℂ) :
    MemLp (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (fun x => ∑ i : J, a i * φ i x) μ :=
    Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
      aestronglyMeasurable_const.mul (hφ.measurable i)
  apply MemLp.of_bound hm (∑ i : J, ‖a i‖ * b)
  filter_upwards [ae_all_iff.mpr hφ.bounded] with x hx
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

/-- The coefficient domain is finite with counting measure. -/
theorem coefficient_memLp (a : J → ℂ) :
    MemLp a (ENNReal.ofReal p) Measure.count := by
  apply MemLp.of_bound (measurable_of_countable a).aestronglyMeasurable (∑ i : J, ‖a i‖)
  exact Filter.Eventually.of_forall fun i =>
    Finset.single_le_sum (f := fun j => ‖a j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem bound_iff_lpNorm (hp : 0 < p) (hφ : System μ φ b) (hK : 0 ≤ K) :
    Bound μ φ J p K ↔
    ∀ a : J → ℂ, lpNorm (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ ≤
      K * (J.card:ℝ)^(1/2-1/p) * lpNorm a (ENNReal.ofReal p) Measure.count := by
  have key (a : Fin m → ℂ) :
      ((∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ≤
        (K * (J.card:ℝ)^(1/2-1/p))^p * (∑ i ∈ J, ‖a i‖^p)) ↔
      lpNorm (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ ≤
        K * (J.card:ℝ)^(1/2-1/p) *
        lpNorm (fun i : J => a i) (ENNReal.ofReal p) Measure.count := by
    have ht := (synthesis_memLp (p := p) hφ (fun i : J => a i)).aestronglyMeasurable
    have ha := (coefficient_memLp (p := p) (fun i : J => a i)).aestronglyMeasurable
    have hep := (ENNReal.ofReal_pos.mpr hp).ne'
    rw [lpNorm_eq_integral_norm_rpow_toReal hep ENNReal.ofReal_ne_top ht,
        lpNorm_eq_integral_norm_rpow_toReal hep ENNReal.ofReal_ne_top ha,
        ENNReal.toReal_ofReal hp.le, integral_count,
        Finset.sum_coe_sort J (fun i => ‖a i‖^p)]
    simp_rw [show ∀ x, (∑ i : J, a i * φ i x) = ∑ i ∈ J, a i * φ i x from
      fun x => Finset.sum_coe_sort J (fun i => a i * φ i x)]
    have hi : 0 ≤ ∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ :=
      integral_nonneg fun _ => by positivity
    rw [← Real.rpow_le_rpow_iff hi (by positivity) (inv_pos.mpr hp),
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (by positivity) hp.ne']
  constructor
  · intro H a
    let A (i : Fin m) := if hi : i ∈ J then a ⟨i,hi⟩ else 0
    have ha : (fun i : J => A i) = a := by
      funext i
      simp [A]
    have h := (key A).mp (H A)
    simpa only [show ∀ i : J, A i = a i from fun i => congrFun ha i] using h
  · intro H a
    exact (key a).mpr (H fun i => a i)

/-- The numerical K-star is exactly the smallest admissible nonnegative
constant in the norm inequality with complex coefficients. -/
theorem kStar_norm_characterization (hp : 2 ≤ p) (hb : 1 ≤ b)
    (hJ : J.Nonempty) (hφ : System μ φ b) :
    IsLeast {K : ℝ | 0 ≤ K ∧ ∀ a : J → ℂ,
      lpNorm (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ ≤
      K * (J.card:ℝ)^(1/2-1/p) * lpNorm a (ENNReal.ofReal p) Measure.count}
      (kStar μ φ J p) := by
  have hk := kStar_isLeast hp hb hJ hφ
  have hp0 : 0 < p := by linarith
  exact ⟨⟨hk.1.1, (bound_iff_lpNorm hp0 hφ hk.1.1).mp hk.1.2⟩,
    fun K h => hk.2 ⟨h.1, (bound_iff_lpNorm hp0 hφ h.1).mpr h.2⟩⟩

end
end DJR
