import Selection
import DJRInterpolationNorm

/-! A statement containing *no* project-defined notation. -/
namespace DJR
open MeasureTheory Finset
universe v

/-- The normalized selection theorem in ordinary norm notation.
The population constant is constructed inside the conclusion. Both coefficient
norms use counting measure and each sum is indexed by its own coefficient space. -/
theorem normalized_selection {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 2 ≤ q → q ≤ p →
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ,
      (∀ i, AEStronglyMeasurable (φ i) μ) →
      (∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) →
      (∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0) →
      ∃ K : ℝ, 1 ≤ K ∧
        IsLeast {k : ℝ | 0 ≤ k ∧ ∀ a : Fin m → ℂ,
          lpNorm (fun x => ∑ i, a i * φ i x) (ENNReal.ofReal q) μ ≤
            k * (m:ℝ)^(1/2-1/q) * lpNorm a (ENNReal.ofReal q) Measure.count} K ∧
        ∃ J : Finset (Fin m), J.Nonempty ∧
          (2*b^2)⁻¹ * ((m:ℝ)/K^2)^(q/p) ≤ (J.card:ℝ) ∧
          (J.card:ℝ) ≤ (1+b^2)*((m:ℝ)/K^2)^(q/p) ∧
          ∀ a : J → ℂ,
            lpNorm (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ ≤
              C * (J.card:ℝ)^(1/2-1/p) * lpNorm a (ENNReal.ofReal p) Measure.count := by
  obtain ⟨C,hC,hselect⟩ := selection_endpoint.{v} hp hb
  refine ⟨C,hC,?_⟩
  intro q hq hpq Ω _ μ _ m hm φ hmeas hbound hortho
  have sys : System μ φ b := ⟨hmeas,hbound,hortho⟩
  have hU : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨J,hJ,hlo,hhi,hkp⟩ := hselect q hq hpq μ hm φ sys
  have hK := kStar_isLeast hq hb hU sys
  have hK1 := (kStar_bounds hq hb hU sys).1
  refine ⟨_,hK1,?_,J,hJ,hlo,hhi,?_⟩
  · have heq (k : ℝ) (hk : 0 ≤ k) : Bound μ φ univ q k ↔
        ∀ a : Fin m → ℂ, lpNorm (fun x => ∑ i, a i * φ i x) (ENNReal.ofReal q) μ ≤
          k * (m:ℝ)^(1/2-1/q) * lpNorm a (ENNReal.ofReal q) Measure.count := by
      have hq0 : 0 < q := by linarith
      have hep := (ENNReal.ofReal_pos.mpr hq0).ne'
      unfold Bound
      rw [card_univ, Fintype.card_fin]
      apply forall_congr'
      intro a
      have ht : AEStronglyMeasurable (fun x => ∑ i, a i * φ i x) μ :=
        Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
          aestronglyMeasurable_const.mul (hmeas i)
      have ha : AEStronglyMeasurable a Measure.count :=
        (measurable_of_countable a).aestronglyMeasurable
      rw [lpNorm_eq_integral_norm_rpow_toReal hep ENNReal.ofReal_ne_top ht,
          lpNorm_eq_integral_norm_rpow_toReal hep ENNReal.ofReal_ne_top ha,
          ENNReal.toReal_ofReal hq0.le, integral_count]
      have hi : 0 ≤ ∫ x, ‖∑ i, a i * φ i x‖ ^ q ∂μ :=
        integral_nonneg fun _ => by positivity
      rw [← Real.rpow_le_rpow_iff hi (by positivity) (inv_pos.mpr hq0),
          Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (by positivity) hq0.ne']
    exact ⟨⟨hK.1.1,(heq _ hK.1.1).mp hK.1.2⟩, fun _ h => hK.2 ⟨h.1,(heq _ h.1).mpr h.2⟩⟩
  · have hkp' := kStar_isLeast hp.le hb hJ sys
    exact (bound_iff_lpNorm (by linarith : 0 < p) sys hC.le).mp
      ((Interpolation.isKStar_le_iff (by linarith) hkp' hC.le).mp hkp)

#print axioms normalized_selection
end DJR
