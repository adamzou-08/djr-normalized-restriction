import Upper
import DJRInterpolationActual
import DJRCorollary

/-!
Main statements. The ordering of the quantifiers is important: C is fixed
before the probability space, system, sample size and deviation parameter.
The numerical constant kStar is defined using all complex coefficient
vectors. Theorem kStar_isLeast justifies the infimum in its definition.
-/
open MeasureTheory Finset
open scoped Classical
namespace DJR
noncomputable section
universe v

/-- Theorem (A), with c = 1 allowed by the choice of the additive constant.
The numerator counts failing sets, not failing coefficient vectors. -/
theorem concentration {p b ε : ℝ} (hp : 2 < p) (hb : 1 ≤ b) (he : 0 < ε) (he' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ} (φ : Fin m → Ω → ℂ), System μ φ b →
    ∀ n : ℕ, 1 ≤ n → n ≤ m → ∀ h : ℝ, Real.sqrt n ≤ h → h ≤ n →
      ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
        (1+ε)*Real.sqrt ((n:ℝ)/m)*kStar μ φ univ p + C*(h/Real.sqrt n)^(1-2/p) <
          kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
      Real.exp (-h * Real.log (Real.exp 1 / ((n:ℝ) / m))) := by
  obtain ⟨C,hC,ha⟩ := upper_uniform.{v} hp hb he he'
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ m φ sys n hn hnm h hlo hhi
  simpa only [neg_one_mul] using true_upper_tail hp.le hb sys he hC (ha sys) hn hnm hlo hhi

/-- A uniform choice of constants for all 2 ≤ q ≤ p, including q = p.
The lower and upper size constants are explicit, even when the nominal
sample size is less than one. -/
theorem selection_endpoint {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 2 ≤ q → q ≤ p →
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ, System μ φ b →
      ∃ J : Finset (Fin m), J.Nonempty ∧
        (2*b^2)⁻¹ * ((m:ℝ)/(kStar μ φ univ q)^2)^(q/p) ≤ (J.card:ℝ) ∧
        (J.card:ℝ) ≤ (1+b^2)*((m:ℝ)/(kStar μ φ univ q)^2)^(q/p) ∧
        kStar μ φ J p ≤ C := by
  obtain ⟨C,hC,ha⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hC' : 0 < C+2*b := by linarith
  refine ⟨C+2*b,hC',?_⟩
  intro q hq hpq Ω _ μ _ m hm φ sys
  have hU : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨J,hJ,hlo,hhi,hK⟩ := selection_of_upper hp hq hpq hb hm hC zero_lt_one sys
    (kStar_isLeast hq hb hU sys) (ha sys)
  exact ⟨J,hJ,hlo,hhi,(kStar_isLeast hp.le hb hJ sys).2 ⟨hC'.le,hK⟩⟩

/-- Demeter--Jung--Ryou, Conjecture 4.2 in arXiv:2411.04248v1, page 15.
This statement spells out the system hypotheses and the size bounds.
Indexing by Fin m is an enumeration of the finite orthonormal family. -/
theorem conjecture_4_2 {q p b : ℝ} (hq : 2 ≤ q) (hqp : q < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ,
      (∀ i, AEStronglyMeasurable (φ i) μ) →
      (∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) →
      (∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0) →
      ∃ J : Finset (Fin m), J.Nonempty ∧
        (2*b^2)⁻¹ * ((m:ℝ)/(kStar μ φ univ q)^2)^(q/p) ≤ (J.card:ℝ) ∧
        (J.card:ℝ) ≤ (1+b^2)*((m:ℝ)/(kStar μ φ univ q)^2)^(q/p) ∧
        kStar μ φ J p ≤ C := by
  obtain ⟨C,hC,h⟩ := selection_endpoint.{v} (hq.trans_lt hqp) hb
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ m hm φ hφ hbound horth
  exact h q hq hqp.le μ hm φ ⟨hφ,hbound,horth⟩

#print axioms concentration
#print axioms selection_endpoint
#print axioms conjecture_4_2
end
end DJR
