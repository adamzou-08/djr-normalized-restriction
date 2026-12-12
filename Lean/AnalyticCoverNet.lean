import AnalyticCover
import ClassBounds

/-! Coordinate and function-class interfaces for (B). -/
noncomputable section
namespace DJR.AnalyticCover
open MeasureTheory
open scoped ENNReal
universe v

theorem net {s b : ℝ} (hs : 1 < s) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ}, 1 ≤ m →
      System μ φ b → ∀ {Z : Set (Ω → ℂ)}, Z.Nonempty → ∀ {R : ℝ}, 0 < R →
      (∀ f ∈ Z, MemLp f (ENNReal.ofReal s) μ ∧ (∫ x, ‖f x‖^s ∂μ) ≤ R^s) →
      netBound ((fun (f : Ω → ℂ) i => ∫ x, f x * star (φ i x) ∂μ) '' Z) C R := by
  obtain ⟨C,hC,h⟩ := cover.{v} hs hb
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ m φ hm sys Z hZ R hR hball u hu
  obtain ⟨T,hT,hsub,hlog,hcov⟩ := h μ hm φ sys.measurable sys.bounded Z hZ hu hR hball
  refine ⟨T,hT,hsub,hlog,?_⟩
  rintro z ⟨f,hf,rfl⟩
  exact hcov f hf

theorem netSet {s b : ℝ} (hs : 1 < s) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ}, 1 ≤ m →
      System μ φ b → ∀ {Z : Set (Coords m)}, Z.Nonempty → ∀ {R : ℝ}, 0 < R →
      (∀ z ∈ Z, ∃ f : Ω → ℂ, MemLp f (ENNReal.ofReal s) μ ∧
        (∫ x, ‖f x‖^s ∂μ) ≤ R^s ∧ z = (fun i => ∫ x, f x * star (φ i x) ∂μ)) →
      netBound Z C R := by
  obtain ⟨C,hC,h⟩ := net.{v} hs hb
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ m φ hm sys Z hZ R hR hball
  let z := fun (f : Ω → ℂ) i => ∫ x, f x * star (φ i x) ∂μ
  let W := {f : Ω → ℂ | MemLp f (ENNReal.ofReal s) μ ∧ (∫ x, ‖f x‖^s ∂μ) ≤ R^s ∧ z f ∈ Z}
  have eq : z '' W = Z := by
    apply Set.Subset.antisymm
    · rintro x ⟨f,hf,rfl⟩
      exact hf.2.2
    · intro x hx
      obtain ⟨f,hf,hfR,e⟩ := hball x hx
      rw [e] at hx
      exact ⟨f,⟨hf,hfR,hx⟩,e.symm⟩
  have hw : W.Nonempty := (Set.image_nonempty.mp (eq.symm ▸ hZ))
  rw [←eq]
  exact h hm sys hw hR (fun _ hf => ⟨hf.1,hf.2.1⟩)

#print axioms netSet
end DJR.AnalyticCover
