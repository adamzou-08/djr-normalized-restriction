import DJRInterpolation
import Mathlib.Topology.Order.Monotone

/-! Existence and exact interpretation of the least normalized constant. -/

namespace DJR.Interpolation
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m : ℕ} {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)} {p b K K' : ℝ}

/-- Fixed coefficient tests define closed inequalities in the candidate bound.
Taking their intersection does not require a countability assumption. -/
theorem closed_constants (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (J : Finset (Fin m))
    (hp : 0 ≤ p) : IsClosed {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k} := by
  let I (a : Fin m → ℂ) := ∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ
  let R (a : Fin m → ℂ) (k : ℝ) :=
    (k * (J.card : ℝ)^(1/2-1/p))^p * (∑ i ∈ J, ‖a i‖ ^ p)
  have hs : {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k} =
      Set.Ici 0 ∩ ⋂ (a : Fin m → ℂ), {k : ℝ | I a ≤ R a k} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
    rfl
  rw [hs]
  apply isClosed_Ici.inter
  apply isClosed_iInter
  intro a
  exact isClosed_le continuous_const (show Continuous (R a) by unfold R; fun_prop)

theorem bound_mono (hp : 0 ≤ p) (hk : 0 ≤ K) (h : Bound μ φ J p K)
    (hkk : K ≤ K') : Bound μ φ J p K' := by
  intro a
  refine (h a).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ hp
  exact mul_le_mul_of_nonneg_right hkk (by positivity)

/-- The least positive-test bound is attained. -/
theorem exists_isKStar [IsProbabilityMeasure μ] (hp : 2 ≤ p) (hb : 1 ≤ b)
    (hJ : J.Nonempty) (hφ : System μ φ b) : ∃ K, IsKStar μ φ J p K := by
  let s := {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k}
  have hb0 := zero_le_one.trans hb
  have hs : s.Nonempty := ⟨_, by positivity, cap hp hb hJ hφ.measurable hφ.bounded hφ.ortho⟩
  have lower : BddBelow s := ⟨0, fun _ h => h.1⟩
  have cs : IsClosed s := closed_constants μ φ J (by linarith)
  exact ⟨sInf s, cs.csInf_mem hs lower, fun _ h => csInf_le lower h⟩

/-- This equivalence allows either a predicate of bounds or comparison of constants. -/
theorem isKStar_le_iff (hp : 0 ≤ p) (hK : IsKStar μ φ J p K) (hk : 0 ≤ K') :
    K ≤ K' ↔ Bound μ φ J p K' :=
  ⟨bound_mono hp hK.1.1 hK.1.2, fun h => hK.2 ⟨hk,h⟩⟩

theorem isKStar_bounds [IsProbabilityMeasure μ] (hp : 2 ≤ p) (hb : 1 ≤ b)
    (hJ : J.Nonempty) (hφ : System μ φ b) (hK : IsKStar μ φ J p K) :
    1 ≤ K ∧ K ≤ b^(1-2/p)*(J.card : ℝ)^((1-2/p)/2) := by
  have hb0 := zero_le_one.trans hb
  exact ⟨one_le hp hb hJ hφ.measurable hφ.bounded hφ.ortho hK.1.2 hK.1.1,
    hK.2 ⟨by positivity, cap hp hb hJ hφ.measurable hφ.bounded hφ.ortho⟩⟩

end DJR.Interpolation
