import DJRDualTruncate
import DJRInterpolation
import ClassBounds

/-! Uniform control of the mass on every finite set, using diagonal interpolation. -/
noncomputable section
namespace DJR
open MeasureTheory Filter

variable {p r b : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {φ : Fin m → Ω → ℂ}

theorem smallSets_of_dual (sys : System μ φ b) (hb : 1 ≤ b)
    (hpr : p.HolderConjugate r) (hp : 2 < p) {Z : Set (Coords m)}
    (hz : ∀ z ∈ Z, ∃ f : Ω → ℂ, MemLp f (ENNReal.ofReal r) μ ∧
      (∫ x, ‖f x‖^r ∂μ) ≤ 1 ∧ z = fun i => ∫ x, f x * star (φ i x) ∂μ) :
    smallSets Z b p r := by
  intro z hZ S
  obtain ⟨f, hf, hf1, rfl⟩ := hz z hZ
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hp0 : 0 < p := hpr.pos
  have hr := hpr.symm.pos
  unfold portion
  rcases S.eq_empty_or_nonempty with he|hne
  · rw [he, Finset.sum_empty]; positivity
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hcap := Interpolation.cap hp.le hb hne sys.measurable sys.bounded sys.ortho
  have h := (bound_iff_dual (J := S) sys hpr
    (show 0 ≤ b^(1-2/p)*(S.card:ℝ)^((1-2/p)/2) by positivity)).mp hcap f hf hf1
  have h' := Real.rpow_le_rpow (by positivity) h hr.le
  have hc : (1-2/p) * r = 1-r/p := by
    have hm := hpr.sub_one_mul_conj
    field_simp
    linarith
  rw [one_div r, Real.rpow_inv_rpow (by positivity) hr.ne', mul_assoc,
    ← Real.rpow_add hn, show (1-2/p)/2+(1/2-1/p) = 1-2/p by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn.le, hc] at h'
  apply h'.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.rpow_le_rpow (by positivity)
    (Real.rpow_le_self_of_one_le hb (by linarith [show (0:ℝ) ≤ 2/p by positivity])) hr.le

end DJR
