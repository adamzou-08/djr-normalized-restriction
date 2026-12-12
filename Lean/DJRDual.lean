import DJRDualBase
import DJRProblem

/-! Exact duality, with each operator normalized by its own sample size. -/
noncomputable section
namespace DJR
open MeasureTheory Filter
open scoped ENNReal
open _root_.DJR.Dual

variable {p r C b : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)}

theorem dual_of_restriction (sys : System μ φ b) (hpr : p.HolderConjugate r)
    (hC : 0 ≤ C)
    (h : ∀ a : Fin m → ℂ, (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ≤
      C^p * (∑ i ∈ J, ‖a i‖ ^ p)) (f : Ω → ℂ) (hf : MemLp f (ENNReal.ofReal r) μ)
    (hf1 : (∫ x, ‖f x‖ ^ r ∂μ) ≤ 1) :
    (∑ i ∈ J, ‖∫ x, f x * star (φ i x) ∂μ‖^r)^(1/r) ≤ C := by
  apply finite_witness (z := fun i => ∫ x, f x * star (φ i x) ∂μ) hpr.symm hC
  intro a
  let g := fun x => ∑ i ∈ J, a i * φ i x
  have hg : MemLp g (ENNReal.ofReal p) μ :=
    synthesis_memLp sys.measurable sys.bounded J a p
  have hr : 1 ≤ r := hpr.symm.lt.le
  have hfint := hf.integrable (ENNReal.one_le_ofReal.mpr hr)
  have hfn : 0 ≤ (∫ x, ‖f x‖ ^ r ∂μ) := integral_nonneg fun _ => by positivity
  have hgn : 0 ≤ (∫ x, ‖g x‖ ^ p ∂μ) := integral_nonneg fun _ => by positivity
  have hnn : 0 ≤ (∑ i ∈ J, ‖a i‖ ^ p) := Finset.sum_nonneg fun _ _ => by positivity
  have hp := hpr.pos
  have hr' := hpr.symm.pos
  rw [← pair_eq sys.measurable sys.bounded hfint J a]
  calc
    _ ≤ ∫ x, ‖f x * star (g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp_rw [norm_mul, norm_star]
    _ ≤ (∫ x, ‖f x‖ ^ r ∂μ) ^ (1/r) * (∫ x, ‖g x‖ ^ p ∂μ) ^ (1/p) :=
      integral_mul_norm_le_Lp_mul_Lq hpr.symm hf hg
    _ ≤ 1 * (C^p * (∑ i ∈ J, ‖a i‖ ^ p)) ^ (1/p) :=
      mul_le_mul (Real.rpow_le_one hfn hf1 (by positivity))
        (Real.rpow_le_rpow hgn (h a) (by positivity)) (by positivity) zero_le_one
    _ = _ := by
      rw [one_mul, Real.mul_rpow (Real.rpow_nonneg hC _) hnn, one_div,
        Real.rpow_rpow_inv hC hp.ne']

theorem restriction_of_dual (sys : System μ φ b) (hpr : p.HolderConjugate r)
    (hC : 0 ≤ C)
    (hu : ∀ f : Ω → ℂ, MemLp f (ENNReal.ofReal r) μ →
      (∫ x, ‖f x‖^r ∂μ) ≤ 1 →
        (∑ i ∈ J, ‖∫ x, f x * star (φ i x) ∂μ‖^r)^(1/r) ≤ C) :
    ∀ a : Fin m → ℂ, (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ≤
      C^p * (∑ i ∈ J, ‖a i‖ ^ p) := by
  intro a
  have hp := hpr.pos
  have hnn : 0 ≤ (∑ i ∈ J, ‖a i‖ ^ p) := Finset.sum_nonneg fun _ _ => by positivity
  have hgn : 0 ≤ ∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ := integral_nonneg fun _ => by positivity
  have haux : (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ^ (1/p) ≤
      C * (∑ i ∈ J, ‖a i‖ ^ p) ^ (1/p) := by
    apply integral_witness hpr (synthesis_memLp sys.measurable sys.bounded J a p) (by positivity)
    intro f hf hf1
    have hfi := hf.integrable (ENNReal.one_le_ofReal.mpr hpr.symm.lt.le)
    rw [pair_eq sys.measurable sys.bounded hfi J a]
    let z := fun i => ∫ x, f x * star (φ i x) ∂μ
    calc
      _ ≤ ∑ i ∈ J, ‖z i * star (a i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ J, ‖z i‖ * ‖a i‖ := by simp_rw [norm_mul, norm_star]
      _ ≤ (∑ i ∈ J, ‖z i‖^r)^(1/r) * (∑ i ∈ J, ‖a i‖^p)^(1/p) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg J hpr.symm
          (fun i _ => norm_nonneg (z i)) (fun i _ => norm_nonneg (a i))
      _ ≤ _ := mul_le_mul_of_nonneg_right (hu f hf hf1) (by positivity)
  have h := Real.rpow_le_rpow (by positivity) haux hp.le
  rwa [Real.mul_rpow hC (Real.rpow_nonneg hnn _), one_div,
    Real.rpow_inv_rpow hgn hp.ne', Real.rpow_inv_rpow hnn hp.ne'] at h

theorem bound_iff_dual (sys : System μ φ b) (hpr : p.HolderConjugate r)
    (hC : 0 ≤ C) : Bound μ φ J p C ↔
      ∀ f : Ω → ℂ, MemLp f (ENNReal.ofReal r) μ →
       (∫ x, ‖f x‖^r ∂μ) ≤ 1 →
        (∑ i ∈ J, ‖∫ x, f x * star (φ i x) ∂μ‖^r)^(1/r) ≤
         C * (J.card : ℝ)^(1/2-1/p) := by
  have hCJ : 0 ≤ C * (J.card : ℝ)^(1/2-1/p) := by positivity
  exact ⟨dual_of_restriction (J := J) sys hpr hCJ,
    restriction_of_dual (J := J) sys hpr hCJ⟩

end DJR
