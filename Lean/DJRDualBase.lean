import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Duality on a finite set and on a probability space, with explicit norming vectors. -/
noncomputable section
namespace DJR.Dual
open MeasureTheory Filter
open scoped ENNReal

variable {p q r s C b : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {φ : Fin m → Ω → ℂ}

def witness (p : ℝ) (z : ℂ) : ℂ := (↑(‖z‖ ^ (p - 2)) : ℂ) * z

theorem witness_norm {z : ℂ} (hpr : p.HolderConjugate r) :
    ‖witness p z‖ ^ r = ‖z‖ ^ p := by
  by_cases hz : z = 0
  · simp [hz, witness, Real.zero_rpow hpr.ne_zero, Real.zero_rpow hpr.symm.ne_zero]
  have hz' := norm_pos_iff.mpr hz
  have h : ‖witness p z‖ = ‖z‖ ^ (p-1) := by
    rw [witness, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hz' _), show p-1=p-2+1 by ring, Real.rpow_add hz',
      Real.rpow_one]
  rw [h, ← Real.rpow_mul hz'.le, hpr.sub_one_mul_conj]

theorem witness_pair (hp : 0 < p) (z : ℂ) :
    witness p z * star z = (↑(‖z‖ ^ p) : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, witness, Real.zero_rpow hp.ne']
  have hs : z * star z = (↑(‖z‖^2) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [witness, mul_assoc, hs, ← Complex.ofReal_mul, ← Real.rpow_two,
    ← Real.rpow_add (norm_pos_iff.mpr hz), sub_add_cancel]

theorem pair_witness (hp : 0 < p) (z : ℂ) :
    z * star (witness p z) = (↑(‖z‖ ^ p) : ℂ) := by
  simpa [star_mul, Complex.star_def] using congrArg star (witness_pair hp z)

theorem mul_root (hpr : p.HolderConjugate r) (x : ℝ) (hx : 0 < x) :
    x ^ (1 / p) * x ^ (1 / r) = x := by
  rw [one_div, one_div, ← Real.rpow_add hx, hpr.inv_add_inv_eq_one, Real.rpow_one]

theorem root_le (hpr : p.HolderConjugate r) (hC : 0 ≤ C)
    {x : ℝ} (hx : 0 ≤ x) (h : x ≤ C * x ^ (1 / r)) :
    x ^ (1 / p) ≤ C := by
  rcases hx.eq_or_lt with he|hp
  · rwa [← he, Real.zero_rpow (one_div_ne_zero hpr.ne_zero)]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (1 / r))
  rwa [mul_root hpr x hp]

theorem lp_mass_integrable {g : Ω → ℂ} (hp : 0 < p)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖g x‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

theorem lp_of_integrable {g : Ω → ℂ} (hp : 0 < p)
    (hm : AEStronglyMeasurable g μ) (hg : Integrable (fun x => ‖g x‖ ^ p) μ) :
    MemLp g (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hp.le] using hg

theorem witness_memLp (hpr : p.HolderConjugate r) {g : Ω → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    MemLp (fun x => witness p (g x)) (ENNReal.ofReal r) μ := by
  apply lp_of_integrable hpr.symm.pos
  · have h1 : AEStronglyMeasurable (fun x => ‖g x‖ ^ (p - 2)) μ :=
      (hg.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h1).mul hg.aestronglyMeasurable
  · simp_rw [witness_norm hpr]
    exact lp_mass_integrable hpr.pos hg

theorem integral_witness (hpr : p.HolderConjugate r) {g : Ω → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hC : 0 ≤ C)
    (hu : ∀ f : Ω → ℂ, MemLp f (ENNReal.ofReal r) μ →
      (∫ x, ‖f x‖ ^ r ∂μ) ≤ 1 → ‖∫ x, f x * star (g x) ∂μ‖ ≤ C) :
    (∫ x, ‖g x‖ ^ p ∂μ) ^ (1 / p) ≤ C := by
  let A := ∫ x, ‖g x‖^p ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
  apply root_le hpr hC hA
  rcases hA.eq_or_lt with he|ha
  · rw [← he]; positivity
  let t := A ^ (1 / r)
  have ht : 0 < t := Real.rpow_pos_of_pos ha _
  have ht' : t ^ r = A := by
    dsimp [t]
    rw [one_div, Real.rpow_inv_rpow hA hpr.symm.ne_zero]
  have h := hu _ ((witness_memLp hpr hg).const_mul (↑t⁻¹ : ℂ)) (by
    simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      Real.mul_rpow (inv_nonneg.mpr ht.le) (norm_nonneg _), witness_norm hpr]
    rw [integral_const_mul, Real.inv_rpow ht.le, ht']
    exact (inv_mul_cancel₀ ha.ne').le)
  simp_rw [mul_assoc, witness_pair hpr.pos] at h
  rw [integral_const_mul, integral_complex_ofReal, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), abs_of_nonneg hA] at h
  rw [mul_comm C]
  exact (inv_mul_le_iff₀ ht).mp h

theorem finite_witness {J : Finset (Fin m)} {z : Fin m → ℂ}
    (hpr : p.HolderConjugate r) (hC : 0 ≤ C)
    (hu : ∀ a : Fin m → ℂ, ‖∑ i ∈ J, z i * star (a i)‖ ≤
      C * (∑ i ∈ J, ‖a i‖ ^ r) ^ (1 / r)) :
    (∑ i ∈ J, ‖z i‖ ^ p) ^ (1 / p) ≤ C := by
  have hn : 0 ≤ ∑ i ∈ J, ‖z i‖ ^ p := Finset.sum_nonneg fun _ _ => by positivity
  apply root_le hpr hC hn
  have h := hu (fun i => witness p (z i))
  simp_rw [witness_norm hpr, pair_witness hpr.pos] at h
  rwa [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at h

variable [IsFiniteMeasure μ]

theorem synthesis_memLp (hm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) (J : Finset (Fin m))
    (a : Fin m → ℂ) (p : ℝ) :
    MemLp (fun x => ∑ i ∈ J, a i * φ i x) (ENNReal.ofReal p) μ :=
  memLp_finsetSum J (f := fun i x => a i * φ i x) fun i _ =>
    (MemLp.of_bound (hm i) b (hb i)).const_mul _

omit [IsFiniteMeasure μ] in
theorem pair_integrable (hm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) {f : Ω → ℂ}
    (hf : Integrable f μ) (i : Fin m) :
    Integrable (fun x => f x * star (φ i x)) μ := by
  refine hf.mul_bdd (c := b) (continuous_star.comp_aestronglyMeasurable (hm i)) ?_
  simpa only [norm_star, Function.comp_apply] using hb i

omit [IsFiniteMeasure μ] in
theorem pair_eq (hm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) {f : Ω → ℂ}
    (hf : Integrable f μ) (J : Finset (Fin m)) (a : Fin m → ℂ) :
    (∫ x, f x * star (∑ i ∈ J, a i * φ i x) ∂μ) =
      ∑ i ∈ J, (∫ x, f x * star (φ i x) ∂μ) * star (a i) := by
  simp_rw [star_sum, Finset.mul_sum, star_mul, ← mul_assoc]
  rw [integral_finsetSum J (f := fun i x => f x * star (φ i x) * star (a i))
    (fun i _ => (pair_integrable hm hb hf i).mul_const _)]
  simp_rw [integral_mul_const]

end DJR.Dual
