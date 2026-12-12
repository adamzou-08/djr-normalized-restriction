import AnalyticCoverEnergy
import EntropyBound
import Mathlib.Tactic.FinCases

/-! Integration of the polynomial majorant and four complex update directions. -/
noncomputable section
namespace DJR.AnalyticCover
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s b R C : ℝ} {n : ℕ} {f g v : Ω → ℂ}

def Smooth (n : ℕ) (b C : ℝ) : Prop :=
  ∀ g v : ℂ, ‖v‖ ≤ b → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
    energy n (g + y * v) ≤ energy n g + y * (grad n g * conj v).re +
      C * y^2 * (1 + energy n g)

def dir (j : Fin 4) : ℂ :=
  if j.val = 0 then 1 else if j.val = 1 then -1 else
  if j.val = 2 then Complex.I else -Complex.I

theorem dir_norm (j : Fin 4) : ‖dir j‖ = 1 := by fin_cases j <;> simp [dir]

theorem dir_slope (j : Fin 4) (z : ℂ) :
    Greedy.slope z j = -(z * conj (dir j)).re := by
  fin_cases j <;> simp [dir, Greedy.slope, Complex.mul_re]

theorem variation (j : Fin 4) (a z : ℂ) {R : ℝ} (hR : 0 < R) :
    (a * conj (dir j)).re - (z * conj (dir j)).re / (2 * R) =
    Greedy.slope (z - ((2 * R:ℝ):ℂ) * a) j / (2 * R) := by
  rw [dir_slope,sub_mul,Complex.sub_re,mul_assoc ((2 * R:ℝ):ℂ),Complex.re_ofReal_mul]
  field_simp
  ring

variable [IsProbabilityMeasure μ]

theorem mass_step (hn : Smooth n b C) (hg : g ∈ capped μ)
    (hvm : AEStronglyMeasurable v μ) (hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ b)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    mass μ n (g + fun x => (y:ℂ) * v x) ≤
      mass μ n g + y * (pair μ (fun x => grad n (g x)) v).re +
        C * y^2 * (1 + mass μ n g) := by
  have hv : v ∈ capped μ := ⟨hvm,b,hvb⟩
  have hg' := (capped μ).add_mem hg (cap_smul hv y)
  have hpair := pair_int (grad_int n hg) hv
  have hlinear : Integrable (fun x => (grad n (g x) * conj (v x)).re) μ := hpair.re
  have hlin : Integrable (fun x => energy n (g x) + y * (grad n (g x) * conj (v x)).re) μ :=
    (mass_int n hg).add (hlinear.const_mul y)
  have htail : Integrable (fun x => 1 + energy n (g x)) μ :=
    (integrable_const 1).add (mass_int n hg)
  have h : mass μ n (g + fun x => (y:ℂ) * v x) ≤
      ∫ x, energy n (g x) + y * (grad n (g x) * conj (v x)).re +
        C * y^2 * (1 + energy n (g x)) ∂μ := by
    apply integral_mono_ae (mass_int n hg') (hlin.add (htail.const_mul (C*y^2)))
    filter_upwards [hvb] with x hx
    exact hn (g x) (v x) hx y hy hy'
  have hre : (∫ x, (grad n (g x) * conj (v x)).re ∂μ) =
      (pair μ (fun x => grad n (g x)) v).re := integral_re hpair
  rw [integral_add hlin (htail.const_mul (C*y^2)), integral_add (mass_int n hg) (hlinear.const_mul y),
    integral_const_mul, integral_const_mul, hre, integral_add (integrable_const 1) (mass_int n hg),
    integral_const,probReal_univ,one_smul] at h
  exact h

theorem signed_step (hs : 1 < s) (hN : Real.conjExponent s ≤ (↑(2*n) : ℝ))
    (hR : 0 < R) (hf : MemLp f (ENNReal.ofReal s) μ)
    (hfR : (∫ x, ‖f x‖^s ∂μ) ≤ R^s) (hg : g ∈ capped μ)
    (hn : Smooth n b C) (hC : 0 < C) (hpg : potential μ n R f g ≤ 0)
    (hvm : AEStronglyMeasurable v μ) (hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ b)
    (j : Fin 4) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    potential μ n R f (g + fun x => (y:ℂ) * (dir j * v x)) ≤
      potential μ n R f g +
        y * (Greedy.slope (pair μ f v - ((2 * R:ℝ):ℂ) *
          pair μ (fun x => grad n (g x)) v) j / (2 * R)) + (3 * C) * y^2 := by
  have hv : v ∈ capped μ := ⟨hvm,b,hvb⟩
  have hvs := cap_smul hv (dir j)
  have hvb' : ∀ᵐ x ∂μ, ‖dir j * v x‖ ≤ b := by simpa only [norm_mul,dir_norm,one_mul] using hvb
  have hm := mass_step hn hg (show AEStronglyMeasurable (fun x => dir j * v x) μ from hvs.1)
    hvb' hy hy'
  rw [pair_smul] at hm
  have hm₂ : mass μ n g ≤ 2 := by linarith only [lower hs hN hR hf hfR hg,hpg]
  have hp := mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ C*y^2 by positivity)
  rw [←variation j _ _ hR]
  unfold potential
  rw [pair_add (hf.integrable (ENNReal.one_le_ofReal.mpr hs.le)) hg (cap_smul hvs y),
    pair_smul,pair_smul,Complex.conj_ofReal,Complex.add_re,
    mul_comm (_ * conj (dir j)) (y:ℂ),Complex.re_ofReal_mul,add_div,mul_div_assoc y]
  linarith only [hm,hp]

end DJR.AnalyticCover
