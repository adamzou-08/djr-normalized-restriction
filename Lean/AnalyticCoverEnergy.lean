import AnalyticCoverTaylor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp

/-! The even-power potential on bounded decoder states. -/
noncomputable section
namespace DJR.AnalyticCover
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s b R : ℝ} {n : ℕ} {f g v : Ω → ℂ}

def capped (μ : Measure Ω) : AddSubmonoid (Ω → ℂ) where
  carrier := {g | AEStronglyMeasurable g μ ∧ ∃ M : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ M}
  zero_mem' := ⟨aestronglyMeasurable_const,0,Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro g h ⟨hg,G,hG⟩ ⟨hh,H,hH⟩
    refine ⟨hg.add hh, G+H, ?_⟩
    filter_upwards [hG,hH] with x hx hy
    exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem cap_smul (hg : g ∈ capped μ) (a : ℂ) :
    (fun x => a * g x) ∈ capped μ := by
  obtain ⟨hm,M,hM⟩ := hg
  refine ⟨aestronglyMeasurable_const.mul hm, ‖a‖ * M, ?_⟩
  filter_upwards [hM] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

def pair (μ : Measure Ω) (f g : Ω → ℂ) : ℂ := ∫ x, f x * conj (g x) ∂μ
def mass (μ : Measure Ω) (n : ℕ) (g : Ω → ℂ) : ℝ := ∫ x, energy n (g x) ∂μ
def potential (μ : Measure Ω) (n : ℕ) (R : ℝ) (f g : Ω → ℂ) : ℝ :=
  mass μ n g - (pair μ f g).re / (2 * R)

theorem pair_int (hf : Integrable f μ) (hg : g ∈ capped μ) :
    Integrable (fun x => f x * conj (g x)) μ := by
  obtain ⟨hm,M,hM⟩ := hg
  apply hf.mul_bdd (Complex.continuous_conj.comp_aestronglyMeasurable hm) (c := M)
  simpa only [Complex.norm_conj] using hM

theorem pair_smul (μ : Measure Ω) (f g : Ω → ℂ) (a : ℂ) :
    pair μ f (fun x => a * g x) = pair μ f g * conj a := by
  unfold pair
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [map_mul]; ring

theorem pair_add (hf : Integrable f μ) (hg : g ∈ capped μ) (hv : v ∈ capped μ) :
    pair μ f (g+v) = pair μ f g + pair μ f v := by
  unfold pair
  simp_rw [Pi.add_apply,map_add,mul_add]
  exact integral_add (pair_int hf hg) (pair_int hf hv)

theorem norm_mass_int (hs : 1 < s) (hf : MemLp f (ENNReal.ofReal s) μ) :
    Integrable (fun x => ‖f x‖^s) μ := by
  have hs' : 0 < s := by linarith
  simpa only [ENNReal.toReal_ofReal hs'.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs').ne' ENNReal.ofReal_ne_top

variable [IsProbabilityMeasure μ]

theorem mass_int (n : ℕ) (hg : g ∈ capped μ) :
    Integrable (fun x => energy n (g x)) μ := by
  obtain ⟨hm,M,hM⟩ := hg
  refine Integrable.of_bound ((hm.norm.pow 2).pow n) ((M^2)^n) ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _ _)]
  unfold energy
  gcongr

theorem grad_int (n : ℕ) (hg : g ∈ capped μ) :
    Integrable (fun x => grad n (g x)) μ := by
  obtain ⟨hm,M,hM⟩ := hg
  have hc : Continuous (grad n) := by unfold grad; fun_prop
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable hm)
    (2 * n * (M^2)^(n-1) * M) ?_
  filter_upwards [hM] with x hx
  rw [grad, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hM' := (norm_nonneg _).trans hx
  gcongr

theorem mass_nonneg (μ : Measure Ω) (n : ℕ) (g : Ω → ℂ) : 0 ≤ mass μ n g :=
  integral_nonneg fun _ => energy_nonneg _ _

theorem lower (hs : 1 < s) (hn : Real.conjExponent s ≤ (↑(2*n) : ℝ))
    (hR : 0 < R) (hf : MemLp f (ENNReal.ofReal s) μ)
    (hfR : (∫ x, ‖f x‖^s ∂μ) ≤ R^s) (hg : g ∈ capped μ) :
    mass μ n g / 2 - 1 ≤ potential μ n R f g := by
  have hfi := hf.integrable (ENNReal.one_le_ofReal.mpr hs.le)
  have hgi := mass_int n hg
  have hfq := (norm_mass_int hs hf).div_const (R^s)
  have hi := (pair_int hfi hg).norm.div_const R
  have h : (∫ x, ‖f x * conj (g x)‖ / R ∂μ) ≤
      (∫ x, ‖f x‖^s/R^s + (1 + energy n (g x)) ∂μ) := by
    apply integral_mono hi (hfq.add ((integrable_const 1).add hgi))
    intro x
    simp only [norm_mul,Complex.norm_conj]
    rw [show ‖f x‖ * ‖g x‖ / R = ‖f x‖ / R * ‖g x‖ by ring]
    exact point_young hs hn _ _ R hR
  rw [integral_div,integral_add hfq (show Integrable (fun x => 1 + energy n (g x)) μ from (integrable_const 1).add hgi),
    integral_add (integrable_const 1) hgi, integral_div, integral_const] at h
  rw [probReal_univ,one_smul] at h
  have hfsmall := (div_le_one (by positivity : 0 < R^s)).mpr hfR
  have hrea := (Complex.re_le_norm (pair μ f g)).trans
    (norm_integral_le_integral_norm (μ := μ) (fun x => f x * conj (g x)))
  have h1 := div_le_div_of_nonneg_right hrea hR.le
  unfold potential mass
  rw [show (pair μ f g).re / (2 * R) = (pair μ f g).re / R / 2 by ring]
  linarith only [h,hfsmall,h1]

theorem radial (hs : 1 < s) (hb : 0 ≤ b) (hR : 0 < R)
    (hf : MemLp f (ENNReal.ofReal s) μ)
    (hfR : (∫ x, ‖f x‖^s ∂μ) ≤ R^s)
    (hgm : AEStronglyMeasurable g μ) (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ b) :
    ‖pair μ f g‖ ≤ b * (2 * R) := by
  have hfi := hf.integrable (ENNReal.one_le_ofReal.mpr hs.le)
  have hfq := (norm_mass_int hs hf).div_const (R^s)
  have h : (∫ x, ‖f x‖ / R ∂μ) ≤ ∫ x, ‖f x‖^s/R^s + 1 ∂μ := by
    apply integral_mono (hfi.norm.div_const R) (hfq.add (integrable_const 1))
    intro x
    change ‖f x‖ / R ≤ ‖f x‖ ^ s / R ^ s + 1
    rw [←Real.div_rpow (norm_nonneg _) hR.le]
    rcases le_total (‖f x‖/R) 1 with h|h
    · exact h.trans (le_add_of_nonneg_left (by positivity))
    · exact (Real.self_le_rpow_of_one_le h hs.le).trans (le_add_of_nonneg_right zero_le_one)
  rw [integral_div,integral_add hfq (integrable_const 1),integral_div,integral_const,
    probReal_univ,one_smul] at h
  have hfsmall := (div_le_one (by positivity : 0 < R^s)).mpr hfR
  have h2 : (∫ x, ‖f x‖ ∂μ) ≤ 2 * R := (div_le_iff₀ hR).mp (by linarith)
  apply (norm_integral_le_integral_norm (μ := μ) (fun x => f x * conj (g x))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 hb)
  rw [←integral_const_mul]
  apply integral_mono_ae (pair_int hfi ⟨hgm,b,hgb⟩).norm (hfi.norm.const_mul b)
  filter_upwards [hgb] with x hx
  rw [norm_mul,Complex.norm_conj,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end DJR.AnalyticCover
