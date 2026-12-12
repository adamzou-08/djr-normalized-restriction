import DJRDual
import DJRInterpolationBase
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-! The two truncation classes on the actual dual unit ball, and their size estimates. -/
noncomputable section
namespace DJR
open MeasureTheory Filter
open scoped ENNReal
open _root_.DJR.Dual
variable {p r b δ s : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {φ : Fin m → Ω → ℂ}

theorem bessel_dual (sys : System μ φ b) (hb : 1 ≤ b) {f : Ω → ℂ}
    (hf : MemLp f (ENNReal.ofReal 2) μ) :
    (∑ i, ‖∫ x, f x * star (φ i x) ∂μ‖ ^ (2:ℕ)) ≤ ∫ x, ‖f x‖ ^ (2:ℝ) ∂μ := by
  have hfn : 0 ≤ ∫ x, ‖f x‖ ^ (2:ℝ) ∂μ := integral_nonneg fun _ => by positivity
  have hfr : Integrable f μ := hf.integrable (ENNReal.one_le_ofReal.mpr (by norm_num))
  let z := fun i => ∫ x, f x * star (φ i x) ∂μ
  have hur : (∑ i, ‖z i‖ ^ (2:ℝ)) ^ (1/(2:ℝ)) ≤
      (∫ x, ‖f x‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) := by
    apply finite_witness Real.HolderConjugate.two_two (by positivity)
    intro a
    let g := fun x => ∑ i, a i * φ i x
    have hg : MemLp g (ENNReal.ofReal 2) μ :=
      synthesis_memLp sys.measurable sys.bounded Finset.univ a 2
    unfold z
    rw [← pair_eq sys.measurable sys.bounded hfr]
    calc
      _ ≤ ∫ x, ‖f x * star (g x)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp_rw [norm_mul, norm_star]
      _ ≤ (∫ x, ‖f x‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) * (∫ x, ‖g x‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) :=
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
      _ = _ := by
        unfold g
        rw [Interpolation.parseval hb sys.measurable sys.bounded sys.ortho]
  have hn : 0 ≤ ∑ i, ‖z i‖ ^ (2:ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  simpa only [z, Real.rpow_two] using
    (Real.rpow_le_rpow_iff hn hfn (show 0 < 1/(2:ℝ) by norm_num)).mp hur

theorem coord_add (sys : System μ φ b) (hr : 1 ≤ r) {f g : Ω → ℂ}
    (hf : MemLp f (ENNReal.ofReal r) μ) (hg : MemLp g (ENNReal.ofReal r) μ) (i : Fin m) :
    (∫ x, (f + g) x * star (φ i x) ∂μ) =
      (∫ x, f x * star (φ i x) ∂μ) + (∫ x, g x * star (φ i x) ∂μ) := by
  have hu := ENNReal.one_le_ofReal.mpr hr
  simp_rw [Pi.add_apply, add_mul]
  exact integral_add (pair_integrable sys.measurable sys.bounded (hf.integrable hu) i)
    (pair_integrable sys.measurable sys.bounded (hg.integrable hu) i)

theorem dual_truncate (sys : System μ φ b) (hb : 1 ≤ b) (hpr : p.HolderConjugate r)
    (hp : 2 < p) (hs : 1 < s) (hsr : s < r) (hδ : 0 < δ)
    (f : Ω → ℂ) (hf : MemLp f (ENNReal.ofReal r) μ) (hf1 : (∫ x, ‖f x‖ ^ r ∂μ) ≤ 1) :
    ∃ f₁ f₂ : Ω → ℂ, f = f₁ + f₂ ∧
       MemLp f₁ (ENNReal.ofReal r) μ ∧ (∫ x, ‖f₁ x‖ ^ r ∂μ) ≤ 1 ∧
       MemLp f₂ (ENNReal.ofReal r) μ ∧ (∫ x, ‖f₂ x‖ ^ r ∂μ) ≤ 1 ∧
       ((∑ i, ‖∫ x, f₁ x * star (φ i x) ∂μ‖ ^ (2 : ℕ)) ≤ δ ^ (-(1/4:ℝ) * (2-r))) ∧
       MemLp f₂ (ENNReal.ofReal s) μ ∧
       (∫ x, ‖f₂ x‖ ^ s ∂μ) ≤ (δ ^ ((r-s)/(4*s))) ^ s := by
  have hr := hpr.symm.pos
  have hr2 : r < 2 := by
    rw [hpr.conjugate_eq, div_lt_iff₀ hpr.sub_one_pos]
    linarith
  have hs0 : 0 < s := by linarith
  let T := δ^(-(1/4:ℝ))
  have hT : 0 < T := Real.rpow_pos_of_pos hδ _
  let E := {x | ‖f x‖ ≤ T}
  have hE : NullMeasurableSet E μ :=
    nullMeasurableSet_le hf.aestronglyMeasurable.norm.aemeasurable aemeasurable_const
  let f₁ := E.indicator f
  let f₂ := Eᶜ.indicator f
  have h1 : MemLp f₁ (ENNReal.ofReal r) μ := hf.indicator hE
  have h2 : MemLp f₂ (ENNReal.ofReal r) μ := hf.indicator hE.compl
  have hfi := lp_mass_integrable hr hf
  have keep (S : Set Ω) (hS : NullMeasurableSet S μ) :
      (∫ x, ‖S.indicator f x‖ ^ r ∂μ) ≤ 1 := by
    apply le_trans _ hf1
    exact integral_mono (lp_mass_integrable hr (hf.indicator hS)) hfi
      fun x => Real.rpow_le_rpow (norm_nonneg _) (norm_indicator_le_norm_self f x) hr.le
  have h12 : MemLp f₁ (ENNReal.ofReal 2) μ := by
    apply MemLp.of_bound h1.aestronglyMeasurable T
    filter_upwards with x
    by_cases h : x ∈ E
    · rw [show f₁ x = f x from Set.indicator_of_mem h _]
      exact h
    · simp [f₁, Set.indicator_of_notMem h, hT.le]
  have h2s : MemLp f₂ (ENNReal.ofReal s) μ :=
    h2.mono_exponent (ENNReal.ofReal_le_ofReal hsr.le)
  refine ⟨f₁, f₂, ?_, h1, keep E hE, h2, keep Eᶜ hE.compl, ?_, h2s, ?_⟩
  · funext x
    by_cases hx : x ∈ E <;> simp [f₁, f₂, hx]
  · refine (bessel_dual sys hb h12).trans ?_
    calc
      _ ≤ ∫ x, T^(2-r) * ‖f x‖^r ∂μ := by
        apply integral_mono (lp_mass_integrable (by norm_num) h12) (hfi.const_mul _)
        intro x
        dsimp only
        by_cases hx : x ∈ E
        · have hxt : ‖f x‖ ≤ T := hx
          rw [show f₁ x = f x from Set.indicator_of_mem hx _]
          calc
            _ = ‖f x‖^(2-r) * ‖f x‖^r := by
              rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) hr.le, sub_add_cancel]
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) hxt (by linarith)) (by positivity)
        · rw [show f₁ x = 0 from Set.indicator_of_notMem hx _, norm_zero,
            Real.zero_rpow (by norm_num : (2:ℝ) ≠ 0)]
          positivity
      _ ≤ T^(2-r) * 1 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = _ := by rw [mul_one, Real.rpow_mul hδ.le]
  · calc
      _ ≤ ∫ x, T^(s-r) * ‖f x‖^r ∂μ := by
        apply integral_mono (lp_mass_integrable hs0 h2s) (hfi.const_mul _)
        intro x
        dsimp only
        by_cases hx : x ∈ E
        · rw [show f₂ x = 0 from Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx) _,
            norm_zero, Real.zero_rpow hs0.ne']
          positivity
        · have hxt : T < ‖f x‖ := lt_of_not_ge hx
          rw [show f₂ x = f x from Set.indicator_of_mem (Set.mem_compl hx) _]
          calc
            _ = ‖f x‖^(s-r) * ‖f x‖^r := by
              rw [← Real.rpow_add (hT.trans hxt), sub_add_cancel]
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hT hxt.le (by linarith)) (by positivity)
      _ ≤ T^(s-r) * 1 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = _ := by
        unfold T
        rw [mul_one, ← Real.rpow_mul hδ.le, ← Real.rpow_mul hδ.le]
        congr 1
        field_simp
        ring

end DJR
