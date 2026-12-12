import Upper
import DJRInterpolationActual

/-! Recover the first theorem of the seven-page review draft from (A).
The lower restriction on the sample size can be replaced by n ≥ 1. -/
namespace DJR
open Finset MeasureTheory Real
noncomputable section
universe v

/-- At polynomially small sampling density, the exponent includes log m
and the constant at the threshold is uniform in the density parameter γ. -/
theorem original_theorem_one {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ : ℝ}, 0 < γ →
      ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ},
        System μ φ b → ∀ n : ℕ, 1 ≤ n → n ≤ m → (n:ℝ) ≤ (m:ℝ)^(1-γ) →
        ∀ h : ℝ, Real.sqrt n ≤ h → h ≤ n →
          ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
            C * (Real.sqrt ((n:ℝ)/m) * kStar μ φ univ p +
              (h/Real.sqrt n)^(1-2/p)) < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
            exp (-γ*h*log m) := by
  obtain ⟨C,hC,hA⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C+2, by positivity, ?_⟩
  intro γ _hγ Ω _ μ _ m φ sys n hn hnm hmesh h hl hh
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h0 : 0 ≤ h := (Real.sqrt_nonneg _).trans hl
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hn.trans hnm⟩,mem_univ _⟩
  have hK := (kStar_isLeast hp.le hb hu sys).1.1
  have htail := true_upper_tail hp.le hb sys (by norm_num : (0:ℝ)<1/2) hC (hA sys) hn hnm hl hh
  refine le_trans ?_ (htail.trans ?_)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro J hJ
    obtain ⟨hs,hbad⟩ := mem_filter.mp hJ
    refine mem_filter.mpr ⟨hs,lt_of_le_of_lt ?_ hbad⟩
    rw [mul_add (C+2),mul_assoc (1+(1/2:ℝ))]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hlog := log_le_log hn0 hmesh
    rw [log_rpow hm0] at hlog
    have hb' : γ * log m ≤ log (exp 1 / ((n:ℝ)/m)) := by
      rw [log_div (exp_pos _).ne' (by positivity), log_exp, log_div hn0.ne' hm0.ne']
      linarith
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hb' h0]

#print axioms original_theorem_one
end
end DJR
