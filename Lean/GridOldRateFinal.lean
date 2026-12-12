import GridOldRate
import Upper
import DJRInterpolationActual

/-! Corollary 2 of the seven-page review draft with its exact sample size
and probability of the numerical exceptional event. In the strict case the
constant in the threshold can even be chosen independently of q. -/
namespace DJR
open Finset Real MeasureTheory
noncomputable section
universe v

theorem threshold_exception {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {φ : Fin m → Ω → ℂ} {p b M R : ℝ}
    (hp : 2 ≤ p) (hb : 1 ≤ b) (hφ : System μ φ b)
    (hn : 1 ≤ n) (hM : 0 ≤ M)
    (ht : Mostly m n R (fun J => Bound μ φ J p M)) :
    ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
          M < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤ R := by
  obtain ⟨E,_,hE,hgood⟩ := ht
  refine le_trans ?_ hE
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro J hJ
  obtain ⟨hsub,hbad⟩ := mem_filter.mp hJ
  have hJne : J.Nonempty := by
    rw [← card_pos, (mem_powersetCard.mp hsub).2]
    exact hn
  by_contra hnot
  exact (not_lt.mpr ((kStar_isLeast hp hb hJne hφ).2 ⟨hM, hgood J hsub hnot⟩)) hbad

/-- Corollary 2 at the exact size ⌊(m/K_q^*²)^(q/p)⌋. The explicit condition
on m ensures the specified sample size is positive. The coefficient in the
exponential is strictly positive because q < p. -/
theorem original_corollary {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℝ}, 2 ≤ q → q < p →
      ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ},
        b^(q-2) ≤ (m:ℝ) → System μ φ b →
      let n := ⌊((m:ℝ) / (kStar μ φ univ q)^2)^(q/p)⌋₊
      1 ≤ n ∧ n ≤ m ∧ 0 < 1-q/p ∧
        ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
          C < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
          exp (-(1-q/p)*Real.sqrt n*log m) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C,hC,hA⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C+2*b, by positivity, ?_⟩
  intro q hq hpq Ω _ μ _ m φ hm sys n
  have hm' : 1 ≤ (m:ℝ) := (one_le_rpow hb (sub_nonneg.mpr hq)).trans hm
  have hm0 : 1 ≤ m := by exact_mod_cast hm'
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm0⟩,mem_univ _⟩
  obtain ⟨hn,hnm,hpos,hev⟩ := Selection.original_rate hq hpq hb hm hC zero_lt_one
    sys (hA sys) (kStar_isLeast hq hb hu sys)
  rw [one_mul] at hpos hev
  exact ⟨hn,hnm,hpos,threshold_exception hp.le hb sys hn (by positivity) hev⟩

/-- The additional q=p statement in the seven-page draft, with its growth
assumption. The general upper bound (A) does not require that assumption. -/
theorem original_endpoint_corollary {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : ℝ}, 0 < κ →
      ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ},
        b^(p-2) ≤ (m:ℝ) → System μ φ b → (m:ℝ)^κ ≤ kStar μ φ univ p →
      let n := ⌊(m:ℝ) / (kStar μ φ univ p)^2⌋₊
      1 ≤ n ∧ n ≤ m ∧
        ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
          C < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
          exp (-(2*κ)*Real.sqrt n*log m) := by
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨C,hC,hA⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C+2*b, by positivity, ?_⟩
  intro κ hκ Ω _ μ _ m φ hm sys hg n
  have hm' : 1 ≤ (m:ℝ) := (one_le_rpow hb (sub_nonneg.mpr hp.le)).trans hm
  have hm0 : 1 ≤ m := by exact_mod_cast hm'
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm0⟩,mem_univ _⟩
  have ho := Selection.original_endpoint_rate hp hb hm hC zero_lt_one
    sys (hA sys) (kStar_isLeast hp.le hb hu sys) hκ hg
  simp only [targetSize,div_self hp0.ne',rpow_one,mul_one] at ho
  exact ⟨ho.1,ho.2.1,threshold_exception hp.le hb sys ho.1 (by positivity) ho.2.2.2⟩

#print axioms original_corollary
#print axioms original_endpoint_corollary
end
end DJR
