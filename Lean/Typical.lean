import GridOldRateFinal

/-! A numerical exceptional-set bound at every positive size up to the
selection scale, including its rounded value with the singleton fallback. -/
namespace DJR
open Finset Real MeasureTheory
noncomputable section
universe v

/-- Take n = max 1 ⌊(m/K_q^*²)^(q/p)⌋, or any smaller positive size.
The constant is chosen before q. The density factor also applies at q = p. -/
theorem typical_selection {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 2 ≤ q → q ≤ p →
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ, System μ φ b →
    ∀ n : ℕ, 1 ≤ n → n ≤ max 1 ⌊((m:ℝ) / (kStar μ φ univ q)^2)^(q/p)⌋₊ →
      n ≤ m ∧
      ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
        C < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
        exp (-Real.sqrt n * log (exp 1 / ((n:ℝ) / m))) := by
  obtain ⟨C,hC,hA⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨C+2*b, by positivity, ?_⟩
  intro q hq hpq Ω _ μ _ m hm φ sys n hn hmax
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hK := kStar_isLeast hq hb hu sys
  obtain ⟨hk,hcap⟩ := kStar_bounds hq hb hu sys
  rw [card_univ,Fintype.card_fin] at hcap
  obtain ⟨hl,hh⟩ := Selection.size_range hm hb hq hpq hk hcap
  have hnm : n ≤ m := by
    refine hmax.trans (max_le hm ?_)
    exact Nat.floor_le_of_le hh
  refine ⟨hnm,threshold_exception hp.le hb sys hn (by positivity) ?_⟩
  rcases le_max_iff.mp hmax with h1 | ht
  · have hn1 : n = 1 := le_antisymm h1 hn
    refine ⟨∅, empty_subset _, by simp only [card_empty,Nat.cast_zero,zero_div]; positivity, ?_⟩
    intro J hJ _
    have hcard := (mem_powersetCard.mp hJ).2.trans hn1
    have hs := Interpolation.cap hp.le hb (card_pos.mp (show 0 < J.card by omega))
      sys.measurable sys.bounded sys.ortho
    rw [hcard,Nat.cast_one, Real.one_rpow,mul_one] at hs
    have h := (Real.rpow_le_rpow_of_exponent_le hb
      (show 1-2/p ≤ 1 by exact sub_le_self _ (by positivity))).trans_eq (Real.rpow_one _)
    exact Selection.enlarge_bound hp0.le (by positivity) (by linarith) hs
  · have hs := mostly_selection_of_upper hp hq hpq hb hm hC sys hK (hA sys) hn
      ((Nat.cast_le.mpr ht).trans (Nat.floor_le ((show 0 ≤ (b^2)⁻¹ by positivity).trans hl)))
    simpa only [rate,neg_one_mul] using hs

end
end DJR
