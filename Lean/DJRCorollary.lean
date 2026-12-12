import DJRCorollaryScale
import DJRInterpolation

/-! Deduce the normalized selection conclusion (including q = p)
from (A) at ε = 1/2, h = √n. No asymptotic threshold is required. -/

open Finset MeasureTheory
namespace DJR
open Selection
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {φ : Fin m → Ω → ℂ} {p q b K C c : ℝ}

/-- The upper-tail estimate specializes to *every* positive integer size
up to the predicted scale. The failure exponent keeps the density factor. -/
theorem mostly_selection_of_upper (hp : 2 < p) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hb : 1 ≤ b) (hm : 1 ≤ m) (hC : 0 < C)
    (sys : System μ φ b) (hK : IsKStar μ φ univ q K) (hA : Upper μ φ p (1/2) C c)
    {n : ℕ} (hn : 1 ≤ n) (ht : (n:ℝ) ≤ targetSize m q p K) :
    Mostly m n (rate m n (Real.sqrt n) c) fun J => Bound μ φ J p (C + 2*b) := by
  have hb0 : 0 < b := by linarith
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hK0 : 0 ≤ K := hK.1.1
  have hK1 := Interpolation.one_le hq hb hu sys.measurable sys.bounded sys.ortho hK.1.2 hK0
  have hcap := hK.2 ⟨by positivity, Interpolation.cap hq hb hu sys.measurable sys.bounded sys.ortho⟩
  rw [card_univ, Fintype.card_fin] at hcap
  have hnm : n ≤ m := by exact_mod_cast ht.trans (size_range hm hb hq hpq hK1 hcap).2
  have hpop := Interpolation.interpolate hpq hq hb hu sys.measurable sys.bounded hK.1.2 hK0
  rw [card_univ, Fintype.card_fin] at hpop
  have hscale := selection_scale hm hb hq hpq hK1 ht
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hle : Real.sqrt (n:ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (.inr hn1)
  have h := hA _ (by positivity) hpop n hn hnm (Real.sqrt n) le_rfl hle
  rw [div_self (Real.sqrt_pos_of_pos hn0).ne', Real.one_rpow, mul_one] at h
  exact h.weaken le_rfl fun _ _ hJ => enlarge_bound (by linarith) (by positivity) (by linarith) hJ

/-- Quantitative selection, including all small systems and q = p.
The integer rounding costs at most a factor two when the target is at
least one. Smaller targets are treated by a singleton. -/
theorem selection_of_upper (hp : 2 < p) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hb : 1 ≤ b) (hm : 1 ≤ m) (hC : 0 < C) (hc : 0 < c)
    (sys : System μ φ b) (hK : IsKStar μ φ univ q K) (hA : Upper μ φ p (1/2) C c) :
    ∃ J : Finset (Fin m), J.Nonempty ∧
      (2*b^2)⁻¹ * targetSize m q p K ≤ (J.card:ℝ) ∧
      (J.card:ℝ) ≤ (1+b^2)*targetSize m q p K ∧
      Bound μ φ J p (C+2*b) := by
  have hb0 : 0 < b := by linarith
  have hb2 : 1 ≤ b^2 := by nlinarith
  let i : Fin m := ⟨0,hm⟩
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨i, mem_univ _⟩
  have hK1 := Interpolation.one_le hq hb hu sys.measurable sys.bounded sys.ortho hK.1.2 hK.1.1
  have hcap := hK.2 ⟨by positivity, Interpolation.cap hq hb hu sys.measurable sys.bounded sys.ortho⟩
  rw [card_univ, Fintype.card_fin] at hcap
  let t := targetSize m q p K
  obtain ⟨htlo,hthi⟩ : (b^2)⁻¹ ≤ t ∧ t ≤ m := size_range hm hb hq hpq hK1 hcap
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htlo
  by_cases ht : 1 ≤ t
  · let n := ⌊t⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by simpa using ht)
    have hnt : (n:ℝ) ≤ t := Nat.floor_le ht0.le
    have hnm : n ≤ m := by exact_mod_cast hnt.trans hthi
    obtain ⟨J,hcard,hbound⟩ := Mostly.exists_good hnm (rate_lt_one hnm hn hc)
      (mostly_selection_of_upper hp hq hpq hb hm hC sys hK hA hn hnt)
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hlt : t < (n:ℝ)+1 := Nat.lt_floor_add_one t
    refine ⟨J, card_pos.mp (by omega), ?_, ?_, hbound⟩
    · rw [hcard, inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hb2 (by positivity : 0 ≤ (n:ℝ))]
    · rw [hcard]
      exact hnt.trans (le_mul_of_one_le_left ht0.le (by linarith))
  · have hs : ({i} : Finset (Fin m)).Nonempty := singleton_nonempty i
    have hsbound := Interpolation.cap hp.le hb hs sys.measurable sys.bounded sys.ortho
    rw [card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at hsbound
    refine ⟨{i},hs, ?_, ?_, enlarge_bound (by linarith) (by positivity) ?_ hsbound⟩
    · rw [card_singleton, Nat.cast_one, inv_mul_le_iff₀ (by positivity)]
      linarith
    · rw [card_singleton, Nat.cast_one]
      have hbt : 1 ≤ b^2 * t := by
        rw [← one_div, div_le_iff₀ (by positivity), mul_comm] at htlo
        exact htlo
      nlinarith
    · have hq0 : 0 < p := by linarith
      have h := (Real.rpow_le_rpow_of_exponent_le hb
        (show 1-2/p ≤ 1 by exact sub_le_self _ (by positivity))).trans_eq (Real.rpow_one _)
      linarith

#print axioms selection_of_upper

end
end DJR
