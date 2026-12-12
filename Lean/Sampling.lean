import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact sampling without replacement. This module works on arbitrary finite
populations and does not assume independence of inclusions. -/
open Finset
namespace DJR

theorem factorial_ratio {m n k : ℕ} (hn : n ≤ m) (hk : k ≤ n) :
    n.descFactorial k * m^k ≤ m.descFactorial k * n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have step : (n-k)*m ≤ (m-k)*n := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n m]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hn) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      _ = (n-k)*m * (n.descFactorial k * m^k) := by ring
      _ ≤ (m-k)*n * (m.descFactorial k * n^k) := Nat.mul_le_mul step (ih hkn)
      _ = _ := by ring

theorem prescribed_count {m n k : ℕ} (hn : n ≤ m) (hk : k ≤ n) :
    (m-k).choose (n-k) * m^k ≤ m.choose n * n^k := by
  have h := factorial_ratio hn hk
  rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, mul_assoc] at h
  have h₁ := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (hk.trans hn))
  calc
    _ = (m.choose n * n.choose k) * m^k := by rw [Nat.choose_mul hk, mul_assoc]
    _ ≤ m.choose n * (m.choose k * n^k) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

variable {ι : Type*} [DecidableEq ι]

def bad (U H : Finset ι) (n k : ℕ) : Finset (Finset ι) :=
  (U.powersetCard n).filter fun J => k ≤ (J ∩ H).card

theorem union_count (U H : Finset ι) (hH : H ⊆ U) (n k : ℕ) :
    (bad U H n k).card ≤ H.card.choose k * (U.card-k).choose (n-k) := by
  let completion (S : Finset ι) :=
    ((U \ S).powersetCard (n-k)).image fun T => T ∪ S
  have sub : bad U H n k ⊆ (H.powersetCard k).biUnion completion := by
    intro J hJ
    obtain ⟨mem, hk⟩ := mem_filter.mp hJ
    obtain ⟨hJU, hJn⟩ := mem_powersetCard.mp mem
    have hex : 0 < ((J ∩ H).powersetCard k).card := by
      rw [card_powersetCard]
      exact Nat.choose_pos hk
    obtain ⟨S,hS⟩ := card_pos.mp hex
    obtain ⟨hs, hsk⟩ := mem_powersetCard.mp hS
    have hsJ := hs.trans inter_subset_left
    have hsH := hs.trans inter_subset_right
    refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hsH,hsk⟩,?_⟩
    refine mem_image.mpr ⟨J \ S,mem_powersetCard.mpr ⟨?_,?_⟩,sdiff_union_of_subset hsJ⟩
    · exact sdiff_subset_sdiff hJU (Finset.Subset.refl S)
    · rw [card_sdiff_of_subset hsJ, hsk, hJn]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ S ∈ H.powersetCard k, (completion S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ H.powersetCard k, (U.card-k).choose (n-k) := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨hs,hsk⟩ := mem_powersetCard.mp hS
      dsimp [completion]
      apply card_image_le.trans
      rw [card_powersetCard, card_sdiff_of_subset (hs.trans hH), hsk]
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard]

/-- The first tail inequality of (7), with a uniform n-subset of U. -/
theorem sampling_bound (U H : Finset ι) (hH : H ⊆ U) (hm : 0 < U.card)
    (n k : ℕ) (hn : n ≤ U.card) :
    ((bad U H n k).card : ℝ) / (U.card.choose n : ℝ) ≤
      (H.card.choose k : ℝ) * ((n : ℝ) / U.card)^k := by
  have hcount : (bad U H n k).card * U.card^k ≤ H.card.choose k * n^k * U.card.choose n := by
    by_cases hk : k ≤ n
    · calc
        _ ≤ H.card.choose k * (U.card-k).choose (n-k) * U.card^k :=
          Nat.mul_le_mul_right _ (union_count U H hH n k)
        _ ≤ H.card.choose k * (U.card.choose n * n^k) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (prescribed_count hn hk)
        _ = _ := by ring
    · have he : bad U H n k = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro J hJ
        obtain ⟨hj,hkJ⟩ := mem_filter.mp hJ
        exact hk ((hkJ.trans (card_le_card inter_subset_left)).trans_eq (mem_powersetCard.mp hj).2)
      simp [he]
  have hm' : (0:ℝ) < U.card := by exact_mod_cast hm
  have hn' : (0:ℝ) < U.card.choose n := by exact_mod_cast Nat.choose_pos hn
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_div_iff₀ hn' (pow_pos hm' k)).mpr
  exact_mod_cast hcount

#print axioms sampling_bound
end DJR
