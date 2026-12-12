import DJRProblem
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace DJR.Mostly
open Finset
variable {m n : ℕ} {α β : ℝ} {P Q : Finset (Fin m) → Prop}

theorem exists_good (hn : n ≤ m) (ha : α < 1) (H : Mostly m n α P) :
    ∃ J, J.card = n ∧ P J := by
  obtain ⟨E,_,hprob,hgood⟩ := H
  have hc : (0:ℝ) < m.choose n := by exact_mod_cast Nat.choose_pos hn
  have he : E.card < ((univ : Finset (Fin m)).powersetCard n).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    have hx := (div_lt_iff₀ hc).mp (hprob.trans_lt ha)
    rw [one_mul] at hx
    exact_mod_cast hx
  obtain ⟨J,hj,hout⟩ := exists_mem_notMem_of_card_lt_card he
  exact ⟨J,(mem_powersetCard.mp hj).2,hgood J hj hout⟩

theorem weaken (H : Mostly m n α P) (hab : α ≤ β) (hpq : ∀ J, J.card = n → P J → Q J) :
    Mostly m n β Q := by
  obtain ⟨E,hE,hprob,hgood⟩ := H
  exact ⟨E,hE,hprob.trans hab, fun J hJ hj => hpq J (mem_powersetCard.mp hJ).2 (hgood J hJ hj)⟩

theorem both (H : Mostly m n α P) (G : Mostly m n β Q) :
    Mostly m n (α+β) fun J => P J ∧ Q J := by
  obtain ⟨E,hE,hp,hg⟩ := H
  obtain ⟨F,hF,hq,hf⟩ := G
  refine ⟨E ∪ F,union_subset hE hF,?_, fun J hj h => ⟨hg J hj (fun hx => h (mem_union_left _ hx)),
    hf J hj (fun hx => h (mem_union_right _ hx))⟩⟩
  apply le_trans _ (add_le_add hp hq)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_union_le E F

theorem all_grid {N : ℕ} {a : ℕ → Prop} {R : ℕ → Finset (Fin m) → Prop}
    (ha : 0 ≤ α) (hN : ∀ j, a j → j < N)
    (H : ∀ j, a j → Mostly m n α (R j)) :
    Mostly m n (N*α) (fun J => ∀ j, a j → R j J) := by
  suffices aux : ∀ k : ℕ, Mostly m n (k*α) (fun J => ∀ j < k, a j → R j J) from
    (aux N).weaken le_rfl (fun _ _ p j hj => p j (hN j hj) hj)
  intro k
  induction k with
  | zero => exact ⟨∅, empty_subset _,by simp,fun _ _ _ j hj => by omega⟩
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases h : a k
    · apply (ih.both (H k h)).weaken le_rfl
      intro J _ hJ j hj aj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
      · exact hJ.2
      · exact hJ.1 j hlt aj
    · apply ih.weaken (le_add_of_nonneg_right ha)
      intro J _ hJ j hj aj
      exact hJ j (by by_contra! hh; have : j = k := (by omega); exact h (this ▸ aj)) aj

end DJR.Mostly
