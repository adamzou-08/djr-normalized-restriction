import GreedyNet
import Mathlib.Data.Sym.Card

/-!
For additive updates the final state depends only on a multiset.
The padding symbol now represents a zero increment, so length ≤ k
costs exactly the number of multisets of size k on |A|+1 letters.
-/
namespace DJR.Greedy
open Finset
open scoped Classical
noncomputable section
variable {S A : Type*} [AddCommMonoid S] [Fintype A]

def value (v : A → S) {k : ℕ} (w : Sym (Option A) k) : S :=
  ((w : Multiset (Option A)).map (fun o => o.elim 0 v)).sum

theorem multiset_code (v : A → S) (k : ℕ) :
    reach (0:S) (fun g a => g + v a) k ⊆
      (univ : Finset (Sym (Option A) k)).image (value v) := by
  induction k with
  | zero =>
    intro g hg
    simp only [reach,mem_singleton] at hg
    subst g
    exact mem_image.mpr ⟨Sym.nil,mem_univ _,by simp [value]⟩
  | succ k ih =>
    intro g hg
    rw [reach] at hg
    obtain ⟨s,hs,ha⟩ := mem_biUnion.mp hg
    obtain ⟨w,_,hw⟩ := mem_image.mp (ih hs)
    obtain ⟨o,_,ho⟩ := mem_image.mp ha
    refine mem_image.mpr ⟨Sym.cons o w, mem_univ _, ?_⟩
    rw [← ho, ← hw]
    cases o <;> simp [value, Sym.coe_cons, add_comm]

theorem multiset_bound (v : A → S) (k : ℕ) :
    (reach (0:S) (fun g a => g + v a) k).card ≤ (Fintype.card A + k).choose k := by
  apply (card_le_card (multiset_code v k)).trans
  apply card_image_le.trans
  rw [card_univ, Sym.card_sym_eq_choose, Fintype.card_option,
    show Fintype.card A + 1 + k - 1 = Fintype.card A + k by omega]

/-- An intrinsic cover with binomial rather than word count. -/
theorem compressed {X Y : Type*} [PseudoMetricSpace Y]
    (Z : Set X) (hz : Z.Nonempty) (z : X → Y)
    (v : A → S) (decode : S → Y) (P : X → S → ℝ)
    {δ B u : ℝ} (hd : 0 < δ)
    (start : ∀ x ∈ Z, P x 0 ≤ 0) (low : ∀ x ∈ Z, ∀ s, -B ≤ P x s)
    (decrease : ∀ x ∈ Z, ∀ s, P x s ≤ 0 → u/2 < dist (z x) (decode s) →
       ∃ a, P x (s + v a) ≤ P x s - δ) :
    ∃ C : Finset Y, C.Nonempty ∧ (↑C : Set Y) ⊆ z '' Z ∧
      C.card ≤ (Fintype.card A + ⌊B/δ⌋₊).choose ⌊B/δ⌋₊ ∧
      ∀ x ∈ Z, ∃ y ∈ C, dist (z x) y ≤ u := by
  have cover (x : X) (hx : x ∈ Z) : ∃ s ∈ reach (0:S) (fun g a => g + v a) ⌊B/δ⌋₊,
      dist (z x) (decode s) ≤ u/2 :=
    terminates 0 (fun g a => g + v a) (P x) (fun s => dist (z x) (decode s) ≤ u/2)
      hd (start x hx) (low x hx) (fun s hs h => decrease x hx s hs (lt_of_not_ge h))
  obtain ⟨C,hC,hsub,hcard,hcov⟩ := recenter Z hz z decode _ u cover
  exact ⟨C,hC,hsub,hcard.trans (multiset_bound v _),hcov⟩

#print axioms compressed
end
end DJR.Greedy
