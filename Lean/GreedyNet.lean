import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-!
Finite alphabet descent and intrinsic covering in arbitrary pseudometric spaces.
The image of the input need not be closed, finite, or separable.
-/
open Finset
open scoped Classical
noncomputable section
namespace DJR.Greedy

variable {X Y S A : Type*} [PseudoMetricSpace Y] [Fintype A]

/-- One padded update. The extra letter keeps the decoder state fixed. -/
def children (step : S → A → S) (s : S) : Finset S :=
  (univ : Finset (Option A)).image fun a => a.elim s (step s)

def reach (init : S) (step : S → A → S) : ℕ → Finset S
  | 0 => {init}
  | k+1 => (reach init step k).biUnion (children step)

theorem card_reach (init : S) (step : S → A → S) (k : ℕ) :
    (reach init step k).card ≤ (Fintype.card A + 1)^k := by
  induction k with
  | zero => simp [reach]
  | succ k ih =>
    rw [reach, pow_succ]
    calc
      _ ≤ ∑ s ∈ reach init step k, (children step s).card := card_biUnion_le
      _ ≤ ∑ _s ∈ reach init step k, (Fintype.card A + 1) := by
        refine sum_le_sum fun s _ => ?_
        unfold children
        apply card_image_le.trans
        rw [card_univ, Fintype.card_option]
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ih

/-- Either the target is reached or the potential has dropped k times. -/
theorem alternative (init : S) (step : S → A → S) (P : S → ℝ) (Good : S → Prop)
    {δ : ℝ} (hd : 0 < δ) (start : P init ≤ 0)
    (decrease : ∀ s, P s ≤ 0 → ¬Good s → ∃ a, P (step s a) ≤ P s - δ)
    (k : ℕ) :
    ∃ s ∈ reach init step k, Good s ∨ P s ≤ -(k:ℝ)*δ := by
  induction k with
  | zero => exact ⟨init,by simp [reach],Or.inr (by simpa using start)⟩
  | succ k ih =>
    obtain ⟨s,hs,h⟩ := ih
    rw [reach]
    by_cases hg : Good s
    · exact ⟨s,mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨none,mem_univ _,rfl⟩⟩,Or.inl hg⟩
    · have hp := h.resolve_left hg
      have hD : 0 ≤ (k:ℝ) * δ := by positivity
      obtain ⟨a,ha⟩ := decrease s (by linarith) hg
      refine ⟨step s a,mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨some a,mem_univ _,rfl⟩⟩,Or.inr ?_⟩
      rw [Nat.cast_succ]
      linarith

/-- The floor suffices, including when the potential budget is less than one update. -/
theorem terminates (init : S) (step : S → A → S) (P : S → ℝ) (Good : S → Prop)
    {δ B : ℝ} (hd : 0 < δ) (start : P init ≤ 0) (low : ∀ s, -B ≤ P s)
    (decrease : ∀ s, P s ≤ 0 → ¬Good s → ∃ a, P (step s a) ≤ P s - δ) :
    ∃ s ∈ reach init step ⌊B/δ⌋₊, Good s := by
  obtain ⟨s, hs, h⟩ := alternative init step P Good hd start decrease ⌊B/δ⌋₊
  refine ⟨s,hs,?_⟩
  by_contra hg
  have hp := h.resolve_left hg
  have hD : 0 ≤ (⌊B/δ⌋₊:ℝ) * δ := by positivity
  obtain ⟨a,ha⟩ := decrease s (by linarith) hg
  have hlt := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (B/δ))
  linarith [low (step s a)]

/-- Replace each occupied extrinsic ball by one point of the prescribed class.
Unoccupied balls are sent to a fixed fallback point of that same class. -/
theorem recenter (Z : Set X) (hz : Z.Nonempty) (z : X → Y) (decode : S → Y)
    (states : Finset S) (u : ℝ)
    (cover : ∀ x ∈ Z, ∃ s ∈ states, dist (z x) (decode s) ≤ u/2) :
    ∃ C : Finset Y, C.Nonempty ∧ (↑C : Set Y) ⊆ z '' Z ∧ C.card ≤ states.card ∧
      ∀ x ∈ Z, ∃ y ∈ C, dist (z x) y ≤ u := by
  obtain ⟨x₀,h₀⟩ := hz
  have reps (s : S) : ∃ a ∈ Z, (∃ x ∈ Z, dist (z x) (decode s) ≤ u/2) →
        dist (z a) (decode s) ≤ u/2 := by
    by_cases h : ∃ x ∈ Z, dist (z x) (decode s) ≤ u/2
    · obtain ⟨x,hx,hh⟩ := h
      exact ⟨x,hx,fun _ => hh⟩
    · exact ⟨x₀,h₀,fun hh => (h hh).elim⟩
  choose rep hrep hclose using reps
  let centers := states.image fun s => z (rep s)
  have hc (x : X) (hx : x ∈ Z) : ∃ y ∈ centers, dist (z x) y ≤ u := by
    obtain ⟨s,hs,h⟩ := cover x hx
    refine ⟨z (rep s),mem_image.mpr ⟨s,hs,rfl⟩,?_⟩
    have h' := hclose s ⟨x,hx,h⟩
    linarith [dist_triangle_right (z x) (z (rep s)) (decode s)]
  obtain ⟨y,hy,_⟩ := hc x₀ h₀
  refine ⟨centers,⟨y,hy⟩,?_,card_image_le,hc⟩
  intro w hw
  obtain ⟨s,_,rfl⟩ := mem_image.mp (show w ∈ centers from hw)
  exact ⟨rep s,hrep s,rfl⟩

/-- The same finite set of states works for arbitrary many inputs. -/
theorem intrinsic (Z : Set X) (hz : Z.Nonempty) (z : X → Y)
    (init : S) (step : S → A → S) (decode : S → Y) (P : X → S → ℝ)
    {δ B u : ℝ} (hd : 0 < δ)
    (start : ∀ x ∈ Z, P x init ≤ 0) (low : ∀ x ∈ Z, ∀ s, -B ≤ P x s)
    (decrease : ∀ x ∈ Z, ∀ s, P x s ≤ 0 → u/2 < dist (z x) (decode s) →
       ∃ a, P x (step s a) ≤ P x s - δ) :
    ∃ C : Finset Y, C.Nonempty ∧ (↑C : Set Y) ⊆ z '' Z ∧
      C.card ≤ (Fintype.card A + 1)^⌊B/δ⌋₊ ∧
      ∀ x ∈ Z, ∃ y ∈ C, dist (z x) y ≤ u := by
  have cover (x : X) (hx : x ∈ Z) : ∃ s ∈ reach init step ⌊B/δ⌋₊,
      dist (z x) (decode s) ≤ u/2 :=
    terminates init step (P x) (fun s => dist (z x) (decode s) ≤ u/2) hd
      (start x hx) (low x hx) (fun s hs h => decrease x hx s hs (lt_of_not_ge h))
  obtain ⟨C,hC,hsub,hcard,hcov⟩ := recenter Z hz z decode _ u cover
  exact ⟨C,hC,hsub,hcard.trans (card_reach init step _),hcov⟩

#print axioms intrinsic
end DJR.Greedy
end
