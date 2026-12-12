import ComplexEntropy
import MultiGreedy
import Mathlib.Data.Nat.Choose.Bounds

/-! Net theorem with both the elementary and the multiset cardinality estimates.
All dependence on function-space analysis is localized in the hypotheses on
the initial point, potential lower bound and quadratic upper estimate. -/
namespace DJR.Greedy
open Finset
open scoped Classical
noncomputable section

theorem log_choose {N M k : ℕ} (hN : 0 < N) (hk : 0 < k)
    (h : N ≤ (M+k).choose k) :
    Real.log (N:ℝ) ≤ k * (1 + Real.log (1 + (M:ℝ)/k)) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have ha : (N:ℝ) ≤ ((↑(M+k) : ℝ)^k) / k.factorial :=
    (show (N:ℝ) ≤ ((M+k).choose k : ℝ) by exact_mod_cast h).trans
      (Nat.choose_le_pow_div k (M+k))
  have hpow : ((↑(M+k):ℝ)^k)/k.factorial =
      ((k:ℝ)^k / k.factorial) * (1 + (M:ℝ)/k)^k := by
    rw [div_mul_eq_mul_div, ← mul_pow]
    congr 2
    push_cast
    field_simp
    ring
  rw [hpow] at ha
  have hle := ha.trans (mul_le_mul_of_nonneg_right
    (Real.pow_div_factorial_le_exp (k:ℝ) hk'.le k) (by positivity))
  apply (Real.log_le_log (by positivity : 0 < (N:ℝ)) hle).trans
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow]
  exact le_of_eq (by ring)

variable {X S : Type*} [AddCommMonoid S] {m : ℕ}

/-- Analytic hypotheses in the original output scale R. For the paper,
decode(s) = R z(G(s)), P(x,s) = P_{x/R}(s) and v(y,i) = y·φᵢ,
including its signed and imaginary variants. -/
theorem scaled_net (Z : Set X) (hz : Z.Nonempty) (z : X → Fin m → ℂ)
    (v : ℝ → Fin m × Fin 4 → S) (decode : S → Fin m → ℂ) (P : X → S → ℝ)
    {u b R C ρ : ℝ} (hu : 0 < u) (hR : 0 < R)
    (hρ : 0 < ρ) (hbρ : 2*b*ρ ≤ 1) (hcρ : C*ρ ≤ 1/8)
    (rad : ∀ x ∈ Z, dist (z x) (decode 0) ≤ b*R)
    (start : ∀ x ∈ Z, P x 0 ≤ 0) (low : ∀ x ∈ Z, ∀ s, -1 ≤ P x s)
    (quad : ∀ x ∈ Z, ∀ s, P x s ≤ 0 → ∀ a : Fin m × Fin 4, ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      P x (s + v y a) ≤ P x s + y * (slope ((z x - decode s) a.1) a.2 / R) + C * y^2) :
    let k := ⌊1 / (ρ/8 * (u/R)^2)⌋₊
    ∃ T : Finset (Fin m → ℂ), T.Nonempty ∧ (↑T : Set (Fin m → ℂ)) ⊆ z '' Z ∧
      T.card ≤ (4*m+k).choose k ∧ T.card ≤ (Fintype.card (Fin m × Fin 4)+1)^k ∧
      ∀ x ∈ Z, ∃ y ∈ T, dist (z x) y ≤ u := by
  intro k
  by_cases hsmall : u ≤ 2*b*R
  · let y := ρ * (u/R)
    let δ := ρ/8 * (u/R)^2
    have hd : 0 < δ := by unfold δ; positivity
    have hy : 0 ≤ y := by unfold y; positivity
    have hy' : y ≤ 1 := by
      have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hR).mpr hsmall) hρ.le
      unfold y
      linarith
    have dec (x : X) (hx : x ∈ Z) (s : S) (hs : P x s ≤ 0)
        (h : u/2 < dist (z x) (decode s)) :
        ∃ a, P x (s + v y a) ≤ P x s - δ := by
      obtain ⟨a,ha⟩ := bad_direction hu h
      refine ⟨a,?_⟩
      have step := quad x hx s hs a y hy hy'
      have drop := potential_drop hρ hu hR hcρ ha
      unfold y at step ⊢
      unfold δ
      linarith
    have cov (x : X) (hx : x ∈ Z) :
        ∃ s ∈ reach (0:S) (fun g a => g + v y a) k, dist (z x) (decode s) ≤ u/2 :=
      terminates 0 (fun g a => g + v y a) (P x) (fun s => dist (z x) (decode s) ≤ u/2)
        hd (start x hx) (low x hx) (fun s hs h => dec x hx s hs (lt_of_not_ge h))
    obtain ⟨T,hT,hsub,hcard,hcov⟩ := recenter Z hz z decode _ u cov
    refine ⟨T,hT,hsub,?_,hcard.trans (card_reach _ _ _),hcov⟩
    have h := hcard.trans (multiset_bound (v y) k)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm m] at h
    exact h
  · obtain ⟨x₀,h₀⟩ := hz
    refine ⟨{z x₀},singleton_nonempty _,?_,?_,?_,?_⟩
    · intro t ht
      have he : t = z x₀ := mem_singleton.mp ht
      exact ⟨x₀,h₀,he.symm⟩
    · rw [card_singleton]
      exact Nat.choose_pos (by omega)
    · rw [card_singleton]
      exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · intro x hx
      refine ⟨z x₀,mem_singleton_self _,?_⟩
      linarith [dist_triangle_right (z x) (z x₀) (decode 0),rad x hx,rad x₀ h₀]

#print axioms log_choose
#print axioms scaled_net
end
end DJR.Greedy
