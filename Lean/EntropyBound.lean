import QuantitativeCover

/-! Removing the integer floor in the multiset entropy estimate. -/
namespace DJR.Greedy
open Finset
open scoped Classical
noncomputable section

theorem continuous_count {M k K : ℝ} (hM : 0 ≤ M) (hk : 0 < k) (hkK : k ≤ K) :
    k * (1 + Real.log (1 + M/k)) ≤ K * (1 + Real.log (1 + M/K)) := by
  have hK := hk.trans_le hkK
  have hR : 1 + M/k ≤ K/k * (1 + M/K) := by
    rw [show K/k*(1+M/K) = K/k + M/k by field_simp]
    exact add_le_add ((le_div_iff₀ hk).mpr (by simpa using hkK)) le_rfl
  have h := Real.log_le_log (by positivity : 0 < 1+M/k) hR
  rw [Real.log_mul (by positivity) (by positivity)] at h
  have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < K/k)
  have h2 := Real.log_nonneg (show 1 ≤ 1+M/K from le_add_of_nonneg_right (by positivity))
  have h3 := mul_le_mul_of_nonneg_left h hk.le
  have h4 := mul_le_mul_of_nonneg_left h1 hk.le
  have h5 := mul_le_mul_of_nonneg_right hkK h2
  have hx : k * (K/k) = K := by field_simp
  linarith

theorem continuous_entropy {M N : ℕ} {K : ℝ} (hN : 0 < N)
    (hK : 0 < K) (hc : N ≤ (M+⌊K⌋₊).choose ⌊K⌋₊) :
    Real.log N ≤ K * (1 + Real.log (1 + M/K)) := by
  by_cases h : ⌊K⌋₊ = 0
  · rw [h, Nat.choose_zero_right] at hc
    have hN' : N = 1 := by omega
    rw [hN', Nat.cast_one, Real.log_one]
    have hlog := Real.log_nonneg (show 1 ≤ 1+(M:ℝ)/K from le_add_of_nonneg_right (by positivity))
    positivity
  · have hk := Nat.pos_of_ne_zero h
    refine (log_choose hN hk hc).trans ?_
    exact continuous_count (by positivity) (by exact_mod_cast hk) (Nat.floor_le hK.le)

/-- The sharp scale-dependent net estimate for fixed-size additive greedy steps.
The conclusion produces one intrinsic net with simultaneous cardinality bounds.
The two real entropy bounds hold at every positive scale, even if K < 1. -/
theorem joint_entropy {X S : Type*} [AddCommMonoid S] {m : ℕ} (hm : 1 ≤ m)
    (Z : Set X) (hz : Z.Nonempty) (z : X → Fin m → ℂ)
    (v : ℝ → Fin m × Fin 4 → S) (decode : S → Fin m → ℂ) (P : X → S → ℝ)
    {u b R C ρ : ℝ} (hu : 0 < u) (hR : 0 < R)
    (hρ : 0 < ρ) (hbρ : 2*b*ρ ≤ 1) (hcρ : C*ρ ≤ 1/8)
    (rad : ∀ x ∈ Z, dist (z x) (decode 0) ≤ b*R)
    (start : ∀ x ∈ Z, P x 0 ≤ 0) (low : ∀ x ∈ Z, ∀ s, -1 ≤ P x s)
    (quad : ∀ x ∈ Z, ∀ s, P x s ≤ 0 → ∀ a : Fin m × Fin 4, ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      P x (s + v y a) ≤ P x s + y * (slope ((z x - decode s) a.1) a.2 / R) + C * y^2) :
    let K := 8/ρ * (R/u)^2
    ∃ T : Finset (Fin m → ℂ), T.Nonempty ∧ (↑T : Set (Fin m → ℂ)) ⊆ z '' Z ∧
      T.card ≤ (4*m+⌊K⌋₊).choose ⌊K⌋₊ ∧
      Real.log T.card ≤ K * (1 + Real.log (1 + 4*(m:ℝ)/K)) ∧
      Real.log T.card ≤ 24/ρ * (R/u)^2 * Real.log (2*(m:ℝ)) ∧
      ∀ x ∈ Z, ∃ y ∈ T, dist (z x) y ≤ u := by
  intro K
  obtain ⟨T,hT,hsub,hcard,hword,hcov⟩ :=
    scaled_net Z hz z v decode P hu hR hρ hbρ hcρ rad start low quad
  have hK : 0 < K := by unfold K; positivity
  have heq : 1/(ρ/8*(u/R)^2) = K := by unfold K; field_simp
  rw [heq] at hcard
  have hn := card_pos.mpr hT
  refine ⟨T,hT,hsub,hcard,?_,entropy_card hm hn hρ hu hR hword,hcov⟩
  have he := continuous_entropy hn hK hcard
  push_cast at he
  exact he

#print axioms joint_entropy
end
end DJR.Greedy
