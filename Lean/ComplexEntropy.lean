import GreedyNet

/-!
A finite-dimensional consequence of the analytic potential estimate (6).
The coordinates z and decode are both in the ORIGINAL scale R.
The linear term in (6) is normalized by R. For the four signed directions
the slightly weaker bound u/4 replaces u/(2√2).
-/
namespace DJR.Greedy
open Finset
open scoped Classical
noncomputable section

/-- Real slopes for directions +1, −1, +i, −i applied to the target minus decoder. -/
def slope (z : ℂ) (j : Fin 4) : ℝ :=
  if j.val = 0 then -z.re else if j.val = 1 then z.re else
  if j.val = 2 then -z.im else z.im

theorem signed_slope {z : ℂ} {u : ℝ} (hz : u/2 < ‖z‖) :
    ∃ j : Fin 4, slope z j ≤ -(u/4) := by
  by_contra! h
  have h0 : -(u/4) < -z.re := by simpa [slope] using h 0
  have h1 : -(u/4) < z.re := by simpa [slope] using h 1
  have h2 : -(u/4) < -z.im := by simpa [slope] using h 2
  have h3 : -(u/4) < z.im := by simpa [slope] using h 3
  have hr : |z.re| ≤ u/4 := abs_le.mpr ⟨h1.le,by linarith⟩
  have hi : |z.im| ≤ u/4 := abs_le.mpr ⟨h3.le,by linarith⟩
  linarith [Complex.norm_le_abs_re_add_abs_im z]

theorem bad_direction {m : ℕ} {x y : Fin m → ℂ} {u : ℝ} (hu : 0 < u)
    (hd : u/2 < dist x y) :
    ∃ a : Fin m × Fin 4, slope ((x-y) a.1) a.2 ≤ -(u/4) := by
  have hf : ∃ i, u/2 < ‖(x-y) i‖ := by
    by_contra! h
    rw [dist_eq_norm] at hd
    exact hd.not_ge ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ u/2)).mpr h)
  obtain ⟨i,hi⟩ := hf
  obtain ⟨j,hj⟩ := signed_slope hi
  exact ⟨(i,j),hj⟩

theorem potential_drop {C ρ u R t : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (hR : 0 < R)
    (hc : C * ρ ≤ 1/8) (ht : t ≤ -(u/4)) :
    (ρ * (u/R)) * (t/R) + C * (ρ * (u/R))^2 ≤ -(ρ/8 * (u/R)^2) := by
  have h1 : t/R ≤ -(u/R)/4 := by
    rw [show -(u/R)/4 = (-(u/4))/R by ring]
    exact div_le_div_of_nonneg_right ht hR.le
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ρ * (u/R))
  have h3 := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ ρ * (u/R)^2)
  linarith

theorem alphabet_log {m : ℕ} (hm : 1 ≤ m) :
    Real.log (↑(Fintype.card (Fin m × Fin 4) + 1) : ℝ) ≤
      3 * Real.log (2 * (m:ℝ)) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hsq : (1:ℝ) ≤ (m:ℝ)^2 := one_le_pow₀ hm'
  have hpoly : (m:ℝ) * 4 + 1 ≤ (2 * (m:ℝ))^3 := by
    nlinarith [mul_le_mul_of_nonneg_right hsq (show (0:ℝ) ≤ m by positivity)]
  have h := Real.log_le_log (by positivity) hpoly
  rw [Real.log_pow] at h
  norm_num at h
  exact h

theorem entropy_card {m N : ℕ} (hm : 1 ≤ m) (hN : 0 < N)
    {ρ u R : ℝ} (hρ : 0 < ρ) (hu : 0 < u) (hR : 0 < R)
    (hc : N ≤ (Fintype.card (Fin m × Fin 4) + 1)^⌊1/(ρ/8 * (u/R)^2)⌋₊) :
    Real.log N ≤ 24/ρ * (R/u)^2 * Real.log (2 * (m:ℝ)) := by
  let K := ⌊1/(ρ/8 * (u/R)^2)⌋₊
  let L := Fintype.card (Fin m × Fin 4) + 1
  have hn : (N:ℝ) ≤ (L:ℝ)^K := by exact_mod_cast hc
  have hL : 1 ≤ (L:ℝ) := by exact_mod_cast (show 1 ≤ L from Nat.succ_pos _)
  have hk : (K:ℝ) ≤ 1/(ρ/8 * (u/R)^2) := Nat.floor_le (by positivity)
  calc
    Real.log N ≤ Real.log ((L:ℝ)^K) := Real.log_le_log (by positivity) hn
    _ = (K:ℝ) * Real.log (L:ℝ) := Real.log_pow _ _
    _ ≤ 1/(ρ/8 * (u/R)^2) * (3 * Real.log (2 * (m:ℝ))) :=
      mul_le_mul hk (alphabet_log hm) (Real.log_nonneg hL) (by positivity)
    _ = _ := by field_simp; ring

end
end DJR.Greedy
