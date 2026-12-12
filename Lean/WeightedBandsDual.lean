import WeightedBands
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Complex.Basic

/-! Final deterministic assembly of the two classes in §4.1. -/

open Finset
namespace DJR
noncomputable section

/-- A concrete mesh size ensuring the relative error in (A). -/
theorem band_tau {r ε : ℝ} (hr : 1 ≤ r) (he : 0 < ε) (he1 : ε < 1) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1/4 ∧ (1+τ)^(1/r)*((1+τ)/(1-2*τ)) ≤ 1+ε := by
  refine ⟨ε/12, by linarith, by linarith, ?_⟩
  have hc : 0 < 1 - 2*(ε/12) := by linarith
  have hq : 1/r ≤ 1 := (div_le_one (by linarith : 0 < r)).mpr hr
  have hb : (1+ε/12)^(1/r) ≤ 1+ε/12 :=
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hq).trans_eq (Real.rpow_one _)
  refine (mul_le_mul_of_nonneg_right hb (div_nonneg (by positivity) hc.le)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hc]
  nlinarith [mul_lt_mul_of_pos_left he1 he]

def bandError (τ r A D : ℝ) : ℝ := 2*(bandCost τ r A + D)^(1/r)

theorem bandError_pos {τ r A D : ℝ} (ht : 0 < τ) (hr : 0 < r)
    (hA : 0 ≤ A) (hD : 0 ≤ D) : 0 < bandError τ r A D := by
  have h := bandCost_pos ht hr hA
  unfold bandError
  positivity

/-- Balance between the population and sample normalizations. -/
theorem band_density_scale {n m p r : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hp : 2 < p) (hr : r = p/(p-1)) :
    (n/m)^(1/r) * m^(1/2-1/p) = Real.sqrt (n/m) * n^(1/2-1/p) := by
  have he : 1/r = 1/2+(1/2-1/p) := by
    rw [hr]
    have hp0 : 0 < p := by linarith
    have hp1 : 0 < p-1 := by linarith
    field_simp
    ring
  rw [he, Real.rpow_add (div_pos hn hm), mul_assoc, ← Real.mul_rpow (by positivity) hm.le,
      div_mul_cancel₀ _ hm.ne', Real.sqrt_eq_rpow]

theorem band_tail_scale {n h p r : ℝ} (hn : 0 < n) (hh : 0 < h)
    (hp : 2 < p) (hr : r = p/(p-1)) :
    (h^(1-r/p))^(1/r) = (h/Real.sqrt n)^(1-2/p) * n^(1/2-1/p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p-1 := by linarith
  have he : (1-r/p)*(1/r) = 1-2/p := by
    rw [hr]
    field_simp
    ring
  rw [← Real.rpow_mul hh.le, he, Real.div_rpow hh.le (Real.sqrt_nonneg n), Real.sqrt_eq_rpow,
      ← Real.rpow_mul hn.le, show (1/2:ℝ)*(1-2/p) = 1/2-1/p by ring,
      div_mul_cancel₀ _ (by positivity)]

theorem band_main_scale {n m K p r τ ε S : ℝ}
    (hn : 0 < n) (hm : 0 < m) (hS : 0 ≤ S)
    (hp : 2 < p) (hr : r = p/(p-1)) (ht : 0 < τ) (ht2 : 2*τ < 1)
    (mesh : (1+τ)^(1/r)*((1+τ)/(1-2*τ)) ≤ 1+ε)
    (pop : S^(1/r) ≤ K*m^(1/2-1/p)) :
    ((1+τ)*(n/m)*((1+τ)/(1-2*τ))^r*S)^(1/r) ≤
      (1+ε)*Real.sqrt (n/m)*K*n^(1/2-1/p) := by
  have hc : 0 < 1-2*τ := sub_pos.mpr ht2
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) (by linarith)
  have hq : 0 ≤ (1+τ)/(1-2*τ) := div_nonneg (by positivity) hc.le
  rw [Real.mul_rpow (by positivity) hS, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      show (((1+τ)/(1-2*τ))^r)^(1/r) = (1+τ)/(1-2*τ) by
        rw [one_div, Real.rpow_rpow_inv hq hr0.ne']]
  calc
    _ = ((1+τ)^(1/r)*((1+τ)/(1-2*τ))) * ((n/m)^(1/r)*S^(1/r)) := by ring
    _ ≤ (1+ε)*((n/m)^(1/r)*(K*m^(1/2-1/p))) :=
      mul_le_mul mesh (mul_le_mul_of_nonneg_left pop (by positivity))
        (by positivity) ((mul_nonneg (by positivity) hq).trans mesh)
    _ = _ := by
      rw [mul_left_comm ((n/m)^(1/r)), band_density_scale hn hm hp hr]
      ring

/-- The simultaneous conclusions of (I) and (G) for one vector. -/
def BandGood {m : ℕ} (J : Finset (Fin m)) (x : Fin m → ℝ)
    (p r h ℓ τ A α D : ℝ) : Prop :=
  (∀ j : ℕ, bandScale J.card τ j < bandCut p r h ℓ →
      hits J x (bandScale J.card τ j) ≤ α * hits univ x ((1-2*τ)*bandScale J.card τ j) +
      A*((1+(j:ℝ))/(bandScale J.card τ j)^2+h*ℓ)) ∧
  (∑ i ∈ J with bandCut p r h ℓ < x i, (x i)^r) ≤ D*h^(1-r/p)

/-- Apply the two-class estimates to one dual input already split into
its low and high parts. The error constant depends only on the mesh, r
and the two numerical constants in (I) and (G). -/
theorem weighted_dual {m : ℕ} (J : Finset (Fin m)) (z z₁ z₂ : Fin m → ℂ)
    {p r h L τ A D ε K : ℝ}
    (hn : 0 < (J.card : ℝ)) (hm : 0 < (m:ℝ))
    (hp : 2 < p) (hr : r = p/(p-1)) (hh : 0 < h) (hl : 0 < L)
    (hn2 : (J.card : ℝ) ≤ h^2) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (ht : 0 < τ) (ht2 : τ < 1/4)
    (mesh : (1+τ)^(1/r)*((1+τ)/(1-2*τ)) ≤ 1+ε)
    (hsplit : z = z₁ + z₂)
    (pop : (∑ i : Fin m, ‖z₂ i‖^r) ^ (1/r) ≤ K * (m:ℝ)^(1/2-1/p))
    (lo : BandGood J (fun i => ‖z₁ i‖) p r h 1 τ A 0 D)
    (hi : BandGood J (fun i => ‖z₂ i‖) p r h L τ A ((1+τ)*((J.card:ℝ)/m)) D) :
    (∑ i ∈ J, ‖z i‖ ^ r) ^ (1/r) ≤
      ((1+ε)*Real.sqrt ((J.card:ℝ)/m)*K +
       bandError τ r A D*(h/Real.sqrt J.card)^(1-2/p)) * (J.card:ℝ)^(1/2-1/p) := by
  have hr1 : 1 ≤ r := by
    rw [hr, le_div_iff₀ (by linarith : 0 < p-1)]
    linarith
  have hr0 : 0 < r := by linarith
  have hr' : 0 ≤ 1/r := by positivity
  have hr'' : 1/r ≤ 1 := (div_le_one hr0).mpr hr1
  have hc : 0 < 1-2*τ := by linarith
  have he : 0 ≤ (bandCost τ r A + D)*h^(1-r/p) :=
    mul_nonneg (add_nonneg (bandCost_pos ht hr0 hA).le hD) (by positivity)
  have hsmall := weighted_bands J univ (fun i => ‖z₁ i‖)
    (fun i => norm_nonneg _) hn hp hr hh zero_lt_one hn2 hA (le_refl 0)
    ht (by linarith) lo.1 lo.2
  rw [zero_mul, zero_mul, zero_add] at hsmall
  have hlarge := weighted_bands J univ (fun i => ‖z₂ i‖)
    (fun i => norm_nonneg _) hn hp hr hh hl hn2 hA
    (show 0 ≤ (1+τ)*((J.card:ℝ)/m) by positivity) ht (by linarith) hi.1 hi.2
  have hsmall' := Real.rpow_le_rpow (by positivity) hsmall hr'
  have hlarge' := Real.rpow_le_rpow (by positivity) hlarge hr'
  have main := band_main_scale hn hm (by positivity) hp hr ht (by linarith) mesh pop
  have hlarge'' := hlarge'.trans ((Real.rpow_add_le_add_rpow (by positivity) he hr' hr'').trans
    (add_le_add main le_rfl))
  have htri :
      (∑ i ∈ J, ‖z i‖ ^ r) ^ (1/r) ≤
      (∑ i ∈ J, ‖z₁ i‖ ^ r) ^ (1/r) + (∑ i ∈ J, ‖z₂ i‖ ^ r) ^ (1/r) := by
    apply le_trans _ (Real.Lp_add_le_of_nonneg J
      (f := fun i => ‖z₁ i‖) (g := fun i => ‖z₂ i‖) hr1
      (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _))
    rw [hsplit]
    apply Real.rpow_le_rpow (by positivity) _ hr'
    exact sum_le_sum fun i _ => Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) hr0.le
  apply (htri.trans (add_le_add hsmall' hlarge'')).trans
  apply le_of_eq
  rw [Real.mul_rpow (add_nonneg (bandCost_pos ht hr0 hA).le hD)
    (show 0 ≤ h^(1-r/p) by positivity), band_tail_scale hn hh hp hr]
  unfold bandError
  ring

#print axioms weighted_dual
end
end DJR
