import LargeCoords
import SampleTailNet

/-! Control of both large-coordinate tails at the two separate cutoffs. -/
namespace DJR
open Finset Real GridCosts
noncomputable section
variable {m n : ℕ} {p r b τ h L ℓ ξ A C R G C₁ C₂ : ℝ}

theorem large_one (Z : Set (Coords m)) (hm : 0 < m)
    (hn : 1 ≤ n) (hnm : n ≤ m) (hL : L = log (exp 1 / ((n:ℝ)/m)))
    (hp : 2 < p) (hr : 1 < r) (hr2 : r < 2) (hb : 0 < b)
    (ht : 0 < τ) (ht' : τ < 1/4) (hh : 0 < h) (hl : 0 < ℓ)
    (hle : ℓ ≤ L) (ha : 0 < A) (hc : 0 < C)
    (hA : exp 1 * (2*b)^p * tailFactor (p/r) ≤ A)
    (hG : 2 * (unionCost τ + C * G) ≤ A)
    (hnet : netBound Z C R) (hsmall : smallSets Z b p r)
    (hcost : let u := bandCut p r h ℓ
             (R/(τ*u))^2 * log (exp 1 + (m:ℝ)*(τ*u/R)^2) ≤ G*h*L) :
    Mostly m n (exp (-(unionCost τ)*h*L)) (tailHolds Z ℓ A b p r h) := by
  let u := bandCut p r h ℓ
  have hu : 0 < u := by unfold u bandCut; positivity
  have hpos : 0 < L := hl.trans_le hle
  have hδ : 0 < (n:ℝ)/m := div_pos (by exact_mod_cast hn) (by exact_mod_cast hm)
  have hd : (n:ℝ)/m ≤ 1 := (div_le_one (by exact_mod_cast hm : 0 < (m:ℝ))).mpr (by exact_mod_cast hnm)
  obtain ⟨T,hT,hsub,hsize,hcov⟩ := hnet (τ*u) (mul_pos ht hu)
  have hcst : log T.card ≤ A*h*L/2 - unionCost τ*h*L := by
    rw [mul_assoc C] at hsize
    refine hsize.trans ((mul_le_mul_of_nonneg_left hcost hc.le).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hG (mul_pos hh hpos).le]
  have hbase := fun w hw => tail_rate (by linarith : 0 < p) (by linarith : 0 < r) hb
      ht' hh hl hle hδ hd hL ha hA (hsmall w (hsub hw))
  apply (net_first hm hnm Z T hT hcov (mul_pos ha hh) hpos.le hcst hbase).weaken le_rfl
  intro J _ hJ z hz
  let S := J.filter fun i => u < ‖z i‖
  have hcard : (S.card:ℝ) ≤ A*h := hJ z hz
  have hd0 : 0 ≤ 1-r/p := sub_nonneg.mpr ((div_le_one (by linarith : 0 < p)).mpr (by linarith))
  refine (hsmall z hz S).trans ?_
  rw [mul_assoc, ← mul_rpow ha.le hh.le]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hcard hd0) (by positivity)

theorem both_tails (Z₁ Z₂ : Set (Coords m)) (hm : 0 < m) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hl : L = log (exp 1 / ((n:ℝ)/m))) (hh : 1 ≤ h) (hnh : (n:ℝ) ≤ h^2)
    (hp : 2 < p) (hr : 1 < r) (hr2 : r < 2) (hb : 0 < b)
    (ht : 0 < τ) (ht' : τ < 1/4) (hx : 0 < ξ) (hc1 : 0 < C₁) (hc2 : 0 < C₂)
    (hA : tailBudget p r b τ ξ C₁ C₂ ≤ A) (ha : 0 < A)
    (h1 : netBound Z₁ C₁ 1) (h2 : netBound Z₂ C₂ (((n:ℝ)/m)^ξ))
    (hs1 : smallSets Z₁ b p r) (hs2 : smallSets Z₂ b p r) :
    Mostly m n (exp (-(unionCost τ)*h*L)) (tailHolds Z₁ 1 A b p r h) ∧
    Mostly m n (exp (-(unionCost τ)*h*L)) (tailHolds Z₂ L A b p r h) := by
  have hmr : 0 < (m:ℝ) := by exact_mod_cast hm
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn
  have hδ := div_pos hnr hmr
  have hd : (n:ℝ)/m ≤ 1 := (div_le_one hmr).mpr (by exact_mod_cast hnm)
  have hL := log_density hδ hd hl
  have ht1 : τ ≤ 1 := by linarith
  obtain ⟨ha₀,ha₁⟩ := max_le_iff.mp hA
  constructor
  · have hcost := cutoff_first hp ht ht1 hmr hnr rfl hd hl hh hnh
      (show bandCut p r h 1 = h^(-(1/p)) by simp [bandCut])
    apply large_one Z₁ hm hn hnm hl hp hr hr2 hb ht ht' (by linarith) zero_lt_one hL ha hc1 ha₀ _ h1 hs1 hcost
    apply le_trans _ ha₁
    gcongr
    exact le_max_left _ _
  · have hcost := cutoff_second hx hp (by linarith : 0 < r) ht ht1 hmr hnr rfl hd hl hh hnh
      (show bandCut p r h L = _ from rfl)
    apply large_one Z₂ hm hn hnm hl hp hr hr2 hb ht ht' (by linarith) (by linarith) le_rfl ha hc2 ha₀ _ h2 hs2 hcost
    apply le_trans _ ha₁
    gcongr
    exact le_max_right _ _

end
end DJR
