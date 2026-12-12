import Levels
import Scaling

/-! Join the dyadic estimates with the actual cutoff in Section 5. The
one-level counting hypotheses and the large-coordinate estimate are inputs.
All quantities are finite. Only the first class needs α = 0. -/
open Finset
namespace DJR
noncomputable section
variable {ι : Type*}

theorem hits_power (S : Finset ι) (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i)
    {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r) :
    hits S (fun i => (x i)^r) (u^r) = hits S x u := by
  have iff' (i : ι) : u^r < (x i)^r ↔ u < x i := by
    constructor
    · intro h
      exact lt_of_not_ge fun hh => (not_le.mpr h) (Real.rpow_le_rpow (hx i) hh hr.le)
    · exact fun h => Real.rpow_lt_rpow hu h hr
  simp only [hits, iff']

theorem hits_four (U : Finset ι) (x : ι → ℝ) (u : ℝ) :
    hits U (fun i => 4*x i) u = hits U x (u/4) := by
  have iff' (i : ι) : u < 4*x i ↔ u/4 < x i := by constructor <;> intro h <;> linarith
  simp only [hits, iff']

/-- There is no number-of-levels multiplier or logarithm in the conclusion.
Take ℓ = log m, α = Cδ or 0, x i = ‖zᵢ‖ and D = the bound in (9). -/
theorem no_log (J U : Finset ι) (x : ι → ℝ) (K : ℕ)
    {p r h ℓ u L R A α D : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hn : 0 < (J.card : ℝ))
    (hp : 2 < p) (hr : r = p/(p-1)) (hh : 0 < h) (hl : 0 < ℓ)
    (hn2 : (J.card : ℝ) ≤ h^2) (hA : 0 ≤ A) (ha : 0 ≤ α)
    (hu : u = (J.card : ℝ)^(-(1/2:ℝ))) (hL : L = h^(-(1/p)) * ℓ^(-(1/r)))
    (hR : R = (2:ℝ)^r) (hK : L ≤ u * 2^K) (hK' : u * 2^K ≤ 2 * L)
    (level : ∀ j ∈ range K, hits J x (u * 2^j) ≤
       α * hits U x (u * 2^j / 4) + A * J.card / 4^j + A * (h * ℓ))
    (tail : (∑ i ∈ J with L < x i, (x i)^r) ≤ D) :
    (∑ i ∈ J, (x i)^r) ≤ h^(1-r/p) +
      R * (α * (R / (R-1) * ∑ i ∈ U, (4*x i)^r) +
        A * h^(1-r/p) * (1 / (1-R/4)) + A * R * h^(1-r/p) / (R-1)) + D := by
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) (by linarith)
  have hr2 : r < 2 := by rw [hr]; exact (div_lt_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  have hR1 : 1 < R := hR.symm ▸ (ratio_range hr0 hr2).1
  have hR4 : R < 4 := hR.symm ▸ (ratio_range hr0 hr2).2
  have hR0 : 0 < R := by linarith
  have hu0 : 0 < u := by rw [hu]; positivity
  have hL0 : 0 < L := by rw [hL]; positivity
  have h4 (i : ι) : 0 ≤ 4*x i := mul_nonneg (by norm_num) (hx i)
  have lev (j : ℕ) (hj : j ∈ range K) :
      hits J (fun i => (x i)^r) (u^r * R^j) ≤
        α * hits U (fun i => (4*x i)^r) (u^r * R^j) + A * J.card / 4^j + A * (h * ℓ) := by
    have hs : 0 ≤ u * 2^j := by positivity
    rw [hR, ← level_power hu0.le, hits_power J x hx hs hr0,
        hits_power U (fun i => 4*x i) h4 hs hr0, hits_four U x]
    exact level j hj
  have ht : (∑ i ∈ J with u^r * R^K < (x i)^r, (x i)^r) ≤ D := by
    apply le_trans _ tail
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hi,hlow⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,?_⟩
      rw [hR, ← level_power hu0.le] at hlow
      by_contra! ht
      exact (not_le.mpr hlow) (Real.rpow_le_rpow (hx i) (ht.trans hK) hr0.le)
    · exact fun i _ _ => Real.rpow_nonneg (hx i) _
  have hlow : (J.card : ℝ) * u^r ≤ h^(1-r/p) := by
    rw [hu, hr]
    exact small_scale hp hh hn hn2
  have hend : u^r * R^K ≤ R * L^r := by
    rw [hR, ← level_power hu0.le, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hL0.le]
    exact Real.rpow_le_rpow (by positivity) hK' hr0.le
  have hmid : u^r * (A * J.card) * (1 / (1-R/4)) ≤ A * h^(1-r/p) * (1 / (1-R/4)) := by
    apply mul_le_mul_of_nonneg_right _ (one_div_nonneg.mpr (by linarith))
    rw [show u^r * (A * J.card) = A * ((J.card : ℝ) * u^r) by ring]
    exact mul_le_mul_of_nonneg_left hlow hA
  have hb : u^r * (A * (h * ℓ)) * (R^K/(R-1)) ≤ A * R * h^(1-r/p) / (R-1) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by linarith)
    calc
      _ = A * (h * ℓ) * (u^r * R^K) := by ring
      _ ≤ A * (h * ℓ) * (R * L^r) := mul_le_mul_of_nonneg_left hend (by positivity)
      _ = A * R * (h * ℓ * L^r) := by ring
      _ = _ := by rw [hL, cutoff_cancel hh hl hr0]
  have hs := sum_levels J U (fun i => (x i)^r) (fun i => (4*x i)^r) K
      (Real.rpow_nonneg hu0.le r) hR1 hR4 ha (by positivity : 0 ≤ A * J.card)
      (by positivity : 0 ≤ A * (h * ℓ)) (fun i _ => Real.rpow_nonneg (h4 i) r) lev
  exact hs.trans (add_le_add (add_le_add hlow
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hmid) hb) hR0.le)) ht)

#print axioms no_log
end
end DJR
