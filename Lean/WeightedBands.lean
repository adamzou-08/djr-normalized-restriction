import NoLog

/-!
The deterministic weighted summation of §4.1. Write B = 1+τ, R = B^r,
v = n^(-r/2). A level charges (R-1) v R^j rather than the larger R v R^j.
This preserves the leading constant in the second class. All sums are
finite, including when the cutoff is below the starting scale.
-/

open Finset
namespace DJR
noncomputable section

/-- First moment of a finite geometric series. -/
theorem weighted_geom {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    (∑ j ∈ range K, (1 + (j : ℝ)) * x^j) ≤ 1 / (1-x)^2 := by
  have aux (k : ℕ) : (∑ j ∈ range k, (1 + (j : ℝ)) * x^j) * (1-x) =
      (∑ j ∈ range k, x^j) - (k:ℝ) * x^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, sum_range_succ, add_mul, ih, pow_succ, Nat.cast_succ]
      ring
  apply (le_div_iff₀ (pow_pos (sub_pos.mpr hx1) 2)).mpr
  rw [sq, ← mul_assoc, aux, sub_mul, geom_sum_mul_neg]
  exact (sub_le_self _ (mul_nonneg (by positivity) (sub_nonneg.mpr hx1.le))).trans
    (sub_le_self _ (pow_nonneg hx K))

/-- Capture the smaller of the mass and the last grid point, with exact
telescoping weights. -/
theorem weighted_capture {v R : ℝ} (hv : 0 ≤ v) (hR : 1 < R)
    (t : ℝ) (K : ℕ) :
    t ≤ v + (R-1) * layers v R t K + (if v * R^K < t then t else 0) := by
  have h (j : ℕ) : min (v * R^j) t ≤ v + (R-1)*layers v R t j := by
    induction j with
    | zero => simp [layers]
    | succ j ih =>
      unfold layers at *
      rw [sum_range_succ]
      by_cases hj : v * R^j < t
      · rw [min_eq_left hj.le] at ih
        rw [ite_eq_left hj, pow_succ]
        apply (min_le_left _ _).trans
        linarith
      · rw [min_eq_right (le_of_not_gt hj)] at ih
        rw [ite_eq_right hj, add_zero]
        exact (min_le_right _ _).trans ih
  split
  · exact le_add_of_nonneg_left (add_nonneg hv (mul_nonneg
      (sub_nonneg.mpr hR.le) (layers_nonneg hv (by linarith) t K)))
  · rename_i he
    simpa [min_eq_right (le_of_not_gt he)] using h K

variable {ι : Type*}

/-- Abstract deterministic inequality in power coordinates. The parameter β
absorbs the inverse square of the starting scale. The constant error γ
is only charged up to the actual cutoff L. -/
theorem weighted_levels (J U : Finset ι) (a b : ι → ℝ) (K : ℕ)
    {v R L Q α β γ : ℝ}
    (hv : 0 ≤ v) (hR : 1 < R) (hQ : R < Q)
    (hL : 0 ≤ L) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hb : ∀ i ∈ U, 0 ≤ b i)
    (below : ∀ j ∈ range K, v * R^j < L)
    (level : ∀ j ∈ range K, hits J a (v * R^j) ≤
      α * hits U b (v * R^j) + β * (1+(j:ℝ))/Q^j + γ) :
    ∑ i ∈ J, a i ≤ J.card * v +
      (R-1) * (α * (R / (R-1) * ∑ i ∈ U, b i) +
        v * β * (1 / (1-R/Q)^2) + γ * (R / (R-1) * L)) +
      ∑ i ∈ J with v * R^K < a i, a i := by
  have hr : 0 < R := by linarith
  have hq : 0 < Q := hr.trans hQ
  have hs : ∑ i ∈ U, layers v R (b i) K ≤ R / (R-1) * ∑ i ∈ U, b i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => layers_charge hv hR (hb i hi) K
  have ht : ∑ i ∈ J, layers v R (a i) K ≤
      α * (R / (R-1) * ∑ i ∈ U, b i) +
        v * β * (1 / (1-R/Q)^2) + γ * (R / (R-1) * L) := by
    calc
      _ = ∑ j ∈ range K, v * R^j * hits J a (v * R^j) := layer_swap J a v R K
      _ ≤ ∑ j ∈ range K, (α * (v * R^j * hits U b (v * R^j)) +
           v * β * ((1+(j:ℝ)) * (R/Q)^j) + γ * (if v * R^j < L then v * R^j else 0)) := by
        refine sum_le_sum fun j hj => ?_
        apply (mul_le_mul_of_nonneg_left (level j hj) (by positivity : 0 ≤ v * R^j)).trans
        rw [div_pow, ite_eq_left (below j hj)]
        exact le_of_eq (by ring)
      _ = α * (∑ i ∈ U, layers v R (b i) K) +
          v * β * (∑ j ∈ range K, (1+(j:ℝ)) * (R/Q)^j) +
          γ * layers v R L K := by
        rw [sum_add_distrib, sum_add_distrib, layer_swap U b v R K,
          mul_sum, mul_sum, layers, mul_sum]
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs hα)
        (mul_le_mul_of_nonneg_left (weighted_geom (div_nonneg hr.le hq.le)
            ((div_lt_one hq).mpr hQ) K) (mul_nonneg hv hβ)))
        (mul_le_mul_of_nonneg_left (layers_charge hv hR hL K) hγ)
  have hw := sum_le_sum (s := J) (fun i _ => weighted_capture hv hR (a i) K)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter] at hw
  exact hw.trans (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hR.le))) le_rfl)

def bandScale (n τ : ℝ) (j : ℕ) : ℝ := n^(-(1/2:ℝ)) * (1+τ)^j

def bandCut (p r h ℓ : ℝ) : ℝ := h^(-(1/p)) * ℓ^(-(1/r))

def bandCost (τ r A : ℝ) : ℝ :=
  1 + A * (((1+τ)^r-1) * (1/(1-(1+τ)^r/(1+τ)^2)^2) + (1+τ)^r)

theorem bandCost_pos {τ r A : ℝ} (hτ : 0 < τ) (hr : 0 < r) (hA : 0 ≤ A) :
    0 < bandCost τ r A := by
  have h1 : 1 < (1+τ)^r := Real.one_lt_rpow (by linarith) hr
  have h2 : 0 < (1+τ)^r-1 := sub_pos.mpr h1
  unfold bandCost
  positivity

theorem band_power {u B : ℝ} (hu : 0 ≤ u) (hB : 0 ≤ B) (r : ℝ) (j : ℕ) :
    (u * B^j)^r = u^r * (B^r)^j := by
  rw [Real.mul_rpow hu (by positivity), ← Real.rpow_natCast_mul hB,
    mul_comm (j:ℝ), Real.rpow_mul_natCast hB]

theorem hits_rescale (U : Finset ι) (x : ι → ℝ) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    hits U (fun i => x i / c) u = hits U x (c*u) := by
  have h (i : ι) : u < x i / c ↔ c*u < x i := by
    rw [lt_div_iff₀ hc, mul_comm]
  simp only [hits, h]

theorem band_ratio {B r : ℝ} (hB : 1 < B) (hr : 0 < r) (hr2 : r < 2) :
    1 < B^r ∧ B^r < B^2 := by
  refine ⟨Real.one_lt_rpow hB hr, ?_⟩
  exact (Real.rpow_lt_rpow_of_exponent_lt hB hr2).trans_eq (by norm_num)

theorem band_last {u B : ℝ} (hu : 0 < u) (hB : 1 < B) (L : ℝ) :
    ∃ K : ℕ, L ≤ u * B^K ∧ ∀ j ∈ range K, u * B^j < L := by
  have ex : ∃ k : ℕ, L ≤ u * B^k := by
    obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (L/u) hB
    exact ⟨k, by rw [mul_comm]; exact ((div_lt_iff₀ hu).mp hk).le⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ hj =>
    lt_of_not_ge (Nat.find_min ex (mem_range.mp hj))⟩

theorem band_error {n B : ℝ} (hn : 0 < n) (hB : 0 < B)
    (A h ℓ : ℝ) (j : ℕ) :
    A*((1+(j:ℝ))/(n^(-(1/2:ℝ))*B^j)^2+h*ℓ) =
    (A*n)*(1+(j:ℝ))/(B^2)^j + A*(h*ℓ) := by
  have hu : (n^(-(1/2:ℝ)))^2 = 1/n := by
    rw [← Real.rpow_mul_natCast hn.le]
    norm_num [Real.rpow_neg_one]
  rw [mul_pow, hu, pow_right_comm B j 2]
  field_simp

/-- The first class uses α=0 and ℓ=1. The second uses α=(1+τ)δ and
ℓ=log(e/δ). The result is uniform even when the cutoff is below u₀. -/
theorem weighted_bands (J U : Finset ι) (x : ι → ℝ)
    {p r h ℓ τ A α D : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hn : 0 < (J.card : ℝ))
    (hp : 2 < p) (hr : r = p/(p-1)) (hh : 0 < h) (hl : 0 < ℓ)
    (hn2 : (J.card : ℝ) ≤ h^2) (hA : 0 ≤ A) (ha : 0 ≤ α)
    (ht : 0 < τ) (ht2 : 2*τ < 1)
    (level : ∀ j : ℕ, bandScale J.card τ j < bandCut p r h ℓ →
      hits J x (bandScale J.card τ j) ≤ α * hits U x ((1-2*τ)*bandScale J.card τ j) +
      A*((1+(j:ℝ))/(bandScale J.card τ j)^2+h*ℓ))
    (tail : (∑ i ∈ J with bandCut p r h ℓ < x i, (x i)^r) ≤ D*h^(1-r/p)) :
    (∑ i ∈ J, (x i)^r) ≤
      α*((1+τ)/(1-2*τ))^r * (∑ i ∈ U, (x i)^r) +
      (bandCost τ r A + D)*h^(1-r/p) := by
  let u := (J.card:ℝ)^(-(1/2:ℝ))
  let B := 1+τ
  let c := 1-2*τ
  let L := bandCut p r h ℓ
  let R := B^r
  have hu : 0 < u := by unfold u; positivity
  have hB : 1 < B := by unfold B; linarith
  have hB0 : 0 < B := by linarith
  have hc : 0 < c := sub_pos.mpr ht2
  have hL : 0 < L := by unfold L bandCut; positivity
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) (by linarith)
  have hr2 : r < 2 := by rw [hr]; exact (div_lt_iff₀ (by linarith : 0 < p-1)).mpr (by linarith)
  have hR : 1 < R := (band_ratio hB hr0 hr2).1
  have hQ : R < B^2 := (band_ratio hB hr0 hr2).2
  obtain ⟨K,hK,below⟩ := band_last hu hB L
  have hcx (i : ι) : 0 ≤ x i / c := div_nonneg (hx i) hc.le
  have lev (j : ℕ) (hj : j ∈ range K) :
      hits J (fun i => (x i)^r) (u^r * R^j) ≤
        α * hits U (fun i => (x i/c)^r) (u^r * R^j) +
        (A * J.card)*(1+(j:ℝ))/(B^2)^j + A*(h*ℓ) := by
    have hs : 0 ≤ u * B^j := by positivity
    unfold R
    rw [← band_power hu.le hB0.le, hits_power J x hx hs hr0,
        hits_power U (fun i => x i/c) hcx hs hr0, hits_rescale U x hc, add_assoc,
        ← band_error hn hB0]
    exact level j (below j hj)
  have low (j : ℕ) (hj : j ∈ range K) : u^r * R^j < L^r := by
    unfold R
    rw [← band_power hu.le hB0.le]
    exact Real.rpow_lt_rpow (by positivity) (below j hj) hr0
  have last : (∑ i ∈ J with u^r * R^K < (x i)^r, (x i)^r) ≤ D*h^(1-r/p) := by
    apply le_trans _ tail
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hi,hlow⟩ := mem_filter.mp hi
      refine mem_filter.mpr ⟨hi,?_⟩
      unfold R at hlow
      rw [← band_power hu.le hB0.le] at hlow
      by_contra! h
      exact (not_le.mpr hlow) (Real.rpow_le_rpow (hx i) (h.trans hK) hr0.le)
    · exact fun i _ _ => Real.rpow_nonneg (hx i) _
  have hs := weighted_levels J U (fun i => (x i)^r) (fun i => (x i/c)^r) K
      (Real.rpow_nonneg hu.le r) hR hQ (Real.rpow_nonneg hL.le r) ha
      (by positivity : 0 ≤ A * J.card) (by positivity : 0 ≤ A*(h*ℓ))
      (fun i _ => Real.rpow_nonneg (hcx i) r) low lev
  have hu0 : (J.card : ℝ) * u^r ≤ h^(1-r/p) := by
    rw [hr]
    exact small_scale hp hh hn hn2
  have hmid : u^r * (A * J.card) * (1 / (1-R/B^2)^2) ≤
      A * h^(1-r/p) * (1 / (1-R/B^2)^2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [show u^r * (A * J.card) = A * ((J.card : ℝ) * u^r) by ring]
    exact mul_le_mul_of_nonneg_left hu0 hA
  have hhi : A*(h*ℓ)*(R/(R-1)*L^r) = A*(R/(R-1))*h^(1-r/p) := by
    rw [show A*(h*ℓ)*(R/(R-1)*L^r) = A*(R/(R-1))*(h*ℓ*L^r) by ring]
    unfold L bandCut
    rw [cutoff_cancel hh hl hr0]
  have hsum : (∑ i ∈ U, (x i/c)^r) = (∑ i ∈ U, (x i)^r) / c^r := by
    rw [div_eq_mul_inv, sum_mul]
    simp only [← div_eq_mul_inv]
    exact sum_congr rfl fun i _ => Real.div_rpow (hx i) hc.le r
  apply hs.trans
  apply le_trans (add_le_add (add_le_add hu0
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hmid) (le_of_eq hhi))
        (sub_nonneg.mpr hR.le))) last)
  apply le_of_eq
  rw [hsum, Real.div_rpow hB0.le hc.le]
  change _ = α * (R/c^r) * _ + ((1 + A * ((R-1)*(1/(1-R/B^2)^2)+R)) + D) * _
  have hR1 : R - 1 ≠ 0 := (sub_pos.mpr hR).ne'
  have hRR : (R-1)*(R/(R-1)) = R := mul_div_cancel₀ _ hR1
  rw [mul_add (R-1), mul_add (R-1), mul_left_comm (R-1) α,
      ← mul_assoc (R-1) (R/(R-1)), hRR,
      ← mul_assoc (R-1) (A*(R/(R-1))), mul_left_comm (R-1) A (R/(R-1)), hRR]
  ring

#print axioms weighted_bands
end
end DJR
