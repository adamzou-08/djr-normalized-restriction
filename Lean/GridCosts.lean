import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Uniform estimates for the two nets in the random restriction argument.
All constants below are explicit functions of the exponents and mesh size.
In particular they are independent of the population and of its sampling density. -/

namespace DJR.GridCosts
noncomputable section
open Real

variable {δ L a b m n h u x ξ τ p r : ℝ}

/-- Uniform cost of absorbing a power of the density logarithm. -/
def weight (a b : ℝ) : ℝ := exp (a - b * log (a / b))

theorem weight_pos (a b : ℝ) : 0 < weight a b := exp_pos _

theorem log_density (hδ : 0 < δ) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ)) :
    1 ≤ L := by
  rw [hl, log_div (exp_pos _).ne' hδ.ne', log_exp]
  linarith [log_nonpos hδ.le hδ']

theorem absorb (ha : 0 < a) (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : L = log (exp 1 / δ)) : δ^a * L^b ≤ weight a b := by
  have hL : 0 < L := zero_lt_one.trans_le (log_density hδ hδ' hl)
  rw [log_div (exp_pos _).ne' hδ.ne', log_exp] at hl
  have h := log_le_sub_one_of_pos (show 0 < a / b * L by positivity)
  rw [log_mul (by positivity) hL.ne'] at h
  have hh := mul_le_mul_of_nonneg_left h hb.le
  rw [mul_sub, show b * (a / b * L) = a * L by field_simp] at hh
  rw [weight, rpow_def_of_pos hδ, rpow_def_of_pos hL, ← exp_add, exp_le_exp]
  linarith [congrArg (a * ·) hl]

theorem grid_base (ha : a ≤ 1/2) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : L = log (exp 1 / δ)) :
    δ * δ^(-a) ≤ exp (1/2) * exp (-L/2) := by
  calc
    _ = δ ^ (1-a) := by rw [sub_eq_add_neg, rpow_add hδ, rpow_one]
    _ ≤ δ ^ (1/2:ℝ) := rpow_le_rpow_of_exponent_ge hδ hδ' (by linarith)
    _ = _ := by
      rw [rpow_def_of_pos hδ, ← exp_add, hl, log_div (exp_pos _).ne' hδ.ne', log_exp]
      congr 1
      ring

def tailFactor (b : ℝ) : ℝ := exp (1/2) * weight (1/2) b

theorem tailFactor_pos (b : ℝ) : 0 < tailFactor b :=
  mul_pos (exp_pos _) (weight_pos _ _)

theorem tail_base (hb : 0 < b) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hl : L = log (exp 1 / δ)) :
    δ * L^b ≤ tailFactor b * exp (-L/2) := by
  have ha := absorb (show (0:ℝ) < 1/2 by norm_num) hb hδ hδ' hl
  have hd : δ^(1/2:ℝ) = exp (1/2) * exp (-L/2) := by
    rw [rpow_def_of_pos hδ, ← exp_add, hl, log_div (exp_pos _).ne' hδ.ne', log_exp]
    congr 1
    ring
  calc
    _ = δ^(1/2:ℝ) * (δ^(1/2:ℝ)*L^b) := by
      rw [← mul_assoc, ← rpow_add hδ, show (1/2:ℝ)+1/2=1 by norm_num, rpow_one]
    _ ≤ δ^(1/2:ℝ) * weight (1/2) b :=
      mul_le_mul_of_nonneg_left ha (rpow_pos_of_pos hδ _).le
    _ = _ := by rw [hd, tailFactor]; ring

/-- Loss for replacing a logarithm of h by a power saved when p > 2. -/
def cutoffFactor (p : ℝ) : ℝ := 1 + 1 / (1-2/p)

theorem cutoffFactor_pos (hp : 2 < p) : 0 < cutoffFactor p := by
  have hp0 : 0 < p := by linarith
  have hs : 0 < 1-2/p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  unfold cutoffFactor
  positivity

theorem cutoff_log (hp : 2 < p) (hh : 1 ≤ h) (hL : 1 ≤ L) :
    h^(2/p) * (L + log h) ≤ cutoffFactor p * h * L := by
  have hp0 : 0 < p := by linarith
  have hs : 0 < 1-2/p := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hh1 : h^(2/p) ≤ h := rpow_le_self_of_one_le hh (by linarith)
  have hx : log h ≤ h^(1-2/p) / (1-2/p) := by
    have hx' := log_le_sub_one_of_pos (rpow_pos_of_pos hh0 (1-2/p))
    rw [log_rpow hh0] at hx'
    exact (le_div_iff₀ hs).mpr (by linarith)
  have ht : h^(2/p) * log h ≤ h / (1-2/p) := by
    have hprod := mul_le_mul_of_nonneg_left hx (rpow_pos_of_pos hh0 (2/p)).le
    rwa [← mul_div_assoc, ← rpow_add hh0, add_sub_cancel, rpow_one] at hprod
  have h2 : h/(1-2/p) ≤ h/(1-2/p) * L := le_mul_of_one_le_right (by positivity) hL
  rw [mul_add, cutoffFactor, add_mul, one_mul, add_mul, one_div, inv_mul_eq_div]
  exact add_le_add (mul_le_mul_of_nonneg_right hh1 hL0.le) (ht.trans h2)

/-- Bounding the logarithm in (B) by the logarithms of density and scale. -/
theorem net_log (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : 0 < m)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (hx : 1 ≤ x) (hu : 0 < u) (hu' : m * u^2 ≤ x^2 / δ) :
    log (exp 1 + m * (τ*u / δ^ξ)^2) ≤ (exp 1 + 2 + 2*ξ) * (L + log x) := by
  have hL := log_density hδ hδ' hl
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpow := rpow_pos_of_pos hδ ξ
  have hmd : m * (τ*u / δ^ξ)^2 ≤ x^2 / δ / (δ^ξ)^2 := by
    rw [div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have htu := mul_le_of_le_one_left hu.le hτ'
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htu 2) hm.le).trans hu'
  have hx2 : 1 ≤ x^2 / δ / (δ^ξ)^2 := by
    have hd : 1 ≤ x^2/δ := (one_le_div hδ).mpr (hδ'.trans (one_le_pow₀ hx))
    exact (one_le_div (pow_pos hpow 2)).mpr
      ((pow_le_one₀ hpow.le (rpow_le_one hδ.le hδ' hξ)).trans hd)
  have hlog : log (exp 1 + m * (τ*u / δ^ξ)^2) ≤
      log ((exp 1 + 1) * (x^2 / δ / (δ^ξ)^2)) := by
    apply log_le_log (by positivity)
    rw [add_mul, one_mul]
    exact add_le_add (le_mul_of_one_le_right (exp_pos _).le hx2) hmd
  have h0 := log_le_sub_one_of_pos (show (0:ℝ) < exp 1+1 by positivity)
  rw [log_mul (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_div (by positivity) hδ.ne', log_pow, log_pow, log_rpow hδ] at hlog
  rw [log_div (exp_pos _).ne' hδ.ne', log_exp] at hl
  have hlogx := log_nonneg hx
  push_cast at hlog
  linarith [congrArg ((2*ξ) * ·) hl,
    mul_le_mul_of_nonneg_left hL (exp_pos 1).le,
    mul_nonneg (exp_pos 1).le hlogx, mul_nonneg hξ hlogx]

def gridConstant (τ ξ : ℝ) : ℝ := (exp 1 + 2 + 2*ξ) / τ^2

theorem gridConstant_pos (hτ : 0 < τ) (hξ : 0 ≤ ξ) :
    0 < gridConstant τ ξ := by unfold gridConstant; positivity

/-- A common form for comparing the two net costs. -/
theorem net_bound (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : 0 < m)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (hx : 1 ≤ x) (hu : 0 < u) (hu' : m * u^2 ≤ x^2 / δ) :
    (δ^ξ/(τ*u))^2 * log (exp 1 + m * (τ*u / δ^ξ)^2) ≤
      gridConstant τ ξ * δ^(2*ξ) * (1/u^2) * (L + log x) := by
  have hlog := net_log hξ hτ hτ' hm hδ hδ' hl hx hu hu'
  refine (mul_le_mul_of_nonneg_left hlog (sq_nonneg (δ^ξ/(τ*u)))).trans ?_
  rw [show δ^(2*ξ) = (δ^ξ)^2 by rw [mul_comm (2:ℝ), rpow_mul hδ.le, rpow_two]]
  unfold gridConstant
  exact le_of_eq (by field_simp)

theorem mesh_eq (hn : 0 < n) (hm : 0 < m) (hd : δ = n / m) (x : ℝ) :
    m * (n^(-(1/2:ℝ))*x)^2 = x^2 / δ := by
  rw [mul_pow, ← rpow_two (n^(-(1/2:ℝ))), ← rpow_mul hn.le,
      show -(1/2:ℝ)*2 = -1 by norm_num, rpow_neg_one, hd]
  field_simp

theorem grid_common (hξ : 0 ≤ ξ) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hm : 0 < m) (hn : 0 < n) (hd : δ = n / m) (hδ' : δ ≤ 1)
    (hl : L = log (exp 1 / δ)) (j : ℕ) (hu : u = n^(-(1/2:ℝ))*(1+τ)^j) :
    (δ^ξ/(τ*u))^2 * log (exp 1 + m * (τ*u / δ^ξ)^2) ≤
      gridConstant τ ξ * (δ^(2*ξ)*L) * (1+(j:ℝ)) * (1/u^2) := by
  have hδ : 0 < δ := hd.symm ▸ div_pos hn hm
  have hL := log_density hδ hδ' hl
  have hτ0 : 0 < 1 + τ := by positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hx : 1 ≤ (1+τ)^j := one_le_pow₀ (by linarith)
  have hlog : L + log ((1+τ)^j) ≤ L * (1+(j:ℝ)) := by
    rw [log_pow, mul_add, mul_one, mul_comm L (j:ℝ)]
    have hlτ := log_le_sub_one_of_pos hτ0
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hc := gridConstant_pos hτ hξ
  have hb := net_bound hξ hτ hτ' hm hδ hδ' hl hx hu0
    (by rw [hu]; exact (mesh_eq hn hm hd _).le)
  exact hb.trans ((mul_le_mul_of_nonneg_left hlog (by positivity :
    0 ≤ gridConstant τ ξ * δ^(2*ξ) * (1/u^2))).trans (le_of_eq (by ring)))

theorem grid_first (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : 0 < m) (hn : 0 < n)
    (hd : δ = n / m) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (j : ℕ) (hu : u = n^(-(1/2:ℝ))*(1+τ)^j) :
    (1/(τ*u))^2 * log (exp 1 + m * (τ*u / 1)^2) ≤
      gridConstant τ 0 * (1+(j:ℝ)) * (1/u^2) * L := by
  have hh := grid_common le_rfl hτ hτ' hm hn hd hδ' hl j hu
  rw [mul_zero, rpow_zero, one_mul] at hh
  exact hh.trans (le_of_eq (by ring))

theorem grid_second (hξ : 0 < ξ) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : 0 < m)
    (hn : 0 < n) (hd : δ = n / m) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (j : ℕ) (hu : u = n^(-(1/2:ℝ))*(1+τ)^j) :
    (δ^ξ/(τ*u))^2 * log (exp 1 + m * (τ*u / δ^ξ)^2) ≤
      gridConstant τ ξ * weight (2*ξ) 1 * (1+(j:ℝ)) * (1/u^2) := by
  have hδ : 0 < δ := hd.symm ▸ div_pos hn hm
  have hw := absorb (show 0 < 2*ξ by positivity) (show (0:ℝ) < 1 by norm_num) hδ hδ' hl
  rw [rpow_one] at hw
  have hc := gridConstant_pos hτ hξ.le
  refine (grid_common hξ.le hτ hτ' hm hn hd hδ' hl j hu).trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hw hc.le) (by positivity)) (by positivity)

/-- Both large-coordinate scales at once. The first takes a=ξ=0,
the second takes a=1/r and ξ the power saved by truncating the input. -/
theorem cutoff_common (hξ : 0 ≤ ξ) (ha : 0 ≤ a) (hp : 2 < p)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : 0 < m) (hn : 0 < n)
    (hd : δ = n / m) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (hh : 1 ≤ h) (hnh : n ≤ h^2) (hu : u = h^(-(1/p)) * L^(-a)) :
    (δ^ξ/(τ*u))^2 * log (exp 1 + m * (τ*u / δ^ξ)^2) ≤
      gridConstant τ ξ * (δ^(2*ξ)*L^(2*a)) * cutoffFactor p * h * L := by
  have hδ : 0 < δ := hd.symm ▸ div_pos hn hm
  have hL := log_density hδ hδ' hl
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hp0 : 0 < p := by linarith
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu]
    have h1 := rpow_le_one_of_one_le_of_nonpos hh (show -(1/p) ≤ 0 by simp [hp0.le])
    have h2 := rpow_le_one_of_one_le_of_nonpos hL (neg_nonpos.mpr ha)
    exact (mul_le_mul_of_nonneg_left h2 (rpow_pos_of_pos hh0 _).le).trans (by simpa only [mul_one] using h1)
  have hu' : m * u^2 ≤ h^2 / δ := by
    have heq : m = n / δ := by rw [hd]; field_simp
    exact (mul_le_of_le_one_right hm.le (pow_le_one₀ hu0.le hu1)).trans
      (heq.le.trans (div_le_div_of_nonneg_right hnh hδ.le))
  have hi : 1/u^2 = h^(2/p) * L^(2*a) := by
    rw [hu, mul_pow, ← rpow_two (h^(-(1/p))), ← rpow_two (L^(-a)), ← rpow_mul hh0.le,
      ← rpow_mul hL0.le, show -(1/p)*2 = -(2/p) by ring, show (-a)*2 = -(2*a) by ring,
      rpow_neg hh0.le, rpow_neg hL0.le]
    simp [one_div, mul_comm]
  have hc := gridConstant_pos hτ hξ
  refine (net_bound hξ hτ hτ' hm hδ hδ' hl hh hu0 hu').trans ?_
  rw [hi]
  calc
    _ = gridConstant τ ξ * (δ^(2*ξ)*L^(2*a)) * (h^(2/p) * (L + log h)) := by ring
    _ ≤ gridConstant τ ξ * (δ^(2*ξ)*L^(2*a)) * (cutoffFactor p * h * L) :=
      mul_le_mul_of_nonneg_left (cutoff_log hp hh hL) (by positivity)
    _ = _ := by ring

theorem cutoff_first (hp : 2 < p) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : 0 < m)
    (hn : 0 < n) (hd : δ = n / m) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (hh : 1 ≤ h) (hnh : n ≤ h^2) (hu : u = h^(-(1/p))) :
    (1/(τ*u))^2 * log (exp 1 + m * (τ*u / 1)^2) ≤
      gridConstant τ 0 * cutoffFactor p * h * L := by
  have hh' := cutoff_common le_rfl le_rfl hp hτ hτ' hm hn hd hδ' hl hh hnh
    (show u = h^(-(1/p)) * L^(-(0:ℝ)) by simpa using hu)
  simpa only [mul_zero, rpow_zero, mul_one] using hh'

theorem cutoff_second (hξ : 0 < ξ) (hp : 2 < p) (hr : 0 < r)
    (hτ : 0 < τ) (hτ' : τ ≤ 1) (hm : 0 < m) (hn : 0 < n)
    (hd : δ = n / m) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (hh : 1 ≤ h) (hnh : n ≤ h^2) (hu : u = h^(-(1/p)) * L^(-(1/r))) :
    (δ^ξ/(τ*u))^2 * log (exp 1 + m * (τ*u / δ^ξ)^2) ≤
      gridConstant τ ξ * weight (2*ξ) (2/r) * cutoffFactor p * h * L := by
  have hδ : 0 < δ := hd.symm ▸ div_pos hn hm
  have hL := log_density hδ hδ' hl
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hw := absorb (show 0 < 2*ξ by positivity) (show 0 < 2/r by positivity) hδ hδ' hl
  have hi := cutoff_common hξ.le (by positivity : 0 ≤ 1/r) hp hτ hτ' hm hn hd hδ' hl hh hnh hu
  rw [show 2*(1/r) = 2/r by ring] at hi
  refine hi.trans ?_
  have hc := gridConstant_pos hτ hξ.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hc.le) (cutoffFactor_pos hp).le)
    hh0.le) hL0.le

#print axioms grid_first
#print axioms grid_second
#print axioms cutoff_first
#print axioms cutoff_second
#print axioms grid_base
#print axioms tail_base
end
end DJR.GridCosts
