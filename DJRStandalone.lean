import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Sym.Card
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.Order.Monotone
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
Normalized restriction for bounded orthonormal systems
See DJR.normalized_selection for the statement in Mathlib norms,
DJR.concentration for the upper tail, and DJR.conjecture_4_2 for q < p.
Generated from the modules in Lean/ by assemble.py.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

/- AnalyticCoverTaylor.lean -/
section

/-!
Pointwise smoothness for an even-power greedy potential. An even integer
exponent above the Hölder conjugate suffices on a probability space.
The polynomial expansion below avoids differentiating under the integral.
-/
noncomputable section
open scoped ComplexConjugate
namespace DJR.AnalyticCover

private theorem pow_perturb (n : ℕ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∀ X Y D W y : ℝ,
      0 ≤ X → 0 ≤ Y → 0 ≤ y → y ≤ 1 →
      Y = X + y * D + y^2 * W →
      |D| ≤ A * (1 + X) → |W| ≤ A * (1 + X) →
      Y^n ≤ X^n + y * n * X^(n-1) * D + C * y^2 * (1 + X)^n := by
  induction n with
  | zero =>
    refine ⟨1, by norm_num, ?_⟩
    intros
    simp
    positivity
  | succ n ih =>
    obtain ⟨C,hC,h⟩ := ih
    have Apos : 0 < A := by linarith
    refine ⟨A + n * A * (2*A) + C * (1+2*A), by positivity, ?_⟩
    intro X Y D W y hX hY hy hy' heq hD hW
    have hT : 0 ≤ 1+X := by positivity
    have hDelta : |D + y * W| ≤ 2*A*(1+X) := by
      calc
        _ ≤ |D| + |y * W| := abs_add_le _ _
        _ ≤ A*(1+X)+1*(A*(1+X)) := by
          rw [abs_mul,abs_of_nonneg hy]
          exact add_le_add hD (mul_le_mul hy' hW (abs_nonneg _) zero_le_one)
        _ = _ := by ring
    have hY' : Y ≤ (1+2*A)*(1+X) := by
      have ey : Y = X + y*(D+y*W) := by rw [heq]; ring
      rw [ey]
      linarith [mul_le_mul_of_nonneg_left ((le_abs_self _).trans hDelta) hy,
        mul_le_mul_of_nonneg_right hy' (show 0 ≤ 2*A*(1+X) by positivity)]
    have hX' : X^n ≤ (1+X)^n := pow_le_pow_left₀ hX (by linarith) _
    have wh : X^n * W ≤ A*(1+X)^(n+1) := by
      calc
        _ ≤ X^n * (A*(1+X)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hW) (by positivity)
        _ ≤ (1+X)^n * (A*(1+X)) := mul_le_mul_of_nonneg_right hX' (by positivity)
        _ = _ := by ring
    have dh : (n:ℝ) * X^(n-1) * D * (D+y*W) ≤ n*A*(2*A)*(1+X)^(n+1) := by
      cases n with
      | zero => simp
      | succ k =>
        rw [Nat.succ_sub_one]
        have hpow : X^k ≤ (1+X)^k := pow_le_pow_left₀ hX (by linarith) _
        calc
          _ ≤ |(↑(k+1):ℝ) * X^k * D * (D+y*W)| := le_abs_self _
          _ = (↑(k+1):ℝ) * X^k * |D| * |D+y*W| := by
            rw [abs_mul, abs_mul,abs_of_nonneg (by positivity : 0 ≤ (↑(k+1):ℝ)*X^k)]
          _ ≤ (↑(k+1):ℝ) * (1+X)^k * (A*(1+X)) * (2*A*(1+X)) := by gcongr
          _ = _ := by ring
    have eq : (n:ℝ)*X^(n-1)*X = n*X^n := by
      cases n with
      | zero => simp
      | succ k => rw [Nat.succ_sub_one, pow_succ]; ring
    have rem : C*y^2*(1+X)^n * Y ≤ C * (1+2*A)*y^2*(1+X)^(n+1) := by
      exact (mul_le_mul_of_nonneg_left hY' (by positivity : 0 ≤ C*y^2*(1+X)^n)).trans_eq (by ring)
    rw [pow_succ Y]
    apply (mul_le_mul_of_nonneg_right (h X Y D W y hX hY hy hy' heq hD hW) hY).trans
    rw [add_mul]
    apply (add_le_add le_rfl rem).trans
    have main : (X^n + y * n * X^(n-1) * D)*Y =
        X^(n+1) + y * (n+1:ℕ) * X^n * D +
        y^2 * (X^n*W + n*X^(n-1)*D*(D+y*W)) := by
      rw [heq, Nat.cast_succ]
      linear_combination y * D * eq
    rw [main, Nat.succ_sub_one]
    linarith only [mul_le_mul_of_nonneg_left (add_le_add wh dh) (sq_nonneg y)]


private theorem pow_add_one_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (1 + x)^n ≤ 2^n * (1 + x^n) := by
  rcases le_total x 1 with h|h
  · apply (pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2 by linarith) n).trans
    exact le_mul_of_one_le_right (by positivity) (by simp [pow_nonneg hx])
  · apply (pow_le_pow_left₀ (by positivity) (show 1+x ≤ 2*x by linarith) n).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

def grad (n : ℕ) (g : ℂ) : ℂ :=
  ((2 * n * (‖g‖^2)^(n-1):ℝ):ℂ) * g

def energy (n : ℕ) (g : ℂ) : ℝ := (‖g‖^2)^n

theorem energy_nonneg (n : ℕ) (g : ℂ) : 0 ≤ energy n g := by
  unfold energy
  positivity

/-- Even powers of the complex modulus satisfy a uniform quadratic step bound. -/
theorem taylor (n : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g v : ℂ, ‖v‖ ≤ b → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
    energy n (g + y * v) ≤ energy n g + y * (grad n g * conj v).re +
      C * y^2 * (1 + energy n g) := by
  obtain ⟨C,hC,h⟩ := pow_perturb n (1+b^2) (by nlinarith)
  refine ⟨C * 2^n, by positivity, ?_⟩
  intro g v hv y hy hy'
  have hv2 : ‖v‖^2 ≤ b^2 := by gcongr
  have hbg : ‖g‖^2 + ‖v‖^2 ≤ (1+b^2)*(1+‖g‖^2) := by nlinarith [sq_nonneg (b*‖g‖)]
  have hd : |2 * (g * conj v).re| ≤ (1+b^2)*(1+‖g‖^2) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    have hreal := Complex.abs_re_le_norm (g * conj v)
    rw [Complex.norm_mul,Complex.norm_conj] at hreal
    nlinarith [sq_nonneg (‖g‖-‖v‖)]
  have heq : ‖g + (y:ℂ) * v‖^2 =
      ‖g‖^2 + y * (2 * (g * conj v).re) + y^2 * ‖v‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_add,Complex.normSq_ofReal,
      map_mul,Complex.conj_ofReal]
    rw [show g * ((y:ℂ) * conj v) = (y:ℂ) * (g * conj v) by ring, Complex.re_ofReal_mul]
    ring
  have hw : |‖v‖^2| ≤ (1+b^2)*(1+‖g‖^2) := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  apply (h _ _ _ _ _ (sq_nonneg _) (sq_nonneg _) hy hy' heq hd hw).trans
  unfold energy grad
  rw [mul_assoc (_ : ℂ) g (conj v), Complex.re_ofReal_mul]
  linarith only [mul_le_mul_of_nonneg_left (pow_add_one_le n (sq_nonneg ‖g‖))
    (show 0 ≤ C*y^2 by positivity)]

theorem point_young {s : ℝ} (hs : 1 < s) {n : ℕ} (hn : Real.conjExponent s ≤ (↑(2*n) : ℝ))
    (f g : ℂ) (R : ℝ) (hR : 0 < R) :
    ‖f‖/R * ‖g‖ ≤ ‖f‖^s/R^s + (1 + energy n g) := by
  have hs' := Real.HolderConjugate.conjExponent hs
  have ht := (Real.holderConjugate_iff.mp hs'.symm).1
  apply (Real.young_inequality_of_nonneg (by positivity) (norm_nonneg g) hs').trans
  apply add_le_add
  · rw [Real.div_rpow (norm_nonneg _) hR.le]
    exact div_le_self (by positivity) hs.le
  · apply (div_le_self (by positivity) ht.le).trans
    rcases le_total ‖g‖ 1 with h|h
    · exact (Real.rpow_le_one (norm_nonneg g) h (by linarith)).trans (le_add_of_nonneg_right (energy_nonneg n g))
    · apply (Real.rpow_le_rpow_of_exponent_le h hn).trans
      rw [Real.rpow_natCast,pow_mul]
      exact le_add_of_nonneg_left zero_le_one

end DJR.AnalyticCover
end
end

/- AnalyticCoverEnergy.lean -/
section

/-! The even-power potential on bounded decoder states. -/
noncomputable section
namespace DJR.AnalyticCover
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s b R : ℝ} {n : ℕ} {f g v : Ω → ℂ}

def capped (μ : Measure Ω) : AddSubmonoid (Ω → ℂ) where
  carrier := {g | AEStronglyMeasurable g μ ∧ ∃ M : ℝ, ∀ᵐ x ∂μ, ‖g x‖ ≤ M}
  zero_mem' := ⟨aestronglyMeasurable_const,0,Eventually.of_forall fun _ => by simp⟩
  add_mem' := by
    rintro g h ⟨hg,G,hG⟩ ⟨hh,H,hH⟩
    refine ⟨hg.add hh, G+H, ?_⟩
    filter_upwards [hG,hH] with x hx hy
    exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem cap_smul (hg : g ∈ capped μ) (a : ℂ) :
    (fun x => a * g x) ∈ capped μ := by
  obtain ⟨hm,M,hM⟩ := hg
  refine ⟨aestronglyMeasurable_const.mul hm, ‖a‖ * M, ?_⟩
  filter_upwards [hM] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left hx (norm_nonneg _)

def pair (μ : Measure Ω) (f g : Ω → ℂ) : ℂ := ∫ x, f x * conj (g x) ∂μ
def mass (μ : Measure Ω) (n : ℕ) (g : Ω → ℂ) : ℝ := ∫ x, energy n (g x) ∂μ
def potential (μ : Measure Ω) (n : ℕ) (R : ℝ) (f g : Ω → ℂ) : ℝ :=
  mass μ n g - (pair μ f g).re / (2 * R)

theorem pair_int (hf : Integrable f μ) (hg : g ∈ capped μ) :
    Integrable (fun x => f x * conj (g x)) μ := by
  obtain ⟨hm,M,hM⟩ := hg
  apply hf.mul_bdd (Complex.continuous_conj.comp_aestronglyMeasurable hm) (c := M)
  simpa only [Complex.norm_conj] using hM

theorem pair_smul (μ : Measure Ω) (f g : Ω → ℂ) (a : ℂ) :
    pair μ f (fun x => a * g x) = pair μ f g * conj a := by
  unfold pair
  rw [← integral_mul_const]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by simp only [map_mul]; ring

theorem pair_add (hf : Integrable f μ) (hg : g ∈ capped μ) (hv : v ∈ capped μ) :
    pair μ f (g+v) = pair μ f g + pair μ f v := by
  unfold pair
  simp_rw [Pi.add_apply,map_add,mul_add]
  exact integral_add (pair_int hf hg) (pair_int hf hv)

theorem norm_mass_int (hs : 1 < s) (hf : MemLp f (ENNReal.ofReal s) μ) :
    Integrable (fun x => ‖f x‖^s) μ := by
  have hs' : 0 < s := by linarith
  simpa only [ENNReal.toReal_ofReal hs'.le] using
    hf.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hs').ne' ENNReal.ofReal_ne_top

variable [IsProbabilityMeasure μ]

theorem mass_int (n : ℕ) (hg : g ∈ capped μ) :
    Integrable (fun x => energy n (g x)) μ := by
  obtain ⟨hm,M,hM⟩ := hg
  refine Integrable.of_bound ((hm.norm.pow 2).pow n) ((M^2)^n) ?_
  filter_upwards [hM] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (energy_nonneg _ _)]
  unfold energy
  gcongr

theorem grad_int (n : ℕ) (hg : g ∈ capped μ) :
    Integrable (fun x => grad n (g x)) μ := by
  obtain ⟨hm,M,hM⟩ := hg
  have hc : Continuous (grad n) := by unfold grad; fun_prop
  refine Integrable.of_bound (hc.comp_aestronglyMeasurable hm)
    (2 * n * (M^2)^(n-1) * M) ?_
  filter_upwards [hM] with x hx
  rw [grad, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hM' := (norm_nonneg _).trans hx
  gcongr

theorem mass_nonneg (μ : Measure Ω) (n : ℕ) (g : Ω → ℂ) : 0 ≤ mass μ n g :=
  integral_nonneg fun _ => energy_nonneg _ _

theorem lower (hs : 1 < s) (hn : Real.conjExponent s ≤ (↑(2*n) : ℝ))
    (hR : 0 < R) (hf : MemLp f (ENNReal.ofReal s) μ)
    (hfR : (∫ x, ‖f x‖^s ∂μ) ≤ R^s) (hg : g ∈ capped μ) :
    mass μ n g / 2 - 1 ≤ potential μ n R f g := by
  have hfi := hf.integrable (ENNReal.one_le_ofReal.mpr hs.le)
  have hgi := mass_int n hg
  have hfq := (norm_mass_int hs hf).div_const (R^s)
  have hi := (pair_int hfi hg).norm.div_const R
  have h : (∫ x, ‖f x * conj (g x)‖ / R ∂μ) ≤
      (∫ x, ‖f x‖^s/R^s + (1 + energy n (g x)) ∂μ) := by
    apply integral_mono hi (hfq.add ((integrable_const 1).add hgi))
    intro x
    simp only [norm_mul,Complex.norm_conj]
    rw [show ‖f x‖ * ‖g x‖ / R = ‖f x‖ / R * ‖g x‖ by ring]
    exact point_young hs hn _ _ R hR
  rw [integral_div,integral_add hfq (show Integrable (fun x => 1 + energy n (g x)) μ from (integrable_const 1).add hgi),
    integral_add (integrable_const 1) hgi, integral_div, integral_const] at h
  rw [probReal_univ,one_smul] at h
  have hfsmall := (div_le_one (by positivity : 0 < R^s)).mpr hfR
  have hrea := (Complex.re_le_norm (pair μ f g)).trans
    (norm_integral_le_integral_norm (μ := μ) (fun x => f x * conj (g x)))
  have h1 := div_le_div_of_nonneg_right hrea hR.le
  unfold potential mass
  rw [show (pair μ f g).re / (2 * R) = (pair μ f g).re / R / 2 by ring]
  linarith only [h,hfsmall,h1]

theorem radial (hs : 1 < s) (hb : 0 ≤ b) (hR : 0 < R)
    (hf : MemLp f (ENNReal.ofReal s) μ)
    (hfR : (∫ x, ‖f x‖^s ∂μ) ≤ R^s)
    (hgm : AEStronglyMeasurable g μ) (hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ b) :
    ‖pair μ f g‖ ≤ b * (2 * R) := by
  have hfi := hf.integrable (ENNReal.one_le_ofReal.mpr hs.le)
  have hfq := (norm_mass_int hs hf).div_const (R^s)
  have h : (∫ x, ‖f x‖ / R ∂μ) ≤ ∫ x, ‖f x‖^s/R^s + 1 ∂μ := by
    apply integral_mono (hfi.norm.div_const R) (hfq.add (integrable_const 1))
    intro x
    change ‖f x‖ / R ≤ ‖f x‖ ^ s / R ^ s + 1
    rw [←Real.div_rpow (norm_nonneg _) hR.le]
    rcases le_total (‖f x‖/R) 1 with h|h
    · exact h.trans (le_add_of_nonneg_left (by positivity))
    · exact (Real.self_le_rpow_of_one_le h hs.le).trans (le_add_of_nonneg_right zero_le_one)
  rw [integral_div,integral_add hfq (integrable_const 1),integral_div,integral_const,
    probReal_univ,one_smul] at h
  have hfsmall := (div_le_one (by positivity : 0 < R^s)).mpr hfR
  have h2 : (∫ x, ‖f x‖ ∂μ) ≤ 2 * R := (div_le_iff₀ hR).mp (by linarith)
  apply (norm_integral_le_integral_norm (μ := μ) (fun x => f x * conj (g x))).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left h2 hb)
  rw [←integral_const_mul]
  apply integral_mono_ae (pair_int hfi ⟨hgm,b,hgb⟩).norm (hfi.norm.const_mul b)
  filter_upwards [hgb] with x hx
  rw [norm_mul,Complex.norm_conj,mul_comm]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

end DJR.AnalyticCover
end
end

/- GreedyNet.lean -/
section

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

end DJR.Greedy
end
end

/- ComplexEntropy.lean -/
section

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
end

/- MultiGreedy.lean -/
section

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

end
end DJR.Greedy
end

/- QuantitativeCover.lean -/
section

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

end
end DJR.Greedy
end

/- EntropyBound.lean -/
section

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

end
end DJR.Greedy
end

/- AnalyticCoverStep.lean -/
section

/-! Integration of the polynomial majorant and four complex update directions. -/
noncomputable section
namespace DJR.AnalyticCover
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {s b R C : ℝ} {n : ℕ} {f g v : Ω → ℂ}

def Smooth (n : ℕ) (b C : ℝ) : Prop :=
  ∀ g v : ℂ, ‖v‖ ≤ b → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
    energy n (g + y * v) ≤ energy n g + y * (grad n g * conj v).re +
      C * y^2 * (1 + energy n g)

def dir (j : Fin 4) : ℂ :=
  if j.val = 0 then 1 else if j.val = 1 then -1 else
  if j.val = 2 then Complex.I else -Complex.I

theorem dir_norm (j : Fin 4) : ‖dir j‖ = 1 := by fin_cases j <;> simp [dir]

theorem dir_slope (j : Fin 4) (z : ℂ) :
    Greedy.slope z j = -(z * conj (dir j)).re := by
  fin_cases j <;> simp [dir, Greedy.slope, Complex.mul_re]

theorem variation (j : Fin 4) (a z : ℂ) {R : ℝ} (hR : 0 < R) :
    (a * conj (dir j)).re - (z * conj (dir j)).re / (2 * R) =
    Greedy.slope (z - ((2 * R:ℝ):ℂ) * a) j / (2 * R) := by
  rw [dir_slope,sub_mul,Complex.sub_re,mul_assoc ((2 * R:ℝ):ℂ),Complex.re_ofReal_mul]
  field_simp
  ring

variable [IsProbabilityMeasure μ]

theorem mass_step (hn : Smooth n b C) (hg : g ∈ capped μ)
    (hvm : AEStronglyMeasurable v μ) (hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ b)
    {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    mass μ n (g + fun x => (y:ℂ) * v x) ≤
      mass μ n g + y * (pair μ (fun x => grad n (g x)) v).re +
        C * y^2 * (1 + mass μ n g) := by
  have hv : v ∈ capped μ := ⟨hvm,b,hvb⟩
  have hg' := (capped μ).add_mem hg (cap_smul hv y)
  have hpair := pair_int (grad_int n hg) hv
  have hlinear : Integrable (fun x => (grad n (g x) * conj (v x)).re) μ := hpair.re
  have hlin : Integrable (fun x => energy n (g x) + y * (grad n (g x) * conj (v x)).re) μ :=
    (mass_int n hg).add (hlinear.const_mul y)
  have htail : Integrable (fun x => 1 + energy n (g x)) μ :=
    (integrable_const 1).add (mass_int n hg)
  have h : mass μ n (g + fun x => (y:ℂ) * v x) ≤
      ∫ x, energy n (g x) + y * (grad n (g x) * conj (v x)).re +
        C * y^2 * (1 + energy n (g x)) ∂μ := by
    apply integral_mono_ae (mass_int n hg') (hlin.add (htail.const_mul (C*y^2)))
    filter_upwards [hvb] with x hx
    exact hn (g x) (v x) hx y hy hy'
  have hre : (∫ x, (grad n (g x) * conj (v x)).re ∂μ) =
      (pair μ (fun x => grad n (g x)) v).re := integral_re hpair
  rw [integral_add hlin (htail.const_mul (C*y^2)), integral_add (mass_int n hg) (hlinear.const_mul y),
    integral_const_mul, integral_const_mul, hre, integral_add (integrable_const 1) (mass_int n hg),
    integral_const,probReal_univ,one_smul] at h
  exact h

theorem signed_step (hs : 1 < s) (hN : Real.conjExponent s ≤ (↑(2*n) : ℝ))
    (hR : 0 < R) (hf : MemLp f (ENNReal.ofReal s) μ)
    (hfR : (∫ x, ‖f x‖^s ∂μ) ≤ R^s) (hg : g ∈ capped μ)
    (hn : Smooth n b C) (hC : 0 < C) (hpg : potential μ n R f g ≤ 0)
    (hvm : AEStronglyMeasurable v μ) (hvb : ∀ᵐ x ∂μ, ‖v x‖ ≤ b)
    (j : Fin 4) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    potential μ n R f (g + fun x => (y:ℂ) * (dir j * v x)) ≤
      potential μ n R f g +
        y * (Greedy.slope (pair μ f v - ((2 * R:ℝ):ℂ) *
          pair μ (fun x => grad n (g x)) v) j / (2 * R)) + (3 * C) * y^2 := by
  have hv : v ∈ capped μ := ⟨hvm,b,hvb⟩
  have hvs := cap_smul hv (dir j)
  have hvb' : ∀ᵐ x ∂μ, ‖dir j * v x‖ ≤ b := by simpa only [norm_mul,dir_norm,one_mul] using hvb
  have hm := mass_step hn hg (show AEStronglyMeasurable (fun x => dir j * v x) μ from hvs.1)
    hvb' hy hy'
  rw [pair_smul] at hm
  have hm₂ : mass μ n g ≤ 2 := by linarith only [lower hs hN hR hf hfR hg,hpg]
  have hp := mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ C*y^2 by positivity)
  rw [←variation j _ _ hR]
  unfold potential
  rw [pair_add (hf.integrable (ENNReal.one_le_ofReal.mpr hs.le)) hg (cap_smul hvs y),
    pair_smul,pair_smul,Complex.conj_ofReal,Complex.add_re,
    mul_comm (_ * conj (dir j)) (y:ℂ),Complex.re_ofReal_mul,add_div,mul_div_assoc y]
  linarith only [hm,hp]

end DJR.AnalyticCover
end
end

/- AnalyticCover.lean -/
section

/-! Intrinsic entropy estimate (B), proved for the actual L^s ball.

Pick an even integer N = 2n ≥ s/(s−1). The decoder states are bounded
measurable functions (up to null sets). Their energy is the integral of
the N-th power of the norm. Pointwise Young controls the initial radius,
bounds the potential from below and bounds the energy of every active state.
A polynomial expansion supplies the second-order estimate uniformly.
-/
noncomputable section
namespace DJR.AnalyticCover
open MeasureTheory Filter
open scoped ENNReal ComplexConjugate
universe v

private theorem coeffs {b C : ℝ} (hb : 1 ≤ b) (hC : 0 < C) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 2*b*ρ ≤ 1 ∧ (3*C)*ρ ≤ 1/8 := by
  have hb' : 0 < b := by linarith
  have ht : 0 < 1+2*b+24*C := by positivity
  refine ⟨1/(1+2*b+24*C),by positivity,?_,?_,?_⟩
  · exact (div_le_one ht).mpr (by linarith)
  · rw [←mul_div_assoc,mul_one]
    exact (div_le_one ht).mpr (by linarith)
  · rw [←mul_div_assoc,mul_one]
    exact (div_le_iff₀ ht).mpr (by linarith)

private theorem simplify_entropy {m : ℕ} {u R ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hR : 0 < R) (hu : 0 < u) :
    let K := 8/ρ * (2 * R/u)^2
    K * (1 + Real.log (1 + 4*(m:ℝ)/K)) ≤
    64/ρ * (R/u)^2 * Real.log (Real.exp 1 + (m:ℝ)*(u/R)^2) := by
  intro K
  have hK : 0 < K := by dsimp [K]; positivity
  have he : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hge : 1 ≤ Real.log (Real.exp 1 + (m:ℝ)*(u/R)^2) := by
    simpa using (Real.log_le_log (Real.exp_pos 1)
      (show Real.exp 1 ≤ Real.exp 1 + (m:ℝ)*(u/R)^2 from le_add_of_nonneg_right (by positivity)))
  have hscale : 4*(m:ℝ)/K ≤ m*(u/R)^2 := by
    rw [show 4*(m:ℝ)/K = ρ/8 * (m*(u/R)^2) by unfold K; field_simp; ring]
    exact mul_le_of_le_one_left (by positivity) (by linarith)
  have hl := Real.log_le_log (by positivity) (add_le_add he hscale)
  apply (mul_le_mul_of_nonneg_left (add_le_add hge hl) hK.le).trans_eq
  unfold K
  ring

/-- Intrinsic net on any nonempty family with the prescribed moment bound.
The constant is chosen before the probability space and family. -/
theorem cover {s b : ℝ} (hs : 1 < s) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ,
      (∀ i, AEStronglyMeasurable (φ i) μ) → (∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) →
      ∀ Z : Set (Ω → ℂ), Z.Nonempty → ∀ {u R : ℝ}, 0 < u → 0 < R →
      (∀ f ∈ Z, MemLp f (ENNReal.ofReal s) μ ∧ (∫ x, ‖f x‖^s ∂μ) ≤ R^s) →
      ∃ T : Finset (Fin m → ℂ), T.Nonempty ∧
        (↑T : Set (Fin m → ℂ)) ⊆ (fun (f : Ω → ℂ) i => ∫ x, f x * star (φ i x) ∂μ) '' Z ∧
        Real.log T.card ≤ C * (R/u)^2 * Real.log (Real.exp 1 + (m:ℝ)*(u/R)^2) ∧
        ∀ f ∈ Z, ∃ w ∈ T, dist (fun i => ∫ x, f x * star (φ i x) ∂μ) w ≤ u := by
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.conjExponent s)
  have ht := (Real.holderConjugate_iff.mp (Real.HolderConjugate.conjExponent hs).symm).1
  have hn' : Real.conjExponent s ≤ (↑(2*n) : ℝ) := by push_cast; linarith
  have hn0 : n ≠ 0 := by intro h; rw [h,Nat.cast_zero] at hn; linarith
  obtain ⟨C,hC,hstep⟩ := taylor n b
  obtain ⟨ρ,hρ,hρ',hbρ,hCρ⟩ := coeffs hb hC
  refine ⟨64/ρ,by positivity,?_⟩
  intro Ω _ μ _ m hm φ hφ hφb Z hZ u R hu hR hball
  let z := fun (f : Ω → ℂ) i => pair μ f (φ i)
  let decode := fun (g : ↥(capped μ)) i =>
    ((2*R:ℝ):ℂ) * pair μ (fun x => grad n (g.val x)) (φ i)
  let P := fun (f : Ω → ℂ) (g : ↥(capped μ)) => potential μ n R f g.val
  let step := fun (y : ℝ) (a : Fin m × Fin 4) =>
    (⟨_,cap_smul (cap_smul (show φ a.1 ∈ capped μ from ⟨hφ _,b,hφb _⟩) (dir a.2)) y⟩ : ↥(capped μ))
  have hrad : ∀ f ∈ Z, dist (z f) (decode 0) ≤ b * (2*R) := by
    intro f hf
    have hd : decode 0 = 0 := by ext i; simp [decode,pair,grad]
    rw [hd,dist_zero_right]
    have hb0 : 0 ≤ b := by linarith
    apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ b*(2*R))).mpr
    exact fun i => radial hs hb0 hR (hball f hf).1 (hball f hf).2 (hφ i) (hφb i)
  have hstart : ∀ f ∈ Z, P f 0 ≤ 0 := by
    intro f _
    simp [P,potential,mass,energy,pair,hn0]
  have hlow : ∀ f ∈ Z, ∀ g, -1 ≤ P f g := by
    intro f hf g
    have low := lower hs hn' hR (hball f hf).1 (hball f hf).2 g.property
    exact le_trans (by linarith [mass_nonneg μ n g.val]) low
  obtain ⟨T,hT,hsub,_,hent,_,hcov⟩ := Greedy.joint_entropy hm Z hZ z step decode P
    hu (by positivity : 0 < 2*R) hρ hbρ hCρ hrad hstart hlow
    (fun f hf g hg a _ hy hy' =>
      signed_step hs hn' hR (hball f hf).1 (hball f hf).2 g.property hstep hC hg
        (hφ a.1) (hφb a.1) a.2 hy hy')
  exact ⟨T,hT,hsub,hent.trans (simplify_entropy hρ hρ' hR hu),hcov⟩

end DJR.AnalyticCover
end
end

/- Levels.lean -/
section

/-! The deterministic multiscale argument in Section 5. The entries aᵢ are
already raised to the power r. Write R = 2^r, v = u₀^r and bᵢ = 4^r aᵢ.
The lemma allows any nonnegative b, and constants independent of the level. -/
open Finset
namespace DJR
noncomputable section

def layers (v R t : ℝ) (K : ℕ) : ℝ :=
  ∑ j ∈ range K, if v * R^j < t then v * R^j else 0

theorem layers_nonneg {v R : ℝ} (hv : 0 ≤ v) (hR : 0 ≤ R) (t : ℝ) (K : ℕ) :
    0 ≤ layers v R t K := by
  unfold layers
  apply sum_nonneg
  intro j _
  split <;> positivity

theorem layers_total {v R : ℝ} (hv : 0 ≤ v) (hR : 1 < R) (t : ℝ) (K : ℕ) :
    (R-1) * layers v R t K ≤ v * (R^K - 1) := by
  have hR' : 0 ≤ R := by linarith
  have h : layers v R t K ≤ ∑ j ∈ range K, v * R^j := by
    apply sum_le_sum
    intro j _
    split <;> first | exact le_rfl | positivity
  apply (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hR.le)).trans
  rw [← Finset.mul_sum, mul_left_comm, mul_geom_sum]

theorem layers_charge {v R t : ℝ} (hv : 0 ≤ v) (hR : 1 < R) (ht : 0 ≤ t) (K : ℕ) :
    layers v R t K ≤ R/(R-1) * t := by
  have hr : 0 < R := by linarith
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (sub_pos.mpr hR)).mpr
  rw [mul_comm]
  induction K with
  | zero => simpa [layers] using mul_nonneg hr.le ht
  | succ K ih =>
    by_cases he : v * R^K < t
    · have hu := layers_total hv hR t (K+1)
      rw [pow_succ] at hu
      nlinarith [mul_le_mul_of_nonneg_left he.le hr.le]
    · unfold layers at *
      rw [sum_range_succ, ite_eq_right he, add_zero]
      exact ih

theorem layers_capture {v R : ℝ} (hv : 0 ≤ v) (hR : 1 < R) (t : ℝ) (K : ℕ) :
    t ≤ v + R * layers v R t K + (if v * R^K < t then t else 0) := by
  have hr : 0 < R := by linarith
  have ht (j : ℕ) : t ≤ v * R^j → t ≤ v + R * layers v R t j := by
    induction j with
    | zero => simp [layers]
    | succ j ih =>
      intro h
      unfold layers
      rw [sum_range_succ]
      by_cases he : v * R^j < t
      · rw [ite_eq_left he]
        rw [pow_succ] at h
        have hh := mul_nonneg hr.le (layers_nonneg hv hr.le t j)
        unfold layers at hh
        linarith
      · rw [ite_eq_right he, add_zero]
        exact ih (le_of_not_gt he)
  split
  · exact le_add_of_nonneg_left (add_nonneg hv (mul_nonneg hr.le (layers_nonneg hv hr.le t K)))
  · rename_i h
    rw [add_zero]
    exact ht K (le_of_not_gt h)

variable {ι : Type*}

def hits (S : Finset ι) (a : ι → ℝ) (u : ℝ) : ℝ :=
  ((S.filter fun i => u < a i).card : ℝ)

theorem layer_swap (S : Finset ι) (a : ι → ℝ) (v R : ℝ) (K : ℕ) :
    ∑ i ∈ S, layers v R (a i) K =
      ∑ j ∈ range K, v * R^j * hits S a (v * R^j) := by
  unfold layers hits
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

theorem inverse_square_sum {R : ℝ} (hR : 1 < R) (hR4 : R < 4) (K : ℕ) :
    (∑ j ∈ range K, (R / 4)^j) ≤ 1/(1-R/4) := by
  have hr : 0 ≤ R/4 := by linarith
  apply (le_div_iff₀ (by linarith : 0 < 1-R/4)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hr K)

theorem constant_sum {R : ℝ} (hR : 1 < R) (K : ℕ) :
    (∑ j ∈ range K, R^j) ≤ R^K / (R-1) := by
  apply (le_div_iff₀ (sub_pos.mpr hR)).mpr
  rw [geom_sum_mul]
  exact sub_le_self _ zero_le_one

/-- Transfer from a center w at threshold u/2 to a coordinate vector a at u.
The closeness condition is on magnitudes, hence also follows from complex
sup-norm distance at most u/4 by the reverse triangle inequality. -/
theorem center_transfer (J U : Finset ι) (a w : ι → ℝ) {u α B : ℝ}
    (hα : 0 ≤ α) (hdist : ∀ i, |a i - w i| ≤ u/4)
    (h : hits J w (u/2) ≤ α * hits U w (u/2) + B) :
    hits J a u ≤ α * hits U a (u/4) + B := by
  have left : hits J a u ≤ hits J w (u/2) := by
    unfold hits
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hJ, hv⟩ := mem_filter.mp hi
    have hi' := (abs_le.mp (hdist i)).2
    exact mem_filter.mpr ⟨hJ,by linarith [abs_nonneg (a i - w i), hdist i]⟩
  have right : hits U w (u/2) ≤ hits U a (u/4) := by
    unfold hits
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hU, hv⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hU,by linarith [(abs_le.mp (hdist i)).1]⟩
  exact (left.trans h).trans (add_le_add (mul_le_mul_of_nonneg_left right hα) le_rfl)
  
/-- Deterministic layer summation from (11) or (12). No factor in the bound
counts the number of levels K. The last term uses the threshold v R^K. -/
theorem sum_levels (J U : Finset ι) (a b : ι → ℝ) (K : ℕ) {v R α β γ : ℝ}
    (hv : 0 ≤ v) (hR : 1 < R) (hR4 : R < 4)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hb : ∀ i ∈ U, 0 ≤ b i)
    (level : ∀ j ∈ range K, hits J a (v * R^j) ≤
      α * hits U b (v * R^j) + β / 4^j + γ) :
    ∑ i ∈ J, a i ≤ J.card * v +
      R * (α * (R / (R-1) * ∑ i ∈ U, b i) +
        v * β * (1 / (1-R/4)) + v * γ * (R^K / (R-1))) +
      ∑ i ∈ J with v * R^K < a i, a i := by
  have hr : 0 < R := by linarith
  have hs : ∑ i ∈ U, layers v R (b i) K ≤ R / (R-1) * ∑ i ∈ U, b i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => layers_charge hv hR (hb i hi) K
  have ht : ∑ i ∈ J, layers v R (a i) K ≤
      α * (R / (R-1) * ∑ i ∈ U, b i) +
        v * β * (1 / (1-R/4)) + v * γ * (R^K / (R-1)) := by
    calc
      _ = ∑ j ∈ range K, v * R^j * hits J a (v * R^j) := layer_swap J a v R K
      _ ≤ ∑ j ∈ range K, (α * (v * R^j * hits U b (v * R^j)) +
           v * β * (R/4)^j + v * γ * R^j) := by
        refine sum_le_sum fun j hj => ?_
        apply (mul_le_mul_of_nonneg_left (level j hj) (by positivity : 0 ≤ v * R^j)).trans
        rw [div_pow]
        exact le_of_eq (by ring)
      _ = α * (∑ i ∈ U, layers v R (b i) K) +
          v * β * (∑ j ∈ range K, (R/4)^j) + v * γ * (∑ j ∈ range K, R^j) := by
        rw [sum_add_distrib, sum_add_distrib, layer_swap U b v R K,
          mul_sum, mul_sum, mul_sum]
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_left hs hα)
        (mul_le_mul_of_nonneg_left (inverse_square_sum hR hR4 K) (mul_nonneg hv hβ)))
        (mul_le_mul_of_nonneg_left (constant_sum hR K) (mul_nonneg hv hγ))
  have hw := sum_le_sum (s := J) (fun i _ => layers_capture hv hR (a i) K)
  rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_filter] at hw
  exact hw.trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht hr.le)) le_rfl)

end
end DJR
end

/- Scaling.lean -/
section

/-! Real powers used in the dyadic reparametrization and at the cutoff. -/
namespace DJR
noncomputable section

theorem ratio_range {r : ℝ} (hr : 0 < r) (hr' : r < 2) :
    1 < (2:ℝ)^r ∧ (2:ℝ)^r < 4 := by
  constructor
  · exact Real.one_lt_rpow (by norm_num) hr
  · have h := Real.rpow_lt_rpow_of_exponent_lt (show (1:ℝ) < 2 by norm_num) hr'
    norm_num at h
    exact h

theorem level_power {u : ℝ} (hu : 0 ≤ u) (r : ℝ) (j : ℕ) :
    (u * 2^j)^r = u^r * ((2:ℝ)^r)^j := by
  rw [Real.mul_rpow hu (by positivity), ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm (j:ℝ), Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]

/-- Exact cancellation of the logarithm in (13) with ℓ = log m. -/
theorem cutoff_cancel {h ℓ r p : ℝ} (hh : 0 < h) (hl : 0 < ℓ)
    (hr : 0 < r) :
    h * ℓ * (h ^ (-(1/p)) * ℓ ^ (-(1/r)))^r = h ^ (1-r/p) := by
  rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hh.le, ← Real.rpow_mul hl.le,
      show -(1/p)*r = -(r/p) by ring,
      show -(1/r)*r = -1 by field_simp,
      Real.rpow_neg_one, Real.rpow_sub hh, Real.rpow_one, Real.rpow_neg hh.le]
  field_simp

/-- First and last scales in (13), for r = p/(p-1). -/
theorem small_scale {p h n : ℝ} (hp : 2 < p) (hh : 0 < h) (hn : 0 < n)
    (hn2 : n ≤ h^2) :
    n * (n ^ (-(1/2:ℝ))) ^ (p/(p-1)) ≤ h ^ (1-(p/(p-1))/p) := by
  have hp' : 0 < p-1 := by linarith
  have hp0 : 0 < p := by linarith
  have hexp : 0 ≤ 1 - p/(p-1)/2 := by
    have ha : p/(p-1) ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
    linarith
  calc
    _ = n ^ (1-p/(p-1)/2) := by
      rw [← Real.rpow_mul hn.le, show -(1 / 2 : ℝ) * (p/(p-1)) = -(p/(p-1)/2) by ring,
          sub_eq_add_neg (1:ℝ), Real.rpow_add hn, Real.rpow_one]
    _ ≤ (h^2) ^ (1-p/(p-1)/2) := Real.rpow_le_rpow hn.le hn2 hexp
    _ = _ := by
      rw [← Real.rpow_natCast_mul hh.le]
      congr 1
      push_cast
      field_simp
      ring

end
end DJR
end

/- NoLog.lean -/
section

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

end
end DJR
end

/- WeightedBands.lean -/
section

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

end
end DJR
end

/- DJRProblem.lean -/
section

/-! Integral formulation. A least nonnegative admissible constant is exactly
the normalized restriction constant. Subsystems are normalized by their own size. -/
namespace DJR
open MeasureTheory Finset
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

def Bound (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (J : Finset (Fin m)) (p K : ℝ) : Prop :=
  ∀ a : Fin m → ℂ, (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ≤
    (K * (J.card : ℝ)^(1/2-1/p))^p * (∑ i ∈ J, ‖a i‖ ^ p)

def IsKStar (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (J : Finset (Fin m)) (p K : ℝ) : Prop :=
  IsLeast {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k} K

structure System (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (b : ℝ) : Prop where
  measurable : ∀ i, AEStronglyMeasurable (φ i) μ
  bounded : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b
  ortho : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0

/-- Probability of exceptions at most a given real number, on the uniform n-subsets. -/
def Mostly (m n : ℕ) (α : ℝ) (P : Finset (Fin m) → Prop) : Prop :=
  ∃ E : Finset (Finset (Fin m)), E ⊆ (univ : Finset (Fin m)).powersetCard n ∧
    (E.card : ℝ) / (m.choose n : ℝ) ≤ α ∧
    ∀ J ∈ (univ : Finset (Fin m)).powersetCard n, J ∉ E → P J

def rate (m n : ℕ) (h c : ℝ) : ℝ :=
  Real.exp (-c * h * Real.log (Real.exp 1 / ((n:ℝ) / m)))

/-- The upper tail (A), with an admissible population bound K. -/
def Upper (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (p ε C c : ℝ) : Prop :=
  ∀ (K : ℝ), 0 ≤ K → Bound μ φ univ p K →
  ∀ n : ℕ, 1 ≤ n → n ≤ m → ∀ h : ℝ, Real.sqrt n ≤ h → h ≤ n →
    Mostly m n (rate m n h c) fun J =>
      Bound μ φ J p ((1+ε)*Real.sqrt ((n:ℝ)/m)*K + C*(h/Real.sqrt n)^(1-2/p))

def targetSize (m : ℕ) (q p K : ℝ) : ℝ := ((m:ℝ)/K^2)^(q/p)

end
end DJR
end

/- ClassBounds.lean -/
section

namespace DJR
open Finset Real
noncomputable section
abbrev Coords (m : ℕ) := Fin m → ℂ
def netBound {m : ℕ} (Z : Set (Coords m)) (C R : ℝ) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ T : Finset (Coords m), T.Nonempty ∧
    (↑T : Set (Coords m)) ⊆ Z ∧
    log T.card ≤ C*(R/u)^2 * log (exp 1 + (m:ℝ) * (u/R)^2) ∧
    ∀ z ∈ Z, ∃ y ∈ T, dist z y ≤ u

def portion {m : ℕ} (z : Coords m) (J : Finset (Fin m)) (r : ℝ) : ℝ :=
  ∑ i ∈ J, ‖z i‖ ^ r

def smallSets {m : ℕ} (Z : Set (Coords m)) (b p r : ℝ) : Prop :=
  ∀ z ∈ Z, ∀ S : Finset (Fin m), portion z S r ≤ b^r * (S.card:ℝ)^(1-r/p)

def bandsHold {m : ℕ} (Z : Set (Coords m)) (n : ℕ) (τ α ℓ A p r h : ℝ)
    (J : Finset (Fin m)) : Prop :=
  ∀ z ∈ Z, ∀ j : ℕ, bandScale n τ j < bandCut p r h ℓ →
    hits J (fun i => ‖z i‖) (bandScale n τ j) ≤
      α * hits univ (fun i => ‖z i‖) ((1-2*τ)*bandScale n τ j) +
      A*((1+(j:ℝ))/(bandScale n τ j)^2+h*ℓ)

def tailHolds {m : ℕ} (Z : Set (Coords m)) (ℓ A b p r h : ℝ) (J : Finset (Fin m)) : Prop :=
  ∀ z ∈ Z, (∑ i ∈ J with bandCut p r h ℓ < ‖z i‖, ‖z i‖^r) ≤
    (b^r * A^(1-r/p))*h^(1-r/p)

end
end DJR
end

/- AnalyticCoverNet.lean -/
section

/-! Coordinate and function-class interfaces for (B). -/
noncomputable section
namespace DJR.AnalyticCover
open MeasureTheory
open scoped ENNReal
universe v

theorem net {s b : ℝ} (hs : 1 < s) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ}, 1 ≤ m →
      System μ φ b → ∀ {Z : Set (Ω → ℂ)}, Z.Nonempty → ∀ {R : ℝ}, 0 < R →
      (∀ f ∈ Z, MemLp f (ENNReal.ofReal s) μ ∧ (∫ x, ‖f x‖^s ∂μ) ≤ R^s) →
      netBound ((fun (f : Ω → ℂ) i => ∫ x, f x * star (φ i x) ∂μ) '' Z) C R := by
  obtain ⟨C,hC,h⟩ := cover.{v} hs hb
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ m φ hm sys Z hZ R hR hball u hu
  obtain ⟨T,hT,hsub,hlog,hcov⟩ := h μ hm φ sys.measurable sys.bounded Z hZ hu hR hball
  refine ⟨T,hT,hsub,hlog,?_⟩
  rintro z ⟨f,hf,rfl⟩
  exact hcov f hf

theorem netSet {s b : ℝ} (hs : 1 < s) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
      [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ}, 1 ≤ m →
      System μ φ b → ∀ {Z : Set (Coords m)}, Z.Nonempty → ∀ {R : ℝ}, 0 < R →
      (∀ z ∈ Z, ∃ f : Ω → ℂ, MemLp f (ENNReal.ofReal s) μ ∧
        (∫ x, ‖f x‖^s ∂μ) ≤ R^s ∧ z = (fun i => ∫ x, f x * star (φ i x) ∂μ)) →
      netBound Z C R := by
  obtain ⟨C,hC,h⟩ := net.{v} hs hb
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ m φ hm sys Z hZ R hR hball
  let z := fun (f : Ω → ℂ) i => ∫ x, f x * star (φ i x) ∂μ
  let W := {f : Ω → ℂ | MemLp f (ENNReal.ofReal s) μ ∧ (∫ x, ‖f x‖^s ∂μ) ≤ R^s ∧ z f ∈ Z}
  have eq : z '' W = Z := by
    apply Set.Subset.antisymm
    · rintro x ⟨f,hf,rfl⟩
      exact hf.2.2
    · intro x hx
      obtain ⟨f,hf,hfR,e⟩ := hball x hx
      rw [e] at hx
      exact ⟨f,⟨hf,hfR,hx⟩,e.symm⟩
  have hw : W.Nonempty := (Set.image_nonempty.mp (eq.symm ▸ hZ))
  rw [←eq]
  exact h hm sys hw hR (fun _ hf => ⟨hf.1,hf.2.1⟩)

end DJR.AnalyticCover
end
end

/- DJRDualBase.lean -/
section

/-! Duality on a finite set and on a probability space, with explicit norming vectors. -/
noncomputable section
namespace DJR.Dual
open MeasureTheory Filter
open scoped ENNReal

variable {p q r s C b : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {φ : Fin m → Ω → ℂ}

def witness (p : ℝ) (z : ℂ) : ℂ := (↑(‖z‖ ^ (p - 2)) : ℂ) * z

theorem witness_norm {z : ℂ} (hpr : p.HolderConjugate r) :
    ‖witness p z‖ ^ r = ‖z‖ ^ p := by
  by_cases hz : z = 0
  · simp [hz, witness, Real.zero_rpow hpr.ne_zero, Real.zero_rpow hpr.symm.ne_zero]
  have hz' := norm_pos_iff.mpr hz
  have h : ‖witness p z‖ = ‖z‖ ^ (p-1) := by
    rw [witness, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hz' _), show p-1=p-2+1 by ring, Real.rpow_add hz',
      Real.rpow_one]
  rw [h, ← Real.rpow_mul hz'.le, hpr.sub_one_mul_conj]

theorem witness_pair (hp : 0 < p) (z : ℂ) :
    witness p z * star z = (↑(‖z‖ ^ p) : ℂ) := by
  by_cases hz : z = 0
  · simp [hz, witness, Real.zero_rpow hp.ne']
  have hs : z * star z = (↑(‖z‖^2) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [witness, mul_assoc, hs, ← Complex.ofReal_mul, ← Real.rpow_two,
    ← Real.rpow_add (norm_pos_iff.mpr hz), sub_add_cancel]

theorem pair_witness (hp : 0 < p) (z : ℂ) :
    z * star (witness p z) = (↑(‖z‖ ^ p) : ℂ) := by
  simpa [star_mul, Complex.star_def] using congrArg star (witness_pair hp z)

theorem mul_root (hpr : p.HolderConjugate r) (x : ℝ) (hx : 0 < x) :
    x ^ (1 / p) * x ^ (1 / r) = x := by
  rw [one_div, one_div, ← Real.rpow_add hx, hpr.inv_add_inv_eq_one, Real.rpow_one]

theorem root_le (hpr : p.HolderConjugate r) (hC : 0 ≤ C)
    {x : ℝ} (hx : 0 ≤ x) (h : x ≤ C * x ^ (1 / r)) :
    x ^ (1 / p) ≤ C := by
  rcases hx.eq_or_lt with he|hp
  · rwa [← he, Real.zero_rpow (one_div_ne_zero hpr.ne_zero)]
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hp (1 / r))
  rwa [mul_root hpr x hp]

theorem lp_mass_integrable {g : Ω → ℂ} (hp : 0 < p)
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    Integrable (fun x => ‖g x‖ ^ p) μ := by
  simpa only [ENNReal.toReal_ofReal hp.le] using
    hg.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top

theorem lp_of_integrable {g : Ω → ℂ} (hp : 0 < p)
    (hm : AEStronglyMeasurable g μ) (hg : Integrable (fun x => ‖g x‖ ^ p) μ) :
    MemLp g (ENNReal.ofReal p) μ := by
  apply (integrable_norm_rpow_iff hm (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
  simpa only [ENNReal.toReal_ofReal hp.le] using hg

theorem witness_memLp (hpr : p.HolderConjugate r) {g : Ω → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) μ) :
    MemLp (fun x => witness p (g x)) (ENNReal.ofReal r) μ := by
  apply lp_of_integrable hpr.symm.pos
  · have h1 : AEStronglyMeasurable (fun x => ‖g x‖ ^ (p - 2)) μ :=
      (hg.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h1).mul hg.aestronglyMeasurable
  · simp_rw [witness_norm hpr]
    exact lp_mass_integrable hpr.pos hg

theorem integral_witness (hpr : p.HolderConjugate r) {g : Ω → ℂ}
    (hg : MemLp g (ENNReal.ofReal p) μ) (hC : 0 ≤ C)
    (hu : ∀ f : Ω → ℂ, MemLp f (ENNReal.ofReal r) μ →
      (∫ x, ‖f x‖ ^ r ∂μ) ≤ 1 → ‖∫ x, f x * star (g x) ∂μ‖ ≤ C) :
    (∫ x, ‖g x‖ ^ p ∂μ) ^ (1 / p) ≤ C := by
  let A := ∫ x, ‖g x‖^p ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => by positivity
  apply root_le hpr hC hA
  rcases hA.eq_or_lt with he|ha
  · rw [← he]; positivity
  let t := A ^ (1 / r)
  have ht : 0 < t := Real.rpow_pos_of_pos ha _
  have ht' : t ^ r = A := by
    dsimp [t]
    rw [one_div, Real.rpow_inv_rpow hA hpr.symm.ne_zero]
  have h := hu _ ((witness_memLp hpr hg).const_mul (↑t⁻¹ : ℂ)) (by
    simp_rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
      Real.mul_rpow (inv_nonneg.mpr ht.le) (norm_nonneg _), witness_norm hpr]
    rw [integral_const_mul, Real.inv_rpow ht.le, ht']
    exact (inv_mul_cancel₀ ha.ne').le)
  simp_rw [mul_assoc, witness_pair hpr.pos] at h
  rw [integral_const_mul, integral_complex_ofReal, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht), abs_of_nonneg hA] at h
  rw [mul_comm C]
  exact (inv_mul_le_iff₀ ht).mp h

theorem finite_witness {J : Finset (Fin m)} {z : Fin m → ℂ}
    (hpr : p.HolderConjugate r) (hC : 0 ≤ C)
    (hu : ∀ a : Fin m → ℂ, ‖∑ i ∈ J, z i * star (a i)‖ ≤
      C * (∑ i ∈ J, ‖a i‖ ^ r) ^ (1 / r)) :
    (∑ i ∈ J, ‖z i‖ ^ p) ^ (1 / p) ≤ C := by
  have hn : 0 ≤ ∑ i ∈ J, ‖z i‖ ^ p := Finset.sum_nonneg fun _ _ => by positivity
  apply root_le hpr hC hn
  have h := hu (fun i => witness p (z i))
  simp_rw [witness_norm hpr, pair_witness hpr.pos] at h
  rwa [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hn] at h

variable [IsFiniteMeasure μ]

theorem synthesis_memLp (hm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) (J : Finset (Fin m))
    (a : Fin m → ℂ) (p : ℝ) :
    MemLp (fun x => ∑ i ∈ J, a i * φ i x) (ENNReal.ofReal p) μ :=
  memLp_finsetSum J (f := fun i x => a i * φ i x) fun i _ =>
    (MemLp.of_bound (hm i) b (hb i)).const_mul _

omit [IsFiniteMeasure μ] in
theorem pair_integrable (hm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) {f : Ω → ℂ}
    (hf : Integrable f μ) (i : Fin m) :
    Integrable (fun x => f x * star (φ i x)) μ := by
  refine hf.mul_bdd (c := b) (continuous_star.comp_aestronglyMeasurable (hm i)) ?_
  simpa only [norm_star, Function.comp_apply] using hb i

omit [IsFiniteMeasure μ] in
theorem pair_eq (hm : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) {f : Ω → ℂ}
    (hf : Integrable f μ) (J : Finset (Fin m)) (a : Fin m → ℂ) :
    (∫ x, f x * star (∑ i ∈ J, a i * φ i x) ∂μ) =
      ∑ i ∈ J, (∫ x, f x * star (φ i x) ∂μ) * star (a i) := by
  simp_rw [star_sum, Finset.mul_sum, star_mul, ← mul_assoc]
  rw [integral_finsetSum J (f := fun i x => f x * star (φ i x) * star (a i))
    (fun i _ => (pair_integrable hm hb hf i).mul_const _)]
  simp_rw [integral_mul_const]

end DJR.Dual
end
end

/- DJRDual.lean -/
section

/-! Exact duality, with each operator normalized by its own sample size. -/
noncomputable section
namespace DJR
open MeasureTheory Filter
open scoped ENNReal
open _root_.DJR.Dual

variable {p r C b : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsFiniteMeasure μ] {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)}

theorem dual_of_restriction (sys : System μ φ b) (hpr : p.HolderConjugate r)
    (hC : 0 ≤ C)
    (h : ∀ a : Fin m → ℂ, (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ≤
      C^p * (∑ i ∈ J, ‖a i‖ ^ p)) (f : Ω → ℂ) (hf : MemLp f (ENNReal.ofReal r) μ)
    (hf1 : (∫ x, ‖f x‖ ^ r ∂μ) ≤ 1) :
    (∑ i ∈ J, ‖∫ x, f x * star (φ i x) ∂μ‖^r)^(1/r) ≤ C := by
  apply finite_witness (z := fun i => ∫ x, f x * star (φ i x) ∂μ) hpr.symm hC
  intro a
  let g := fun x => ∑ i ∈ J, a i * φ i x
  have hg : MemLp g (ENNReal.ofReal p) μ :=
    synthesis_memLp sys.measurable sys.bounded J a p
  have hr : 1 ≤ r := hpr.symm.lt.le
  have hfint := hf.integrable (ENNReal.one_le_ofReal.mpr hr)
  have hfn : 0 ≤ (∫ x, ‖f x‖ ^ r ∂μ) := integral_nonneg fun _ => by positivity
  have hgn : 0 ≤ (∫ x, ‖g x‖ ^ p ∂μ) := integral_nonneg fun _ => by positivity
  have hnn : 0 ≤ (∑ i ∈ J, ‖a i‖ ^ p) := Finset.sum_nonneg fun _ _ => by positivity
  have hp := hpr.pos
  have hr' := hpr.symm.pos
  rw [← pair_eq sys.measurable sys.bounded hfint J a]
  calc
    _ ≤ ∫ x, ‖f x * star (g x)‖ ∂μ := norm_integral_le_integral_norm _
    _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp_rw [norm_mul, norm_star]
    _ ≤ (∫ x, ‖f x‖ ^ r ∂μ) ^ (1/r) * (∫ x, ‖g x‖ ^ p ∂μ) ^ (1/p) :=
      integral_mul_norm_le_Lp_mul_Lq hpr.symm hf hg
    _ ≤ 1 * (C^p * (∑ i ∈ J, ‖a i‖ ^ p)) ^ (1/p) :=
      mul_le_mul (Real.rpow_le_one hfn hf1 (by positivity))
        (Real.rpow_le_rpow hgn (h a) (by positivity)) (by positivity) zero_le_one
    _ = _ := by
      rw [one_mul, Real.mul_rpow (Real.rpow_nonneg hC _) hnn, one_div,
        Real.rpow_rpow_inv hC hp.ne']

theorem restriction_of_dual (sys : System μ φ b) (hpr : p.HolderConjugate r)
    (hC : 0 ≤ C)
    (hu : ∀ f : Ω → ℂ, MemLp f (ENNReal.ofReal r) μ →
      (∫ x, ‖f x‖^r ∂μ) ≤ 1 →
        (∑ i ∈ J, ‖∫ x, f x * star (φ i x) ∂μ‖^r)^(1/r) ≤ C) :
    ∀ a : Fin m → ℂ, (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ≤
      C^p * (∑ i ∈ J, ‖a i‖ ^ p) := by
  intro a
  have hp := hpr.pos
  have hnn : 0 ≤ (∑ i ∈ J, ‖a i‖ ^ p) := Finset.sum_nonneg fun _ _ => by positivity
  have hgn : 0 ≤ ∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ := integral_nonneg fun _ => by positivity
  have haux : (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ^ (1/p) ≤
      C * (∑ i ∈ J, ‖a i‖ ^ p) ^ (1/p) := by
    apply integral_witness hpr (synthesis_memLp sys.measurable sys.bounded J a p) (by positivity)
    intro f hf hf1
    have hfi := hf.integrable (ENNReal.one_le_ofReal.mpr hpr.symm.lt.le)
    rw [pair_eq sys.measurable sys.bounded hfi J a]
    let z := fun i => ∫ x, f x * star (φ i x) ∂μ
    calc
      _ ≤ ∑ i ∈ J, ‖z i * star (a i)‖ := norm_sum_le _ _
      _ = ∑ i ∈ J, ‖z i‖ * ‖a i‖ := by simp_rw [norm_mul, norm_star]
      _ ≤ (∑ i ∈ J, ‖z i‖^r)^(1/r) * (∑ i ∈ J, ‖a i‖^p)^(1/p) :=
        Real.inner_le_Lp_mul_Lq_of_nonneg J hpr.symm
          (fun i _ => norm_nonneg (z i)) (fun i _ => norm_nonneg (a i))
      _ ≤ _ := mul_le_mul_of_nonneg_right (hu f hf hf1) (by positivity)
  have h := Real.rpow_le_rpow (by positivity) haux hp.le
  rwa [Real.mul_rpow hC (Real.rpow_nonneg hnn _), one_div,
    Real.rpow_inv_rpow hgn hp.ne', Real.rpow_inv_rpow hnn hp.ne'] at h

theorem bound_iff_dual (sys : System μ φ b) (hpr : p.HolderConjugate r)
    (hC : 0 ≤ C) : Bound μ φ J p C ↔
      ∀ f : Ω → ℂ, MemLp f (ENNReal.ofReal r) μ →
       (∫ x, ‖f x‖^r ∂μ) ≤ 1 →
        (∑ i ∈ J, ‖∫ x, f x * star (φ i x) ∂μ‖^r)^(1/r) ≤
         C * (J.card : ℝ)^(1/2-1/p) := by
  have hCJ : 0 ≤ C * (J.card : ℝ)^(1/2-1/p) := by positivity
  exact ⟨dual_of_restriction (J := J) sys hpr hCJ,
    restriction_of_dual (J := J) sys hpr hCJ⟩

end DJR
end
end

/- DJRInterpolationBase.lean -/
section

/-! Integral estimates for finite complex systems. All norms of functions
are taken with respect to the original probability measure. -/
open MeasureTheory
open scoped ComplexConjugate

namespace DJR.Interpolation
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {φ : Fin m → Ω → ℂ} {b : ℝ}

/-- All powers used in the argument have finite integrals. -/
theorem finite_moment {p : ℝ} (hp : 0 ≤ p) (_hb : 1 ≤ b)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (J : Finset (Fin m)) (a : Fin m → ℂ) :
    Integrable (fun x => ‖∑ i ∈ J, a i * φ i x‖ ^ p) μ := by
  have hm : AEStronglyMeasurable (fun x => ∑ i ∈ J, a i * φ i x) μ :=
    J.aestronglyMeasurable_fun_sum (fun i _ => aestronglyMeasurable_const.mul (hmeas i))
  apply Integrable.of_bound ((hm.norm.aemeasurable.pow_const p).aestronglyMeasurable)
    ((∑ i ∈ J, ‖a i‖ * b)^p)
  filter_upwards [ae_all_iff.mpr hbound] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  apply Real.rpow_le_rpow (norm_nonneg _) _ hp
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

/-- Expand the square using integral orthogonality of the original family. -/
theorem parseval (hb : 1 ≤ b)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (north : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i = j then 1 else 0)
    (J : Finset (Fin m)) (a : Fin m → ℂ) :
    (∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ (2:ℝ) ∂μ) = ∑ i ∈ J, ‖a i‖ ^ (2:ℝ) := by
  have hprod (i j : Fin m) : Integrable (fun x => φ i x * star (φ j x)) μ := by
    apply Integrable.of_bound ((hmeas i).mul (hmeas j).star) (b * b)
    filter_upwards [hbound i, hbound j] with x hi hj
    simp only [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star]
    exact mul_le_mul hi hj (norm_nonneg _) (by linarith)
  let T (i j : Fin m) (x : Ω) := (a i * star (a j)) * (φ i x * star (φ j x))
  have hi (i j : Fin m) : Integrable (T i j) μ := (hprod i j).const_mul _
  have hexpand (x : Ω) :
      (↑(‖∑ i ∈ J, a i * φ i x‖ ^ (2:ℝ)) : ℂ) = ∑ i ∈ J, ∑ j ∈ J, T i j x := by
    rw [Real.rpow_two, Complex.sq_norm, ← Complex.mul_conj]
    change (∑ i ∈ J, a i * φ i x) * star (∑ i ∈ J, a i * φ i x) = _
    rw [star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul]
    unfold T
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_sum]
  simp_rw [hexpand]
  rw [integral_finsetSum J (fun i _ => integrable_finsetSum J (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i him => ?_
  rw [integral_finsetSum J (fun j _ => hi i j)]
  simp only [T, integral_const_mul, north]
  rw [Finset.sum_eq_single_of_mem i him]
  · simp only [ite_true, mul_one, Real.rpow_two, Complex.sq_norm]
    exact Complex.mul_conj _
  · intro j _ hji
    simp [Ne.symm hji]

end DJR.Interpolation
end

/- DJRDualTruncate.lean -/
section

/-! The two truncation classes on the actual dual unit ball, and their size estimates. -/
noncomputable section
namespace DJR
open MeasureTheory Filter
open scoped ENNReal
open _root_.DJR.Dual
variable {p r b δ s : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {φ : Fin m → Ω → ℂ}

theorem bessel_dual (sys : System μ φ b) (hb : 1 ≤ b) {f : Ω → ℂ}
    (hf : MemLp f (ENNReal.ofReal 2) μ) :
    (∑ i, ‖∫ x, f x * star (φ i x) ∂μ‖ ^ (2:ℕ)) ≤ ∫ x, ‖f x‖ ^ (2:ℝ) ∂μ := by
  have hfn : 0 ≤ ∫ x, ‖f x‖ ^ (2:ℝ) ∂μ := integral_nonneg fun _ => by positivity
  have hfr : Integrable f μ := hf.integrable (ENNReal.one_le_ofReal.mpr (by norm_num))
  let z := fun i => ∫ x, f x * star (φ i x) ∂μ
  have hur : (∑ i, ‖z i‖ ^ (2:ℝ)) ^ (1/(2:ℝ)) ≤
      (∫ x, ‖f x‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) := by
    apply finite_witness Real.HolderConjugate.two_two (by positivity)
    intro a
    let g := fun x => ∑ i, a i * φ i x
    have hg : MemLp g (ENNReal.ofReal 2) μ :=
      synthesis_memLp sys.measurable sys.bounded Finset.univ a 2
    unfold z
    rw [← pair_eq sys.measurable sys.bounded hfr]
    calc
      _ ≤ ∫ x, ‖f x * star (g x)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by simp_rw [norm_mul, norm_star]
      _ ≤ (∫ x, ‖f x‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) * (∫ x, ‖g x‖ ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) :=
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf hg
      _ = _ := by
        unfold g
        rw [Interpolation.parseval hb sys.measurable sys.bounded sys.ortho]
  have hn : 0 ≤ ∑ i, ‖z i‖ ^ (2:ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  simpa only [z, Real.rpow_two] using
    (Real.rpow_le_rpow_iff hn hfn (show 0 < 1/(2:ℝ) by norm_num)).mp hur

theorem coord_add (sys : System μ φ b) (hr : 1 ≤ r) {f g : Ω → ℂ}
    (hf : MemLp f (ENNReal.ofReal r) μ) (hg : MemLp g (ENNReal.ofReal r) μ) (i : Fin m) :
    (∫ x, (f + g) x * star (φ i x) ∂μ) =
      (∫ x, f x * star (φ i x) ∂μ) + (∫ x, g x * star (φ i x) ∂μ) := by
  have hu := ENNReal.one_le_ofReal.mpr hr
  simp_rw [Pi.add_apply, add_mul]
  exact integral_add (pair_integrable sys.measurable sys.bounded (hf.integrable hu) i)
    (pair_integrable sys.measurable sys.bounded (hg.integrable hu) i)

theorem dual_truncate (sys : System μ φ b) (hb : 1 ≤ b) (hpr : p.HolderConjugate r)
    (hp : 2 < p) (hs : 1 < s) (hsr : s < r) (hδ : 0 < δ)
    (f : Ω → ℂ) (hf : MemLp f (ENNReal.ofReal r) μ) (hf1 : (∫ x, ‖f x‖ ^ r ∂μ) ≤ 1) :
    ∃ f₁ f₂ : Ω → ℂ, f = f₁ + f₂ ∧
       MemLp f₁ (ENNReal.ofReal r) μ ∧ (∫ x, ‖f₁ x‖ ^ r ∂μ) ≤ 1 ∧
       MemLp f₂ (ENNReal.ofReal r) μ ∧ (∫ x, ‖f₂ x‖ ^ r ∂μ) ≤ 1 ∧
       ((∑ i, ‖∫ x, f₁ x * star (φ i x) ∂μ‖ ^ (2 : ℕ)) ≤ δ ^ (-(1/4:ℝ) * (2-r))) ∧
       MemLp f₂ (ENNReal.ofReal s) μ ∧
       (∫ x, ‖f₂ x‖ ^ s ∂μ) ≤ (δ ^ ((r-s)/(4*s))) ^ s := by
  have hr := hpr.symm.pos
  have hr2 : r < 2 := by
    rw [hpr.conjugate_eq, div_lt_iff₀ hpr.sub_one_pos]
    linarith
  have hs0 : 0 < s := by linarith
  let T := δ^(-(1/4:ℝ))
  have hT : 0 < T := Real.rpow_pos_of_pos hδ _
  let E := {x | ‖f x‖ ≤ T}
  have hE : NullMeasurableSet E μ :=
    nullMeasurableSet_le hf.aestronglyMeasurable.norm.aemeasurable aemeasurable_const
  let f₁ := E.indicator f
  let f₂ := Eᶜ.indicator f
  have h1 : MemLp f₁ (ENNReal.ofReal r) μ := hf.indicator hE
  have h2 : MemLp f₂ (ENNReal.ofReal r) μ := hf.indicator hE.compl
  have hfi := lp_mass_integrable hr hf
  have keep (S : Set Ω) (hS : NullMeasurableSet S μ) :
      (∫ x, ‖S.indicator f x‖ ^ r ∂μ) ≤ 1 := by
    apply le_trans _ hf1
    exact integral_mono (lp_mass_integrable hr (hf.indicator hS)) hfi
      fun x => Real.rpow_le_rpow (norm_nonneg _) (norm_indicator_le_norm_self f x) hr.le
  have h12 : MemLp f₁ (ENNReal.ofReal 2) μ := by
    apply MemLp.of_bound h1.aestronglyMeasurable T
    filter_upwards with x
    by_cases h : x ∈ E
    · rw [show f₁ x = f x from Set.indicator_of_mem h _]
      exact h
    · simp [f₁, Set.indicator_of_notMem h, hT.le]
  have h2s : MemLp f₂ (ENNReal.ofReal s) μ :=
    h2.mono_exponent (ENNReal.ofReal_le_ofReal hsr.le)
  refine ⟨f₁, f₂, ?_, h1, keep E hE, h2, keep Eᶜ hE.compl, ?_, h2s, ?_⟩
  · funext x
    by_cases hx : x ∈ E <;> simp [f₁, f₂, hx]
  · refine (bessel_dual sys hb h12).trans ?_
    calc
      _ ≤ ∫ x, T^(2-r) * ‖f x‖^r ∂μ := by
        apply integral_mono (lp_mass_integrable (by norm_num) h12) (hfi.const_mul _)
        intro x
        dsimp only
        by_cases hx : x ∈ E
        · have hxt : ‖f x‖ ≤ T := hx
          rw [show f₁ x = f x from Set.indicator_of_mem hx _]
          calc
            _ = ‖f x‖^(2-r) * ‖f x‖^r := by
              rw [← Real.rpow_add_of_nonneg (norm_nonneg _) (by linarith) hr.le, sub_add_cancel]
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (norm_nonneg _) hxt (by linarith)) (by positivity)
        · rw [show f₁ x = 0 from Set.indicator_of_notMem hx _, norm_zero,
            Real.zero_rpow (by norm_num : (2:ℝ) ≠ 0)]
          positivity
      _ ≤ T^(2-r) * 1 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = _ := by rw [mul_one, Real.rpow_mul hδ.le]
  · calc
      _ ≤ ∫ x, T^(s-r) * ‖f x‖^r ∂μ := by
        apply integral_mono (lp_mass_integrable hs0 h2s) (hfi.const_mul _)
        intro x
        dsimp only
        by_cases hx : x ∈ E
        · rw [show f₂ x = 0 from Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx) _,
            norm_zero, Real.zero_rpow hs0.ne']
          positivity
        · have hxt : T < ‖f x‖ := lt_of_not_ge hx
          rw [show f₂ x = f x from Set.indicator_of_mem (Set.mem_compl hx) _]
          calc
            _ = ‖f x‖^(s-r) * ‖f x‖^r := by
              rw [← Real.rpow_add (hT.trans hxt), sub_add_cancel]
            _ ≤ _ := mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_nonpos hT hxt.le (by linarith)) (by positivity)
      _ ≤ T^(s-r) * 1 := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hf1 (by positivity)
      _ = _ := by
        unfold T
        rw [mul_one, ← Real.rpow_mul hδ.le, ← Real.rpow_mul hδ.le]
        congr 1
        field_simp
        ring

end DJR
end
end

/- DJRInterpolationScale.lean -/
section

/-! Power-sum comparisons and normalization for the diagonal estimates. -/
namespace DJR.Interpolation
variable {p q b K : ℝ} {m : ℕ}

/-- Generalized mean inequality in the exact form used below. -/
theorem coefficient_comparison (hpq : q ≤ p) (hq : 0 < q)
    (J : Finset (Fin m)) (a : Fin m → ℂ) :
    ∑ i ∈ J, ‖a i‖ ^ q ≤
      (J.card : ℝ) ^ (1-q/p) * (∑ i ∈ J, ‖a i‖ ^ p) ^ (q/p) := by
  have hp := hq.trans_le hpq
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg J (f := fun i => ‖a i‖ ^ q)
    ((one_le_div hq).mpr hpq) (fun i _ => Real.rpow_nonneg (norm_nonneg _) _)
  have hsum : ∀ i : Fin m, (‖a i‖ ^ q) ^ (p / q) = ‖a i‖ ^ p := by
    intro i
    rw [← Real.rpow_mul (norm_nonneg _), show q * (p/q) = p by field_simp]
  simp_rw [hsum] at h
  have h' := Real.rpow_le_rpow (by positivity) h (show 0 ≤ q/p by positivity)
  rw [← Real.rpow_mul (by positivity), show (p / q) * (q / p) = 1 by field_simp,
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), show (p/q - 1) * (q/p) = 1-q/p by field_simp] at h'
  exact h'

/-- Diagonal interpolation has no numerical loss. -/
theorem normalize_interpolation {n S : ℝ}
    (hpq : q ≤ p) (hq : 0 < q) (hn : 0 < n) (hS : 0 ≤ S) (hb : 0 ≤ b) (hK : 0 ≤ K) :
    (b * (n ^ (1-1/p) * S ^ (1/p))) ^ (p-q) *
      ((K * n ^ (1/2-1/q)) ^ q * (n ^ (1-q/p) * S ^ (q/p))) =
    (b ^ (1-q/p) * n ^ ((1-q/p)/2) * K ^ (q/p) * n ^ (1/2-1/p)) ^ p * S := by
  have hp := hq.trans_le hpq
  rw [Real.mul_rpow hb (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow hK (by positivity), Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  rw [← Real.rpow_mul hn.le, ← Real.rpow_mul hS, ← Real.rpow_mul hn.le,
    ← Real.rpow_mul hb, ← Real.rpow_mul hn.le, ← Real.rpow_mul hK,
    ← Real.rpow_mul hn.le]
  have hs : S ^ (1/p * (p-q)) * S ^ (q/p) = S := by
    rw [← Real.rpow_add_of_nonneg hS (mul_nonneg (by positivity) (sub_nonneg.mpr hpq))
      (by positivity), show 1/p*(p-q)+q/p = 1 by field_simp; ring, Real.rpow_one]
  have hn' : n ^ ((1-1/p)*(p-q)) * n ^ ((1/2-1/q)*q) * n ^ (1-q/p) =
      n ^ (((1-q/p)/2)*p) * n ^ ((1/2-1/p)*p) := by
    rw [← Real.rpow_add hn, ← Real.rpow_add hn, ← Real.rpow_add hn]
    congr 1
    field_simp
    ring
  rw [show (1-q/p)*p = p-q by field_simp, show q/p*p = q by field_simp]
  linear_combination (b^(p-q)*K^q*n^((1-1/p)*(p-q))*n^((1/2-1/q)*q)*n^(1-q/p)) * hs
    + (b^(p-q)*K^q*S) * hn'

end DJR.Interpolation
end

/- DJRInterpolation.lean -/
section

/-! Sharp diagonal interpolation and bounds for the normalized constants.
The proof uses power-sum monotonicity twice, directly in the integral
formulation. It does not require a general interpolation theorem. -/
open MeasureTheory

namespace DJR.Interpolation

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)} {p q b K : ℝ}

/-- The same system at a larger exponent on both sides, without any loss. -/
theorem interpolate (hpq : q ≤ p) (hq : 2 ≤ q) (hb : 1 ≤ b) (hJ : J.Nonempty)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (hK : Bound μ φ J q K) (hKnonneg : 0 ≤ K) :
    Bound μ φ J p (b^(1-q/p)*(J.card:ℝ)^((1-q/p)/2)*K^(q/p)) := by
  intro a
  have hn : 0 < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hb0 : 0 ≤ b := by linarith
  let S := ∑ i ∈ J, ‖a i‖ ^ p
  have hS : 0 ≤ S := by unfold S; positivity
  let L := b * ((J.card:ℝ) ^ (1-1/p) * S ^ (1/p))
  have hL : 0 ≤ L := by unfold L; positivity
  let T := fun x => ∑ i ∈ J, a i * φ i x
  have sup_bound : ∀ᵐ x ∂μ, ‖T x‖ ≤ L := by
    filter_upwards [ae_all_iff.mpr hbound] with x hx
    calc
      ‖T x‖ ≤ ∑ i ∈ J, ‖a i * φ i x‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ J, b * ‖a i‖ := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hx i) (norm_nonneg _)
      _ ≤ L := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hb0
        simpa only [Real.rpow_one] using coefficient_comparison
          (show 1 ≤ p by linarith) zero_lt_one J a
  have hqInt : Integrable (fun x => ‖T x‖ ^ q) μ :=
    finite_moment hq0.le hb hmeas hbound J a
  have hpInt : Integrable (fun x => ‖T x‖ ^ p) μ :=
    finite_moment hp0.le hb hmeas hbound J a
  calc
    (∫ x, ‖T x‖ ^ p ∂μ) ≤ ∫ x, L^(p-q) * ‖T x‖ ^ q ∂μ := by
      apply integral_mono_ae hpInt (hqInt.const_mul _)
      filter_upwards [sup_bound] with x hx
      change ‖T x‖ ^ p ≤ L ^ (p-q) * ‖T x‖ ^ q
      have he := Real.rpow_add_of_nonneg (norm_nonneg (T x)) (sub_nonneg.mpr hpq) hq0.le
      rw [sub_add_cancel] at he
      rw [he]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (norm_nonneg _) hx (sub_nonneg.mpr hpq)) (by positivity)
    _ = L^(p-q) * (∫ x, ‖T x‖ ^ q ∂μ) := integral_const_mul _ _
    _ ≤ L^(p-q) * ((K * (J.card : ℝ)^(1/2-1/q))^q *
        ((J.card : ℝ)^(1-q/p) * S^(q/p))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (hK a).trans (mul_le_mul_of_nonneg_left
        (coefficient_comparison hpq hq0 J a) (by positivity))
    _ = _ := normalize_interpolation hpq hq0 hn hS hb0 hKnonneg

/-- The diagonal bound at exponent two is Parseval. -/
theorem bessel (hb : 1 ≤ b)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (north : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0)
    (J : Finset (Fin m)) : Bound μ φ J 2 1 := by
  intro a
  rw [parseval hb hmeas hbound north J a, sub_self, Real.rpow_zero, one_mul,
    Real.one_rpow, one_mul]

/-- The population cap also applies verbatim to any nonempty subfamily. -/
theorem cap (hp : 2 ≤ p) (hb : 1 ≤ b) (hJ : J.Nonempty)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (north : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0) :
    Bound μ φ J p (b^(1-2/p)*(J.card:ℝ)^((1-2/p)/2)) := by
  simpa only [Real.one_rpow, mul_one] using
    interpolate hp le_rfl hb hJ hmeas hbound (bessel hb hmeas hbound north J) zero_le_one

/-- Normalization lower bound from the all-ones vector and Jensen. -/
theorem one_le (hq : 2 ≤ q) (hb : 1 ≤ b) (hJ : J.Nonempty)
    (hmeas : ∀ i, AEStronglyMeasurable (φ i) μ)
    (hbound : ∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b)
    (north : ∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0)
    (hK : Bound μ φ J q K) (hKnonneg : 0 ≤ K) : 1 ≤ K := by
  let a := fun _ : Fin m => (1:ℂ)
  let T := fun x => ∑ i ∈ J, a i * φ i x
  let F := fun x => ‖T x‖ ^ (2:ℝ)
  have hn : 0 < (J.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hJ
  have hq0 : 0 < q := by linarith
  have hFi : Integrable F μ := finite_moment (by norm_num) hb hmeas hbound J a
  have hint : (∫ x, F x ∂μ) = J.card := by
    unfold F T
    rw [parseval hb hmeas hbound north J a]
    simp [a]
  have hpow (x : Ω) : (F x)^(q/2) = ‖T x‖ ^ q := by
    unfold F
    rw [← Real.rpow_mul (norm_nonneg _), show 2*(q/2) = q by ring]
  have hgi : Integrable ((fun z : ℝ => z^(q/2)) ∘ F) μ := by
    simp only [Function.comp_def, hpow]
    exact finite_moment hq0.le hb hmeas hbound J a
  have hmean := (convexOn_rpow (show 1 ≤ q/2 by linarith)).map_integral_le
    (by fun_prop (disch := positivity)) isClosed_Ici
    (Filter.Eventually.of_forall (fun x => show 0 ≤ F x by unfold F; positivity))
    hFi hgi
  simp only [hint, hpow] at hmean
  have hK' : (J.card:ℝ)^(q/2) ≤ (K * (J.card:ℝ)^(1/2-1/q))^q * J.card := by
    refine hmean.trans ?_
    simpa only [a, norm_one, Real.one_rpow, Finset.sum_const, nsmul_eq_mul, mul_one] using hK a
  have hid : ((J.card:ℝ)^(1/2-1/q))^q * J.card = (J.card:ℝ)^(q/2) := by
    rw [← Real.rpow_mul hn.le, ← Real.rpow_add_one hn.ne']
    congr 1
    field_simp
    ring
  rw [Real.mul_rpow hKnonneg (by positivity), mul_assoc, hid] at hK'
  have hpowK : 1 ≤ K^q := by
    apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (q/2))
    rwa [one_mul]
  rw [← Real.one_rpow q] at hpowK
  exact (Real.rpow_le_rpow_iff zero_le_one hKnonneg hq0).mp hpowK

end DJR.Interpolation
end

/- DJRDualSmall.lean -/
section

/-! Uniform control of the mass on every finite set, using diagonal interpolation. -/
noncomputable section
namespace DJR
open MeasureTheory Filter

variable {p r b : ℝ} {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {φ : Fin m → Ω → ℂ}

theorem smallSets_of_dual (sys : System μ φ b) (hb : 1 ≤ b)
    (hpr : p.HolderConjugate r) (hp : 2 < p) {Z : Set (Coords m)}
    (hz : ∀ z ∈ Z, ∃ f : Ω → ℂ, MemLp f (ENNReal.ofReal r) μ ∧
      (∫ x, ‖f x‖^r ∂μ) ≤ 1 ∧ z = fun i => ∫ x, f x * star (φ i x) ∂μ) :
    smallSets Z b p r := by
  intro z hZ S
  obtain ⟨f, hf, hf1, rfl⟩ := hz z hZ
  have hb0 : 0 ≤ b := zero_le_one.trans hb
  have hp0 : 0 < p := hpr.pos
  have hr := hpr.symm.pos
  unfold portion
  rcases S.eq_empty_or_nonempty with he|hne
  · rw [he, Finset.sum_empty]; positivity
  have hn : 0 < (S.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hcap := Interpolation.cap hp.le hb hne sys.measurable sys.bounded sys.ortho
  have h := (bound_iff_dual (J := S) sys hpr
    (show 0 ≤ b^(1-2/p)*(S.card:ℝ)^((1-2/p)/2) by positivity)).mp hcap f hf hf1
  have h' := Real.rpow_le_rpow (by positivity) h hr.le
  have hc : (1-2/p) * r = 1-r/p := by
    have hm := hpr.sub_one_mul_conj
    field_simp
    linarith
  rw [one_div r, Real.rpow_inv_rpow (by positivity) hr.ne', mul_assoc,
    ← Real.rpow_add hn, show (1-2/p)/2+(1/2-1/p) = 1-2/p by ring,
    Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn.le, hc] at h'
  apply h'.trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact Real.rpow_le_rpow (by positivity)
    (Real.rpow_le_self_of_one_le hb (by linarith [show (0:ℝ) ≤ 2/p by positivity])) hr.le

end DJR
end
end

/- GridCosts.lean -/
section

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

end
end DJR.GridCosts
end

/- GridCount.lean -/
section

/-! A uniform cutoff on the number of active levels and the resulting
failure probability of the union over the levels and the two classes. -/
namespace DJR.GridCosts
noncomputable section
open Real

variable {n h L τ : ℝ}

def unionCost (τ : ℝ) : ℝ := 7 + 2/τ

theorem unionCost_pos (hτ : 0 < τ) : 0 < unionCost τ := by
  unfold unionCost
  positivity

theorem layer_count (hτ : 0 < τ) (hh : 1 ≤ h) (hL : 1 ≤ L) (hnh : n ≤ h^2) (hn : 1 ≤ n) :
    ∃ N : ℕ, (∀ j : ℕ, n^(-(1/2:ℝ))*(1+τ)^j < 1 → j<N) ∧
    (2*(N:ℝ)+2) * exp (-(unionCost τ)*h*L) ≤ exp (-1*h*L) := by
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  refine ⟨⌈h/τ⌉₊+1, ?_, ?_⟩
  · intro j hj
    have hpow : n^(1/2:ℝ) ≤ h := by
      have hb := rpow_le_rpow hn0.le hnh (by norm_num : (0:ℝ) ≤ 1/2)
      rwa [← rpow_two h, ← rpow_mul hh0.le, show (2:ℝ)*(1/2)=1 by norm_num, rpow_one] at hb
    rw [rpow_neg hn0.le, inv_mul_lt_iff₀ (rpow_pos_of_pos hn0 _), mul_one] at hj
    have hB := one_add_mul_le_pow (show -2 ≤ τ by linarith) j
    have hbound : (j:ℝ) ≤ h/τ := (le_div_iff₀ hτ).mpr (by linarith)
    exact Nat.lt_succ_of_le (by exact_mod_cast hbound.trans (Nat.le_ceil (h/τ)))
  · push_cast
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ h/τ by positivity)
    have h2 : 2 * ((⌈h/τ⌉₊:ℝ)+1) + 2 ≤ (6+2/τ)*h*L := by
      refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hL)
      rw [add_mul, div_mul_eq_mul_div, mul_div_assoc]
      linarith
    refine (mul_le_mul_of_nonneg_right
      (h2.trans (show (6+2/τ)*h*L ≤ exp ((6+2/τ)*h*L) by
        linarith [Real.add_one_le_exp ((6+2/τ)*h*L)])) (exp_pos _).le).trans ?_
    rw [← exp_add, unionCost]
    exact le_of_eq (congrArg exp (by ring))
end
end DJR.GridCosts
end

/- Mostly.lean -/
section

namespace DJR.Mostly
open Finset
variable {m n : ℕ} {α β : ℝ} {P Q : Finset (Fin m) → Prop}

theorem exists_good (hn : n ≤ m) (ha : α < 1) (H : Mostly m n α P) :
    ∃ J, J.card = n ∧ P J := by
  obtain ⟨E,_,hprob,hgood⟩ := H
  have hc : (0:ℝ) < m.choose n := by exact_mod_cast Nat.choose_pos hn
  have he : E.card < ((univ : Finset (Fin m)).powersetCard n).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    have hx := (div_lt_iff₀ hc).mp (hprob.trans_lt ha)
    rw [one_mul] at hx
    exact_mod_cast hx
  obtain ⟨J,hj,hout⟩ := exists_mem_notMem_of_card_lt_card he
  exact ⟨J,(mem_powersetCard.mp hj).2,hgood J hj hout⟩

theorem weaken (H : Mostly m n α P) (hab : α ≤ β) (hpq : ∀ J, J.card = n → P J → Q J) :
    Mostly m n β Q := by
  obtain ⟨E,hE,hprob,hgood⟩ := H
  exact ⟨E,hE,hprob.trans hab, fun J hJ hj => hpq J (mem_powersetCard.mp hJ).2 (hgood J hJ hj)⟩

theorem both (H : Mostly m n α P) (G : Mostly m n β Q) :
    Mostly m n (α+β) fun J => P J ∧ Q J := by
  obtain ⟨E,hE,hp,hg⟩ := H
  obtain ⟨F,hF,hq,hf⟩ := G
  refine ⟨E ∪ F,union_subset hE hF,?_, fun J hj h => ⟨hg J hj (fun hx => h (mem_union_left _ hx)),
    hf J hj (fun hx => h (mem_union_right _ hx))⟩⟩
  apply le_trans _ (add_le_add hp hq)
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_union_le E F

theorem all_grid {N : ℕ} {a : ℕ → Prop} {R : ℕ → Finset (Fin m) → Prop}
    (ha : 0 ≤ α) (hN : ∀ j, a j → j < N)
    (H : ∀ j, a j → Mostly m n α (R j)) :
    Mostly m n (N*α) (fun J => ∀ j, a j → R j J) := by
  suffices aux : ∀ k : ℕ, Mostly m n (k*α) (fun J => ∀ j < k, a j → R j J) from
    (aux N).weaken le_rfl (fun _ _ p j hj => p j (hN j hj) hj)
  intro k
  induction k with
  | zero => exact ⟨∅, empty_subset _,by simp,fun _ _ _ j hj => by omega⟩
  | succ k ih =>
    rw [Nat.cast_succ,add_mul,one_mul]
    by_cases h : a k
    · apply (ih.both (H k h)).weaken le_rfl
      intro J _ hJ j hj aj
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
      · exact hJ.2
      · exact hJ.1 j hlt aj
    · apply ih.weaken (le_add_of_nonneg_right ha)
      intro J _ hJ j hj aj
      exact hJ j (by by_contra! hh; have : j = k := (by omega); exact h (this ▸ aj)) aj

end DJR.Mostly
end

/- LargeCoords.lean -/
section

/-! A restricted-mass argument in place of Hausdorff--Young.
Only the estimates obtained by applying the elementary q=2 bound on
every subfamily are used. -/
namespace DJR
open Finset Real GridCosts
noncomputable section

variable {m n : ℕ} {p r b τ h L ℓ ξ A C : ℝ}

theorem hit_size {z : Coords m} {v : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hb : 0 < b) (hv : 0 < v)
    (hs : ∀ S : Finset (Fin m), portion z S r ≤ b^r * (S.card:ℝ)^(1-r/p)) :
    hits univ (fun i => ‖z i‖) v ≤ (b/v)^p := by
  let S := univ.filter fun i => v < ‖z i‖
  let x : ℝ := S.card
  change x ≤ _
  by_cases hx : x = 0
  · rw [hx]; positivity
  have hpos : 0 < x := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hx)
  have he : x * v^r ≤ b^r * x^(1-r/p) := by
    apply le_trans _ (hs S)
    calc
      _ = ∑ _i ∈ S, v^r := by simp [x]
      _ ≤ portion z S r := sum_le_sum fun _ hi =>
        rpow_le_rpow hv.le (mem_filter.mp hi).2.le hr.le
  have hx' : x^(r/p) ≤ (b/v)^r := by
    rw [div_rpow hb.le hv.le, le_div_iff₀ (rpow_pos_of_pos hv _)]
    rw [rpow_sub hpos, rpow_one, ← mul_div_assoc, le_div_iff₀ (by positivity)] at he
    apply le_of_mul_le_mul_left _ hpos
    linarith only [he]
  apply le_of_not_gt
  intro hgt
  have hh := rpow_lt_rpow (by positivity : 0 ≤ (b/v)^p) hgt (div_pos hr hp)
  rw [← rpow_mul (by positivity : 0 ≤ b/v), show p*(r/p)=r by field_simp] at hh
  exact (not_lt.mpr hx') hh

theorem hit_cutoff {z : Coords m}
    (hp : 0 < p) (hr : 0 < r) (hb : 0 < b) (ht : τ < 1/4)
    (hh : 0 < h) (hl : 0 < ℓ)
    (hs : ∀ S : Finset (Fin m), portion z S r ≤ b^r * (S.card:ℝ)^(1-r/p)) :
    hits univ (fun i => ‖z i‖) ((1-τ)*bandCut p r h ℓ) ≤
    (2*b)^p * h * ℓ^(p/r) := by
  have h1 : 0 < 1-τ := by linarith
  have hu : 0 < bandCut p r h ℓ := by unfold bandCut; positivity
  refine (hit_size hp hr hb (mul_pos h1 hu) hs).trans ?_
  have hv : b/(1-τ) ≤ 2*b := by
    apply (div_le_iff₀ h1).mpr
    nlinarith
  rw [div_mul_eq_div_div]
  calc
    _ ≤ (2*b / bandCut p r h ℓ)^p := by gcongr
    _ = _ := by
      rw [div_rpow (by positivity) hu.le, bandCut, mul_rpow (by positivity : 0 ≤ h^(-(1/p))) (by positivity),
          ← rpow_mul hh.le, ← rpow_mul hl.le, show -(1/p)*p = -1 by field_simp,
          show -(1/r)*p = -(p/r) by ring, rpow_neg_one, rpow_neg hl.le]
      field_simp

def tailBudget (p r b τ ξ C₁ C₂ : ℝ) : ℝ :=
  max (exp 1 * (2*b)^p * tailFactor (p/r))
    (2 * (unionCost τ + max (C₁ * (gridConstant τ 0 * cutoffFactor p))
      (C₂ * (gridConstant τ ξ * weight (2*ξ) (2/r) * cutoffFactor p))))

theorem tail_rate {z : Coords m} {δ : ℝ}
    (hp : 0 < p) (hr : 0 < r) (hb : 0 < b) (ht : τ < 1/4)
    (hh : 0 < h) (hl : 0 < ℓ) (hle : ℓ ≤ L) (hd : 0 < δ) (hd' : δ ≤ 1)
    (hL : L = log (exp 1 / δ)) (ha : 0 < A)
    (hA : exp 1 * (2*b)^p * tailFactor (p/r) ≤ A)
    (hs : ∀ S : Finset (Fin m), portion z S r ≤ b^r * (S.card:ℝ)^(1-r/p)) :
    exp 1 * δ * hits univ (fun i => ‖z i‖) ((1-τ)*bandCut p r h ℓ) / (A*h) ≤
    exp (-L/2) := by
  have hhits := hit_cutoff hp hr hb ht hh hl hs
  have hmain := tail_base (div_pos hp hr) hd hd' hL
  rw [div_le_iff₀ (by positivity : 0 < A*h)]
  calc
    _ ≤ exp 1 * δ * ((2*b)^p * h * L^(p/r)) := by
      refine (mul_le_mul_of_nonneg_left hhits (by positivity : 0 ≤ exp 1*δ)).trans ?_
      gcongr
    _ = exp 1 * (2*b)^p * h * (δ * L^(p/r)) := by ring
    _ ≤ exp 1 * (2*b)^p * h * (tailFactor (p/r) * exp (-L/2)) := by gcongr
    _ = exp (-L/2) * (exp 1 * (2*b)^p * tailFactor (p/r) * h) := by ring
    _ ≤ _ := by gcongr

end
end DJR
end

/- Sampling.lean -/
section

/-! Exact sampling without replacement. This module works on arbitrary finite
populations and does not assume independence of inclusions. -/
open Finset
namespace DJR

theorem factorial_ratio {m n k : ℕ} (hn : n ≤ m) (hk : k ≤ n) :
    n.descFactorial k * m^k ≤ m.descFactorial k * n^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k ≤ n := by omega
    have step : (n-k)*m ≤ (m-k)*n := by
      rw [Nat.sub_mul, Nat.sub_mul, Nat.mul_comm n m]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_left k hn) _
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
    calc
      _ = (n-k)*m * (n.descFactorial k * m^k) := by ring
      _ ≤ (m-k)*n * (m.descFactorial k * n^k) := Nat.mul_le_mul step (ih hkn)
      _ = _ := by ring

theorem prescribed_count {m n k : ℕ} (hn : n ≤ m) (hk : k ≤ n) :
    (m-k).choose (n-k) * m^k ≤ m.choose n * n^k := by
  have h := factorial_ratio hn hk
  rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, mul_assoc, mul_assoc] at h
  have h₁ := Nat.le_of_mul_le_mul_left h (Nat.factorial_pos k)
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (hk.trans hn))
  calc
    _ = (m.choose n * n.choose k) * m^k := by rw [Nat.choose_mul hk, mul_assoc]
    _ ≤ m.choose n * (m.choose k * n^k) := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ h₁
    _ = _ := by ring

variable {ι : Type*} [DecidableEq ι]

def bad (U H : Finset ι) (n k : ℕ) : Finset (Finset ι) :=
  (U.powersetCard n).filter fun J => k ≤ (J ∩ H).card

theorem union_count (U H : Finset ι) (hH : H ⊆ U) (n k : ℕ) :
    (bad U H n k).card ≤ H.card.choose k * (U.card-k).choose (n-k) := by
  let completion (S : Finset ι) :=
    ((U \ S).powersetCard (n-k)).image fun T => T ∪ S
  have sub : bad U H n k ⊆ (H.powersetCard k).biUnion completion := by
    intro J hJ
    obtain ⟨mem, hk⟩ := mem_filter.mp hJ
    obtain ⟨hJU, hJn⟩ := mem_powersetCard.mp mem
    have hex : 0 < ((J ∩ H).powersetCard k).card := by
      rw [card_powersetCard]
      exact Nat.choose_pos hk
    obtain ⟨S,hS⟩ := card_pos.mp hex
    obtain ⟨hs, hsk⟩ := mem_powersetCard.mp hS
    have hsJ := hs.trans inter_subset_left
    have hsH := hs.trans inter_subset_right
    refine mem_biUnion.mpr ⟨S,mem_powersetCard.mpr ⟨hsH,hsk⟩,?_⟩
    refine mem_image.mpr ⟨J \ S,mem_powersetCard.mpr ⟨?_,?_⟩,sdiff_union_of_subset hsJ⟩
    · exact sdiff_subset_sdiff hJU (Finset.Subset.refl S)
    · rw [card_sdiff_of_subset hsJ, hsk, hJn]
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ ∑ S ∈ H.powersetCard k, (completion S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ H.powersetCard k, (U.card-k).choose (n-k) := by
      refine sum_le_sum fun S hS => ?_
      obtain ⟨hs,hsk⟩ := mem_powersetCard.mp hS
      dsimp [completion]
      apply card_image_le.trans
      rw [card_powersetCard, card_sdiff_of_subset (hs.trans hH), hsk]
    _ = _ := by rw [sum_const, smul_eq_mul, card_powersetCard]

/-- The first tail inequality of (7), with a uniform n-subset of U. -/
theorem sampling_bound (U H : Finset ι) (hH : H ⊆ U) (hm : 0 < U.card)
    (n k : ℕ) (hn : n ≤ U.card) :
    ((bad U H n k).card : ℝ) / (U.card.choose n : ℝ) ≤
      (H.card.choose k : ℝ) * ((n : ℝ) / U.card)^k := by
  have hcount : (bad U H n k).card * U.card^k ≤ H.card.choose k * n^k * U.card.choose n := by
    by_cases hk : k ≤ n
    · calc
        _ ≤ H.card.choose k * (U.card-k).choose (n-k) * U.card^k :=
          Nat.mul_le_mul_right _ (union_count U H hH n k)
        _ ≤ H.card.choose k * (U.card.choose n * n^k) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left _ (prescribed_count hn hk)
        _ = _ := by ring
    · have he : bad U H n k = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro J hJ
        obtain ⟨hj,hkJ⟩ := mem_filter.mp hJ
        exact hk ((hkJ.trans (card_le_card inter_subset_left)).trans_eq (mem_powersetCard.mp hj).2)
      simp [he]
  have hm' : (0:ℝ) < U.card := by exact_mod_cast hm
  have hn' : (0:ℝ) < U.card.choose n := by exact_mod_cast Nat.choose_pos hn
  rw [div_pow, ← mul_div_assoc]
  apply (div_le_div_iff₀ hn' (pow_pos hm' k)).mpr
  exact_mod_cast hcount

end DJR
end

/- SampleTail.lean -/
section

/-!
Uniform samples of a fixed size, for the upper bounds (F), (F') and (F'').
For the elementary symmetric mean we use Chebyshev's reversed inequality
on the values and their leave-one-out weights, followed by induction.
-/

open Finset
namespace DJR
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- The exponential form of the binomial union bound (F). -/
theorem sampling_exp_bound (U H : Finset ι) (hH : H ⊆ U) (hm : 0 < U.card)
    (n k : ℕ) (hn : n ≤ U.card) (hk : 0 < k) :
    ((bad U H n k).card : ℝ) / (U.card.choose n : ℝ) ≤
    (Real.exp 1 * ((n:ℝ) / U.card) * H.card / k)^k := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  apply (sampling_bound U H hH hm n k hn).trans
  apply (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div k H.card)
    (by positivity : 0 ≤ ((n:ℝ) / U.card)^k)).trans
  calc
    _ = ((k:ℝ)^k/k.factorial) * (((n:ℝ)/U.card)*H.card/k)^k := by
      rw [div_pow, div_pow, mul_pow, div_pow]
      have hp := pow_pos hk' k
      have hm' : 0 < (U.card:ℝ) := by exact_mod_cast hm
      field_simp
    _ ≤ Real.exp k * (((n:ℝ)/U.card)*H.card/k)^k :=
      mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp k hk'.le k) (by positivity)
    _ = _ := by
      rw [show Real.exp k = Real.exp 1 ^ k by rw [← Real.exp_nat_mul, mul_one], ← mul_pow]
      congr 1
      ring

namespace SymmetricMean

/-- The unnormalized elementary symmetric sum. -/
def mass (U : Finset ι) (b : ι → ℝ) (n : ℕ) : ℝ :=
  ∑ J ∈ U.powersetCard n, ∏ j ∈ J, b j

omit [DecidableEq ι] in
theorem mass_nonneg (U : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ U, 0 ≤ b i) (n : ℕ) :
    0 ≤ mass U b n :=
  sum_nonneg fun _ hJ => prod_nonneg fun i hi => hb i ((mem_powersetCard.mp hJ).1 hi)

theorem split_mass (U : Finset ι) (b : ι → ℝ) (n : ℕ) (i : ι) (hi : i ∈ U) :
    mass U b (n+1) = mass (U.erase i) b (n+1) + b i * mass (U.erase i) b n := by
  have hn : ∀ J ∈ (U.erase i).powersetCard n, i ∉ J :=
    fun _ hJ hii => notMem_erase i U ((mem_powersetCard.mp hJ).1 hii)
  have dis : Disjoint ((U.erase i).powersetCard (n+1))
      (((U.erase i).powersetCard n).image (insert i)) := by
    rw [disjoint_left]
    intro J hJ hj
    obtain ⟨T,_,rfl⟩ := mem_image.mp hj
    exact notMem_erase i U ((mem_powersetCard.mp hJ).1 (mem_insert_self i T))
  have inj : Set.InjOn (insert i) (↑((U.erase i).powersetCard n) : Set (Finset ι)) := by
    intro J hj T ht he
    simpa only [erase_insert (hn J hj), erase_insert (hn T ht)] using
      congrArg (fun A : Finset ι => A.erase i) he
  have hs := powersetCard_succ_insert (notMem_erase i U) n
  rw [insert_erase hi] at hs
  unfold mass
  rw [hs, sum_union dis, sum_image inj, mul_sum]
  exact congrArg (_ + ·) (sum_congr rfl fun J hj => prod_insert (hn J hj))

theorem erase_antivary (U : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ U, 0 ≤ b i) (n : ℕ) :
    AntivaryOn (fun i => mass (U.erase i) b n) b (↑U : Set ι) := by
  intro i hi j hj h
  have hij : i ≠ j := ne_of_apply_ne b h.ne
  cases n with
  | zero => simp [mass]
  | succ n =>
    dsimp only
    rw [split_mass (U.erase j) b n i (mem_erase.mpr ⟨hij,hi⟩),
        split_mass (U.erase i) b n j (mem_erase.mpr ⟨hij.symm,hj⟩),
        erase_right_comm (a := j) (b := i)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right h.le
      (mass_nonneg _ b (fun _ ht => hb _ (mem_erase.mp (mem_erase.mp ht).2).2) n))

theorem sum_erase (U : Finset ι) (b : ι → ℝ) (n : ℕ) :
    ∑ i ∈ U, mass (U.erase i) b n = ((U.card-n:ℕ):ℝ) * mass U b n := by
  have eq (i : ι) : (U.erase i).powersetCard n =
      (U.powersetCard n).filter (fun J => i ∉ J) := by
    ext J
    simp only [mem_powersetCard, mem_filter, subset_iff, mem_erase]
    grind
  unfold mass
  simp_rw [eq, sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  obtain ⟨h1,h2⟩ := mem_powersetCard.mp hJ
  rw [← sum_filter, filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul,
    card_sdiff_of_subset h1, h2]

theorem sum_weighted_erase (U : Finset ι) (b : ι → ℝ) (n : ℕ) (hn : n+1 ≤ U.card) :
    ∑ i ∈ U, b i * mass (U.erase i) b n = ((n+1:ℕ):ℝ) * mass U b (n+1) := by
  calc
    _ = ∑ i ∈ U, (mass U b (n+1) - mass (U.erase i) b (n+1)) := by
      refine sum_congr rfl fun i hi => ?_
      exact eq_sub_of_add_eq' (split_mass U b n i hi).symm
    _ = _ := by
      rw [sum_sub_distrib, sum_erase, sum_const, nsmul_eq_mul, Nat.cast_sub hn]
      ring

theorem mass_bound (U : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ U, 0 ≤ b i)
    (n : ℕ) (hn : n ≤ U.card) :
    mass U b n ≤ U.card.choose n * (((∑ i ∈ U, b i)/U.card)^n:ℝ) := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    have hm : 0 < (U.card:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hn
    have hk : 0 < ((n+1:ℕ):ℝ) := by positivity
    have he : ((U.card.choose (n+1):ℕ):ℝ) * ((n+1:ℕ):ℝ) =
        U.card.choose n * ((U.card - n:ℕ):ℝ) := by exact_mod_cast Nat.choose_succ_right_eq U.card n
    have h := (erase_antivary U b hb n).symm.card_mul_sum_le_sum_mul_sum
    rw [sum_weighted_erase U b n hn, sum_erase] at h
    apply (mul_le_mul_iff_right₀ hm).mp
    apply (mul_le_mul_iff_right₀ hk).mp
    calc
      _ = U.card * (((n+1:ℕ):ℝ) * mass U b (n+1)) := by ring
      _ ≤ _ := h
      _ ≤ (∑ i ∈ U, b i) * (((U.card - n:ℕ):ℝ) *
          (U.card.choose n * (((∑ i ∈ U, b i)/U.card)^n:ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))
          (sum_nonneg hb)
      _ = _ := by
        rw [pow_succ, show ((U.card:ℝ) * (U.card.choose (n+1) *
          (((∑ i ∈ U, b i)/U.card)^n * ((∑ i ∈ U, b i)/U.card)))) =
          (U.card.choose (n+1):ℝ) * ((∑ i ∈ U, b i)/U.card)^n * (∑ i ∈ U, b i) by field_simp]
        linear_combination -(∑ i ∈ U, b i)*(((∑ i ∈ U, b i)/U.card)^n)*he

end SymmetricMean

/-- The without-replacement product mean inequality (F'). -/
theorem sampling_product (U : Finset ι) (b : ι → ℝ) (hb : ∀ i ∈ U, 0 ≤ b i)
    (n : ℕ) (hn : n ≤ U.card) :
    (∑ J ∈ U.powersetCard n, ∏ j ∈ J, b j) / (U.card.choose n:ℝ) ≤
      ((∑ i ∈ U, b i) / U.card)^n := by
  have h : 0 < (U.card.choose n:ℝ) := by exact_mod_cast Nat.choose_pos hn
  rw [div_le_iff₀ h, mul_comm]
  exact SymmetricMean.mass_bound U b hb n hn

/-- The upper tail obtained by tilting the count at 1+τ (F''). -/
theorem sampling_chernoff (U H : Finset ι) (hH : H ⊆ U) (hm : 0 < U.card)
    (n : ℕ) (hn : n ≤ U.card) {τ B : ℝ} (hτ : 0 < τ) :
    (((U.powersetCard n).filter (fun J => (1+τ)*((n:ℝ)/U.card)*H.card + B <
      ((J ∩ H).card:ℝ))).card : ℝ) / (U.card.choose n : ℝ) ≤ Real.exp (-Real.log (1+τ) * B) := by
  have hm' : 0 < (U.card:ℝ) := by exact_mod_cast hm
  have h1 : 0 < 1 + τ := by positivity
  let t := Real.log (1+τ)
  have ht : 0 ≤ t := (Real.log_pos (show 1 < 1+τ by linarith)).le
  have ht' : τ ≤ (1+τ)*t := by
    have aux := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
    rw [Real.log_inv] at aux
    have hh := mul_le_mul_of_nonneg_left aux h1.le
    rw [mul_sub, mul_inv_cancel₀ h1.ne'] at hh
    dsimp [t]
    linarith
  let z := (n:ℝ) / U.card * H.card
  have hz : 0 ≤ z := by unfold z; positivity
  let b := fun i : ι => 1 + (if i ∈ H then τ else 0)
  have hb : ∀ i ∈ U, 0 ≤ b i := by
    intro i _
    unfold b
    split <;> positivity
  have bsum : (∑ i ∈ U, b i) / U.card = τ * H.card / U.card + 1 := by
    unfold b
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hH,
      sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    field_simp
    ring
  have bprod (J : Finset ι) : (∏ i ∈ J, b i) = Real.exp ((J ∩ H).card*t) := by
    have hb' (i : ι) : b i = if i ∈ H then 1+τ else 1 := by
      unfold b
      split <;> simp
    simp_rw [hb']
    rw [prod_ite, prod_const_one, mul_one, filter_mem_eq_inter, prod_const,
      Real.exp_nat_mul, Real.exp_log h1]
  have hbnd := sampling_product U b hb n hn
  rw [bsum] at hbnd
  have hmgf := hbnd.trans (pow_le_pow_left₀ (by positivity)
    (Real.add_one_le_exp (τ * H.card / U.card)) n)
  rw [← Real.exp_nat_mul, show n * (τ * H.card / (U.card:ℝ)) = τ*z by unfold z; ring] at hmgf
  let a := (1+τ)*((n:ℝ)/U.card)*H.card + B
  have hsum : (((U.powersetCard n).filter (fun J => a < ((J ∩ H).card:ℝ))).card:ℝ)
        * Real.exp (a*t) ≤ ∑ J ∈ U.powersetCard n, ∏ j ∈ J, b j := by
    rw [← nsmul_eq_mul, ← sum_const, sum_filter]
    apply sum_le_sum
    intro J _
    rw [bprod]
    split
    · rename_i ha
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha.le ht)
    · exact (Real.exp_pos _).le
  apply (mul_le_mul_iff_left₀ (Real.exp_pos (a*t))).mp
  rw [div_mul_eq_mul_div, ← Real.exp_add]
  refine (div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ (U.card.choose n:ℝ))).trans
      (hmgf.trans (Real.exp_le_exp.mpr ?_))
  have ha : a = (1+τ)*z + B := by unfold a z; ring
  rw [ha]
  change τ*z ≤ -t * B + ((1+τ)*z + B)*t
  linarith [mul_le_mul_of_nonneg_right ht' hz]

/-- A version of (F) at a real threshold, with the exponential rate
made explicit, valid even when the event is empty. -/
theorem sampling_real_bound (U H : Finset ι) (hH : H ⊆ U) (hm : 0 < U.card)
    (n : ℕ) (hn : n ≤ U.card) {B c : ℝ} (hB : 0 < B) (hc : 0 ≤ c)
    (hbase : Real.exp 1 * ((n:ℝ) / U.card) * H.card ≤ Real.exp (-c) * B) :
    (((U.powersetCard n).filter (fun J => B < ((J ∩ H).card:ℝ))).card : ℝ) /
      (U.card.choose n : ℝ) ≤ Real.exp (-c * B) := by
  have hk : 0 < ⌈B⌉₊ := Nat.ceil_pos.mpr hB
  have hb : B ≤ (⌈B⌉₊:ℝ) := Nat.le_ceil _
  have hsub : ((U.powersetCard n).filter (fun J => B < ((J ∩ H).card:ℝ))) ⊆ bad U H n ⌈B⌉₊ := by
    intro J hj
    obtain ⟨hJ,hlt⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hJ,Nat.ceil_le.mpr hlt.le⟩
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
    (by positivity : 0 ≤ (U.card.choose n:ℝ))).trans
      ((sampling_exp_bound U H hH hm n _ hn hk).trans ?_)
  have hbound := (div_le_iff₀ (hB.trans_le hb)).mpr
     (hbase.trans (mul_le_mul_of_nonneg_left hb (Real.exp_pos (-c)).le))
  apply (pow_le_pow_left₀ (by positivity) hbound ⌈B⌉₊).trans
  rw [← Real.exp_nat_mul, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hb hc]

end
end DJR
end

/- SampleTailNet.lean -/
section

/-!
A single exceptional family works for the entire set being covered.
All centres are fixed before sampling, including in the second net,
where the threshold varies with the population count of the centre.
-/

namespace DJR
open Finset
noncomputable section

variable {m n : ℕ}

namespace Mostly
theorem union_finset {σ : Type*} (T : Finset σ) {f : σ → ℝ}
    {R : σ → Finset (Fin m) → Prop} (h : ∀ w ∈ T, Mostly m n (f w) (R w)) :
    Mostly m n (∑ w ∈ T, f w) fun J => ∀ w ∈ T, R w J := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨∅,empty_subset _,by simp,?_⟩
    simp
  | @insert x S hx ih =>
    rw [sum_insert hx]
    have h₁ := h x (mem_insert_self _ _)
    have h₂ := ih (fun w hw => h w (mem_insert_of_mem hw))
    apply (h₁.both h₂).weaken le_rfl
    intro J _ hJ w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact hJ.1
    · exact hJ.2 w hw

theorem union_log {σ : Type*} {R : σ → Finset (Fin m) → Prop}
    (T : Finset σ) (hT : T.Nonempty) {d y : ℝ} (hs : Real.log T.card ≤ d-y)
    (h : ∀ w ∈ T, Mostly m n (Real.exp (-d)) (R w)) :
    Mostly m n (Real.exp (-y)) fun J => ∀ w ∈ T, R w J := by
  apply (union_finset T (f := fun _ => Real.exp (-d)) h).weaken _ (fun _ _ hj => hj)
  rw [sum_const, nsmul_eq_mul]
  have ht : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr hT
  rw [← Real.exp_log ht, ← Real.exp_add, Real.exp_le_exp]
  linarith

end Mostly

/-- Transfer between a population count for the centre and a larger count
for the approximated vector, and between their sample counts. -/
theorem net_transfer (J : Finset (Fin m)) {z w : Fin m → ℂ} {τ u : ℝ}
    (h : dist z w ≤ τ*u) :
    hits J (fun i => ‖z i‖) u ≤ hits J (fun i => ‖w i‖) ((1-τ)*u) ∧
    hits univ (fun i => ‖w i‖) ((1-τ)*u) ≤
      hits univ (fun i => ‖z i‖) ((1-2*τ)*u) := by
  have hcoord (i : Fin m) : |‖z i‖-‖w i‖| ≤ τ*u := by
    have hd := (dist_le_pi_dist z w i).trans h
    rw [dist_eq_norm] at hd
    exact (abs_norm_sub_norm_le _ _).trans hd
  constructor <;> apply Nat.cast_le.mpr <;> apply card_le_card
  · intro i hi
    obtain ⟨hj,hv⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hj,by linarith [(abs_le.mp (hcoord i)).2]⟩
  · intro i hi
    obtain ⟨hj,hv⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hj,by linarith [(abs_le.mp (hcoord i)).1]⟩

theorem mostly_hits (H : Finset (Fin m)) {A α : ℝ}
    (h : ((((univ : Finset (Fin m)).powersetCard n).filter
      (fun J => A < ((J ∩ H).card:ℝ))).card : ℝ) / (m.choose n : ℝ) ≤ α) :
    Mostly m n α fun J => ((J ∩ H).card:ℝ) ≤ A := by
  refine ⟨_,filter_subset _ _,h,?_⟩
  intro J hj hne
  exact le_of_not_gt fun hlt => hne (mem_filter.mpr ⟨hj,hlt⟩)

theorem hits_inter_eq (J : Finset (Fin m)) (w : Fin m → ℂ) (v : ℝ) :
    ((J ∩ (univ.filter fun i => v < ‖w i‖)).card:ℝ) =
      hits J (fun i => ‖w i‖) v := by
  have h : J ∩ (univ.filter fun i => v < ‖w i‖) = J.filter fun i => v < ‖w i‖ := by
    ext i
    simp
  rw [h]
  rfl

/-- The first class in (I). This also gives the hit count for the
large-coordinate step (G) by using the appropriate threshold. -/
theorem net_first (hm : 0 < m) (hn : n ≤ m) {τ u B D h L : ℝ}
    (Z : Set (Fin m → ℂ)) (T : Finset (Fin m → ℂ)) (hT : T.Nonempty)
    (hcov : ∀ z ∈ Z, ∃ w ∈ T, dist z w ≤ τ*u)
    (hB : 0 < B) (hL : 0 ≤ L) (hsize : Real.log T.card ≤ B*L/2-D*h*L)
    (hbase : ∀ w ∈ T, Real.exp 1 * ((n:ℝ)/m) * hits univ (fun i => ‖w i‖) ((1-τ)*u) / B
      ≤ Real.exp (-L/2)) :
    Mostly m n (Real.exp (-D*h*L)) fun J => ∀ z ∈ Z, hits J (fun i => ‖z i‖) u ≤ B := by
  have hsingle (w : Fin m → ℂ) (hw : w ∈ T) :
      Mostly m n (Real.exp (-(B*L/2))) (fun J => hits J (fun i => ‖w i‖) ((1-τ)*u) ≤ B) := by
    let H := univ.filter (fun i => (1-τ)*u < ‖w i‖)
    have hb := (div_le_iff₀ hB).mp (hbase w hw)
    have hup := sampling_real_bound univ H (subset_univ _) (by simpa using hm)
      n (by simpa using hn) hB (show (0:ℝ) ≤ L/2 by linarith)
      (by rw [card_univ, Fintype.card_fin, ← neg_div]; exact hb)
    rw [card_univ, Fintype.card_fin, show -(L/2)*B = -(B*L/2) by ring] at hup
    apply (mostly_hits H hup).weaken le_rfl
    intro J _ hJ
    exact (hits_inter_eq J w ((1-τ)*u)).symm.le.trans hJ
  have hnet := Mostly.union_log T hT hsize hsingle
  rw [show -D*h*L = -(D*h*L) by ring]
  apply hnet.weaken le_rfl
  intro J _ hJ z hz
  obtain ⟨w,hw,hd⟩ := hcov z hz
  exact (net_transfer J hd).1.trans (hJ w hw)

/-- The second class in (I), preserving the leading factor 1+τ. -/
theorem net_second (hm : 0 < m) (hn : n ≤ m) {τ u B D h L : ℝ}
    (Z : Set (Fin m → ℂ)) (T : Finset (Fin m → ℂ)) (hT : T.Nonempty)
    (hcov : ∀ z ∈ Z, ∃ w ∈ T, dist z w ≤ τ*u)
    (hτ : 0 < τ) (hsize : Real.log T.card ≤ Real.log (1+τ)*B-D*h*L) :
    Mostly m n (Real.exp (-D*h*L)) fun J => ∀ z ∈ Z,
      hits J (fun i => ‖z i‖) u ≤ (1+τ)*((n:ℝ)/m)*
        hits univ (fun i => ‖z i‖) ((1-2*τ)*u)+B := by
  have hsingle (w : Fin m → ℂ) (_hw : w ∈ T) :
      Mostly m n (Real.exp (-(Real.log (1+τ)*B))) (fun J =>
        hits J (fun i => ‖w i‖) ((1-τ)*u) ≤ (1+τ)*((n:ℝ)/m)*
          hits univ (fun i => ‖w i‖) ((1-τ)*u)+B) := by
    let H := univ.filter (fun i => (1-τ)*u < ‖w i‖)
    have hup := sampling_chernoff univ H (subset_univ _) (by simpa using hm)
      n (by simpa using hn) (B := B) hτ
    rw [card_univ, Fintype.card_fin, neg_mul] at hup
    apply (mostly_hits H hup).weaken le_rfl
    intro J _ hJ
    exact (hits_inter_eq J w ((1-τ)*u)).symm.le.trans hJ
  have hnet := Mostly.union_log T hT hsize hsingle
  rw [show -D*h*L = -(D*h*L) by ring]
  apply hnet.weaken le_rfl
  intro J _ hJ z hz
  obtain ⟨w,hw,hd⟩ := hcov z hz
  obtain ⟨h₁,h₂⟩ := net_transfer J hd
  exact h₁.trans ((hJ w hw).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₂ (by positivity)) le_rfl))

end
end DJR
end

/- TailApply.lean -/
section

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
end

/- WeightedBandsDual.lean -/
section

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

end
end DJR
end

/- GridApply.lean -/
section

/-! The two one-level estimates in (I), including the choice of constants
which absorbs the size of each of the two intrinsic nets. -/
namespace DJR.GridCosts
open Finset Real
noncomputable section

variable {m n : ℕ} {h L τ ξ p r C₁ C₂ A δ u : ℝ}

def gridBudget (_p _r τ ξ C₁ C₂ : ℝ) : ℝ :=
  max (4 * exp 1 * exp (1/2))
    (max (2 * max (C₁ * gridConstant τ 0) (unionCost τ))
         (max (C₂ * gridConstant τ ξ * weight (2*ξ) 1) (unionCost τ) / log (1+τ)))

theorem gridBudget_pos (p r τ ξ C₁ C₂ : ℝ) : 0 < gridBudget p r τ ξ C₁ C₂ :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem grid_hits (z : Coords m) (hu : 0 < u) (ht' : τ < 1/4) :
    hits univ (fun i => ‖z i‖) ((1-τ)*u) ≤ 4 * (∑ i, ‖z i‖^2) / u^2 := by
  let S := univ.filter fun i => (1-τ)*u < ‖z i‖
  have h1 : (S.card:ℝ) * (u/2)^2 ≤ ∑ i ∈ S, ‖z i‖^2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine Finset.sum_le_sum fun i hi => pow_le_pow_left₀ (by positivity) ?_ 2
    have hi' := (mem_filter.mp hi).2
    linarith [mul_le_mul_of_nonneg_right ht'.le hu.le]
  have h2 : (S.card:ℝ) * (u/2)^2 ≤ ∑ i, ‖z i‖^2 :=
    h1.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun _ _ _ => sq_nonneg _))
  change (S.card:ℝ) ≤ _
  exact (le_div_iff₀ (by positivity : 0 < u^2)).mpr (by linarith)

theorem hits_base (z : Coords m) (hu : 0 < u) (ht' : τ < 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hl : L = log (exp 1 / δ))
    (hh : 1 ≤ h) (hr : 1 < r) (hA : 4 * exp 1 * exp (1/2) ≤ A)
    (hs : ∑ i, ‖z i‖^2 ≤ δ^(-(1/4:ℝ)*(2-r))) (j : ℕ) :
    exp 1 * δ * hits univ (fun i => ‖z i‖) ((1-τ)*u) ≤
      exp (-(L/2)) * (A*((1+(j:ℝ))/u^2+h*1)) := by
  have ha : 0 ≤ A := le_trans (by positivity) hA
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  have hdb := grid_base (show (1/4:ℝ)*(2-r) ≤ 1/2 by linarith) hδ hδ' hl
  rw [← neg_mul, neg_div] at hdb
  have hx : 1/u^2 ≤ (1+(j:ℝ))/u^2+h*1 := by
    exact le_trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (Nat.cast_nonneg j)) (sq_nonneg u))
      (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ exp 1 * δ * (4 * δ^(-(1/4:ℝ)*(2-r)) / u^2) :=
      mul_le_mul_of_nonneg_left ((grid_hits z hu ht').trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs (by norm_num))
          (sq_nonneg _))) (by positivity)
    _ = 4 * exp 1 * (δ * δ^(-(1/4:ℝ)*(2-r))) * (1/u^2) := by ring
    _ ≤ 4 * exp 1 * (exp (1/2) * exp (-(L/2))) * (1/u^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdb (by positivity)) (by positivity)
    _ = exp (-(L/2)) * (4 * exp 1 * exp (1/2) * (1/u^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul hA hx (by positivity) ha) (exp_pos _).le

theorem cost_first {N : ℝ} (j : ℕ)
    (hL : 1 ≤ L) (hh : 1 ≤ h)
    (hA : 2 * max (C₁ * gridConstant τ 0) (unionCost τ) ≤ A)
    (hN : N ≤ C₁ * (gridConstant τ 0 * (1 + (j:ℝ)) * (1/u^2) * L)) :
    N - L/2 * (A*((1+(j:ℝ))/u^2+h*1)) ≤ -(unionCost τ)*h*L := by
  have h1 : C₁ * gridConstant τ 0 ≤ A/2 := by
    linarith [le_max_left (C₁ * gridConstant τ 0) (unionCost τ)]
  have h2 : unionCost τ ≤ A/2 := by
    linarith [le_max_right (C₁ * gridConstant τ 0) (unionCost τ)]
  have hL0 := zero_lt_one.trans_le hL
  have hh0 := zero_lt_one.trans_le hh
  have hx := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1+(j:ℝ))*(1/u^2)*L by positivity)
  have hy := mul_le_mul_of_nonneg_right h2 (show 0 ≤ h*L by positivity)
  rw [show (1+(j:ℝ))/u^2 = (1+j) * (1/u^2) by ring]; linarith

theorem cost_second {N : ℝ} (j : ℕ)
    (hL : 1 ≤ L) (hh : 1 ≤ h) (ht : 0 < τ)
    (hA : max (C₂ * gridConstant τ ξ * weight (2*ξ) 1) (unionCost τ) / log (1+τ) ≤ A)
    (hN : N ≤ C₂ * (gridConstant τ ξ * weight (2*ξ) 1 * (1+(j:ℝ)) * (1/u^2))) :
    N - log (1+τ) * (A*((1+(j:ℝ))/u^2+h*L)) ≤ -(unionCost τ)*h*L := by
  have hm := (div_le_iff₀ (log_pos (show 1 < 1+τ by linarith))).mp hA
  obtain ⟨h1,h2⟩ := max_le_iff.mp hm
  have hL0 := zero_lt_one.trans_le hL
  have hh0 := zero_lt_one.trans_le hh
  have hx := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (1+(j:ℝ))*(1/u^2) by positivity)
  have hy := mul_le_mul_of_nonneg_right h2 (show 0 ≤ h*L by positivity)
  rw [show (1+(j:ℝ))/u^2 = (1+j) * (1/u^2) by ring]; linarith

/-- The two estimates on one mesh level, each one uniform over the class.
The right-hand side in the second class retains the count for z itself. -/
theorem grid_apply (Z₁ Z₂ : Set (Coords m)) (hm : 0 < m) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hl : L = log (exp 1 / ((n:ℝ)/m))) (hh : 1 ≤ h) (_hnh : (n:ℝ) ≤ h^2)
    (_hp : 2 < p) (hr : 1 < r) (_hr2 : r < 2) (ht : 0 < τ) (ht' : τ < 1/4)
    (hx : 0 < ξ) (hc1 : 0 < C₁) (hc2 : 0 < C₂)
    (hA : gridBudget p r τ ξ C₁ C₂ ≤ A) (ha : 0 < A)
    (h1 : netBound Z₁ C₁ 1) (h2 : netBound Z₂ C₂ (((n:ℝ)/m)^ξ))
    (hs : ∀ z ∈ Z₁, ∑ i, ‖z i‖^2 ≤ ((n:ℝ)/m)^(-(1/4:ℝ)*(2-r))) (j : ℕ) :
    (Mostly m n (exp (-(unionCost τ)*h*L)) (fun J => ∀ z ∈ Z₁,
      hits J (fun i => ‖z i‖) (bandScale n τ j) ≤
        A*((1+(j:ℝ))/(bandScale n τ j)^2+h*1))) ∧
    (Mostly m n (exp (-(unionCost τ)*h*L)) (fun J => ∀ z ∈ Z₂,
      hits J (fun i => ‖z i‖) (bandScale n τ j) ≤
        (1+τ)*((n:ℝ)/m)*hits univ (fun i => ‖z i‖) ((1-2*τ)*bandScale n τ j)
          + A*((1+(j:ℝ))/(bandScale n τ j)^2+h*L))) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hδ := div_pos hn0 hm0
  have hδ' : (n:ℝ)/m ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hnm)
  have hL := log_density hδ hδ' hl
  have ht1 : τ ≤ 1 := by linarith
  let u := bandScale n τ j
  have hu : 0 < u := by unfold u bandScale; positivity
  obtain ⟨hA0,hA12⟩ := max_le_iff.mp hA
  obtain ⟨hA1,hA2⟩ := max_le_iff.mp hA12
  constructor
  · obtain ⟨T,hT,hsub,hcard,hcov⟩ := h1 (τ*u) (mul_pos ht hu)
    have hc := grid_first ht ht1 hm0 hn0 rfl hδ' hl j
      (show u = (n:ℝ)^(-(1/2:ℝ))*(1+τ)^j from rfl)
    rw [mul_assoc C₁] at hcard
    have hx' := cost_first j hL hh hA1 (hcard.trans (mul_le_mul_of_nonneg_left hc hc1.le))
    have hh0 : 0 < h := zero_lt_one.trans_le hh
    have hB : 0 < A*((1+(j:ℝ))/u^2+h*1) := by positivity
    apply net_first hm hnm Z₁ T hT hcov hB (by linarith : 0 ≤ L)
    · change log T.card ≤ A*((1+(j:ℝ))/u^2+h*1)*L/2-unionCost τ*h*L
      linarith only [hx']
    · intro z hz
      rw [div_le_iff₀ hB, neg_div]
      exact hits_base z hu ht' hδ hδ' hl hh hr hA0 (hs z (hsub hz)) j
  · obtain ⟨T,hT,_,hcard,hcov⟩ := h2 (τ*u) (mul_pos ht hu)
    have hc := grid_second hx ht ht1 hm0 hn0 rfl hδ' hl j
      (show u = (n:ℝ)^(-(1/2:ℝ))*(1+τ)^j from rfl)
    rw [mul_assoc C₂] at hcard
    have hx' := cost_second j hL hh ht hA2 (hcard.trans (mul_le_mul_of_nonneg_left hc hc2.le))
    apply net_second hm hnm Z₂ T hT hcov ht
    change log T.card ≤ log (1+τ)*(A*((1+(j:ℝ))/u^2+h*L))-unionCost τ*h*L
    linarith only [hx']

end
end DJR.GridCosts
end

/- GridJoin.lean -/
section

/-! Pass from one-level events to a common event for both truncated classes.
The two upper bounds on large coordinates are charged once each. -/

namespace DJR.GridCosts
open Finset Real
noncomputable section
variable {m n : ℕ} {τ ξ A C₁ C₂ b p r h L ℓ : ℝ}

theorem band_cut_le_one (hh : 1 ≤ h) (hl : 1 ≤ ℓ) (hp : 0 < p) (hr : 0 < r) :
    bandCut p r h ℓ ≤ 1 := by
  have hℓ : 0 < ℓ := zero_lt_one.trans_le hl
  have hh' := rpow_le_one_of_one_le_of_nonpos hh (neg_nonpos.mpr (by positivity : 0 ≤ 1/p))
  have hl' := rpow_le_one_of_one_le_of_nonpos hl (neg_nonpos.mpr (by positivity : 0 ≤ 1/r))
  exact (mul_le_of_le_one_left (rpow_pos_of_pos hℓ _).le hh').trans hl'

/-- Combine both uniform grid estimates and both tails with the correct
population-to-sample scaling for every n-subset on the common event. -/
theorem grid_join (Z₁ Z₂ : Set (Coords m)) (hm : 0 < m) (hn : 1 ≤ n) (hnm : n ≤ m)
    (hl : L = log (exp 1 / ((n:ℝ)/m))) (hh : 1 ≤ h) (hnh : (n:ℝ) ≤ h^2)
    (hp : 2 < p) (hr : 1 < r) (hr2 : r < 2) (ht : 0 < τ) (ht' : τ < 1/4)
    (hx : 0 < ξ) (hc1 : 0 < C₁) (hc2 : 0 < C₂)
    (hA : gridBudget p r τ ξ C₁ C₂ ≤ A) (ha : 0 < A)
    (h1 : netBound Z₁ C₁ 1) (h2 : netBound Z₂ C₂ (((n:ℝ)/m)^ξ))
    (hs : ∀ z ∈ Z₁, ∑ i, ‖z i‖^2 ≤ ((n:ℝ)/m)^(-(1/4:ℝ)*(2-r)))
    (htail₁ : Mostly m n (exp (-(unionCost τ)*h*L)) (tailHolds Z₁ 1 A b p r h))
    (htail₂ : Mostly m n (exp (-(unionCost τ)*h*L)) (tailHolds Z₂ L A b p r h)) :
    Mostly m n (rate m n h 1) fun J =>
      (∀ z ∈ Z₁, BandGood J (fun i => ‖z i‖) p r h 1 τ A 0 (b^r*A^(1-r/p))) ∧
      (∀ z ∈ Z₂, BandGood J (fun i => ‖z i‖) p r h L τ A
        ((1+τ)*((J.card:ℝ)/m)) (b^r*A^(1-r/p))) := by
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := zero_lt_one.trans_le hn1
  have hL := log_density (div_pos hn0 hm0) ((div_le_one hm0).mpr (by exact_mod_cast hnm)) hl
  obtain ⟨N,hN,hcost⟩ := layer_count ht hh hL hnh hn1
  have hi := grid_apply Z₁ Z₂ hm hn hnm hl hh hnh hp hr hr2 ht ht' hx hc1 hc2 hA ha h1 h2 hs
  have hp0 : 0 < p := by linarith
  have hr0 : 0 < r := by linarith
  have hi₁ : ∀ j, bandScale n τ j < bandCut p r h 1 → j < N :=
    fun j hj => hN j (hj.trans_le (band_cut_le_one hh le_rfl hp0 hr0))
  have hi₂ : ∀ j, bandScale n τ j < bandCut p r h L → j < N :=
    fun j hj => hN j (hj.trans_le (band_cut_le_one hh hL hp0 hr0))
  have hg₁ := Mostly.all_grid (exp_pos _).le hi₁ (fun j _ => (hi j).1)
  have hg₂ := Mostly.all_grid (exp_pos _).le hi₂ (fun j _ => (hi j).2)
  apply ((hg₁.both hg₂).both (htail₁.both htail₂)).weaken
  · unfold rate
    rw [← hl]
    exact le_trans (le_of_eq (by ring)) hcost
  · intro J hJ hboth
    obtain ⟨⟨hg1,hg2⟩,ht1,ht2⟩ := hboth
    constructor
    · intro z hz
      refine ⟨?_, ht1 z hz⟩
      rw [hJ]
      intro j hj
      rw [zero_mul, zero_add]
      exact hg1 j hj z hz
    · intro z hz
      refine ⟨?_, ht2 z hz⟩
      rw [hJ]
      exact fun j hj => hg2 j hj z hz

end
end DJR.GridCosts
end

/- Upper.lean -/
section

/-!
The upper concentration theorem (A). Only the existence of suitable constants
for the two analytic nets is used before the system and its size are fixed.
All samples are drawn without replacement. The exceptional family constructed
by grid_join is chosen before the dual input and controls every complex vector.
-/
namespace DJR
open MeasureTheory Finset Real GridCosts
noncomputable section
universe v

variable {p r s b ε τ : ℝ} {m n : ℕ} {Ω : Type v} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Fin m → Ω → ℂ}

def corr (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (f : Ω → ℂ) : Coords m :=
  fun i => ∫ x, f x * star (φ i x) ∂μ

def unitDual (μ : Measure Ω) (r : ℝ) (f : Ω → ℂ) : Prop :=
  MemLp f (ENNReal.ofReal r) μ ∧ (∫ x, ‖f x‖^r ∂μ) ≤ 1

def firstClass (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (r δ : ℝ) :=
  {f : Ω → ℂ | unitDual μ r f ∧ ∑ i, ‖corr μ φ f i‖^2 ≤ δ^(-(1/4:ℝ)*(2-r))}

def secondClass (μ : Measure Ω) (r s δ : ℝ) :=
  {f : Ω → ℂ | unitDual μ r f ∧ MemLp f (ENNReal.ofReal s) μ ∧
    (∫ x, ‖f x‖^s ∂μ) ≤ (δ^((r-s)/(4*s))) ^ s}

theorem two_parts {δ : ℝ} (sys : System μ φ b) (hb : 1 ≤ b)
    (hpr : p.HolderConjugate r) (hp : 2 < p) (hs : 1 < s) (hsr : s < r)
    (hd : 0 < δ) (f : Ω → ℂ) (hf : unitDual μ r f) :
    ∃ f₁ ∈ firstClass μ φ r δ, ∃ f₂ ∈ secondClass μ r s δ,
      corr μ φ f = corr μ φ f₁ + corr μ φ f₂ := by
  obtain ⟨f₁,f₂,rfl,h₁,h₁',h₂,h₂',hcost,hs₂,hmass⟩ :=
    dual_truncate sys hb hpr hp hs hsr hd f hf.1 hf.2
  exact ⟨f₁, ⟨⟨h₁,h₁'⟩,hcost⟩,f₂,⟨⟨h₂,h₂'⟩,hs₂,hmass⟩,
    funext (coord_add sys (Real.holderConjugate_iff.mp hpr.symm).1.le h₁ h₂)⟩

theorem image_small (sys : System μ φ b) (hb : 1 ≤ b) (hpr : p.HolderConjugate r)
    (hp : 2 < p) (Z : Set (Ω → ℂ)) (hz : ∀ f ∈ Z, unitDual μ r f) :
    smallSets (corr μ φ '' Z) b p r := by
  apply smallSets_of_dual sys hb hpr hp
  rintro _ ⟨f,hf,rfl⟩
  exact ⟨f,(hz f hf).1,(hz f hf).2,rfl⟩

/-- An admissible bound on the full system suffices. c=1 can be fixed because
the additive constant is allowed to depend on the relative tolerance. -/
theorem upper_uniform (hp : 2 < p) (hb : 1 ≤ b) (he : 0 < ε) (he' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : Type v} [MeasurableSpace X] {ν : Measure X}
      [IsProbabilityMeasure ν] {M : ℕ} {ψ : Fin M → X → ℂ}, System ν ψ b → Upper ν ψ p ε C 1 := by
  let r := Real.conjExponent p
  have hpr : p.HolderConjugate r := Real.HolderConjugate.conjExponent (by linarith)
  have hr : 1 < r := (Real.holderConjugate_iff.mp hpr.symm).1
  have hr2 : r < 2 := by
    rw [hpr.conjugate_eq, div_lt_iff₀ hpr.sub_one_pos]
    linarith
  let s := (1+r)/2
  have hs : 1 < s := by unfold s; linarith
  have hsr : s < r := by unfold s; linarith
  let ξ := (r-s)/(4*s)
  have hx : 0 < ξ := div_pos (by linarith) (by linarith)
  obtain ⟨τ,ht,ht',hmesh⟩ := band_tau hr.le he he'
  obtain ⟨C₁,hc1,net1⟩ := AnalyticCover.net.{v} hr hb
  obtain ⟨C₂,hc2,net2⟩ := AnalyticCover.net.{v} hs hb
  let A := max (gridBudget p r τ ξ C₁ C₂) (tailBudget p r b τ ξ C₁ C₂)
  have hga : gridBudget p r τ ξ C₁ C₂ ≤ A := le_max_left _ _
  have hta : tailBudget p r b τ ξ C₁ C₂ ≤ A := le_max_right _ _
  have ha : 0 < A := (gridBudget_pos ..).trans_le hga
  have hb0 : 0 < b := by linarith
  let D := b^r*A^(1-r/p)
  have hD : 0 ≤ D := by unfold D; positivity
  have hE := bandError_pos ht hpr.symm.pos ha.le hD
  refine ⟨bandError τ r A D,hE,?_⟩
  intro X inst ν prob M ψ sys K hk hK n hn hnm h hlo _hhi
  have hm : 0 < M := hn.trans hnm
  have hmr : 0 < (M:ℝ) := by exact_mod_cast hm
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 := zero_lt_one.trans_le hnr
  have hh : 1 ≤ h := (Real.one_le_sqrt.mpr hnr).trans hlo
  have hnh : (n:ℝ) ≤ h^2 := (Real.sqrt_le_iff.mp hlo).2
  let δ := (n:ℝ)/M
  let L := Real.log (Real.exp 1 / δ)
  have hd : 0 < δ := div_pos hn0 hmr
  have hd' : δ ≤ 1 := (div_le_one hmr).mpr (by exact_mod_cast hnm)
  have hl : 0 < L := zero_lt_one.trans_le (log_density hd hd' rfl)
  let W₁ := firstClass ν ψ r δ
  let W₂ := secondClass ν r s δ
  let Z₁ := corr ν ψ '' W₁
  let Z₂ := corr ν ψ '' W₂
  have hsplit := two_parts sys hb hpr hp hs hsr hd
  have hzero : unitDual ν r 0 := by
    refine ⟨MemLp.zero,?_⟩
    simp [Real.zero_rpow hpr.symm.ne_zero]
  obtain ⟨f₁,hf₁,f₂,hf₂,_⟩ := hsplit 0 hzero
  have h1 : netBound Z₁ C₁ 1 := net1 hm sys (Z := W₁) ⟨f₁,hf₁⟩ zero_lt_one
    (fun _ hF => ⟨hF.1.1, by rw [Real.one_rpow]; exact hF.1.2⟩)
  have h2 : netBound Z₂ C₂ (δ^ξ) := net2 hm sys (Z := W₂) ⟨f₂,hf₂⟩
    (Real.rpow_pos_of_pos hd ξ) (fun _ hF => hF.2)
  have hz1 := image_small sys hb hpr hp W₁ (fun _ hF => hF.1)
  have hz2 := image_small sys hb hpr hp W₂ (fun _ hF => hF.1)
  have hs1 : ∀ z ∈ Z₁, ∑ i, ‖z i‖^2 ≤ δ^(-(1/4:ℝ)*(2-r)) := by
    rintro _ ⟨_,hF,rfl⟩
    exact hF.2
  obtain ⟨top1,top2⟩ := both_tails Z₁ Z₂ hm hn hnm (L := L) rfl hh hnh hp hr hr2
    hb0 ht ht' hx hc1 hc2 hta ha h1 h2 hz1 hz2
  have hevent := grid_join Z₁ Z₂ hm hn hnm (L := L) rfl hh hnh hp hr hr2 ht ht' hx
    hc1 hc2 hga ha h1 h2 hs1 top1 top2
  apply hevent.weaken le_rfl
  intro J hJ hall
  apply (bound_iff_dual sys hpr (by positivity)).mpr
  intro f hf hf'
  obtain ⟨g,hg,k,hk',hsum⟩ := hsplit f ⟨hf,hf'⟩
  have hpop := (bound_iff_dual sys hpr hk).mp hK k hk'.1.1 hk'.1.2
  rw [card_univ, Fintype.card_fin] at hpop
  have hlow := hall.1 _ ⟨g,hg,rfl⟩
  have hhigh := hall.2 _ ⟨k,hk',rfl⟩
  have hfinal := weighted_dual J _ _ _ (by rwa [hJ]) hmr hp hpr.conjugate_eq
    (zero_lt_one.trans_le hh) hl (by rwa [hJ]) ha.le hD ht ht' hmesh hsum hpop hlow hhigh
  rw [hJ] at hfinal ⊢
  exact hfinal

end
end DJR
end

/- DJRInterpolationLeast.lean -/
section

/-! Existence and exact interpretation of the least normalized constant. -/

namespace DJR.Interpolation
open MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {m : ℕ} {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)} {p b K K' : ℝ}

/-- Fixed coefficient tests define closed inequalities in the candidate bound.
Taking their intersection does not require a countability assumption. -/
theorem closed_constants (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (J : Finset (Fin m))
    (hp : 0 ≤ p) : IsClosed {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k} := by
  let I (a : Fin m → ℂ) := ∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ
  let R (a : Fin m → ℂ) (k : ℝ) :=
    (k * (J.card : ℝ)^(1/2-1/p))^p * (∑ i ∈ J, ‖a i‖ ^ p)
  have hs : {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k} =
      Set.Ici 0 ∩ ⋂ (a : Fin m → ℂ), {k : ℝ | I a ≤ R a k} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici, Set.mem_iInter]
    rfl
  rw [hs]
  apply isClosed_Ici.inter
  apply isClosed_iInter
  intro a
  exact isClosed_le continuous_const (show Continuous (R a) by unfold R; fun_prop)

theorem bound_mono (hp : 0 ≤ p) (hk : 0 ≤ K) (h : Bound μ φ J p K)
    (hkk : K ≤ K') : Bound μ φ J p K' := by
  intro a
  refine (h a).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.rpow_le_rpow (by positivity) _ hp
  exact mul_le_mul_of_nonneg_right hkk (by positivity)

/-- The least positive-test bound is attained. -/
theorem exists_isKStar [IsProbabilityMeasure μ] (hp : 2 ≤ p) (hb : 1 ≤ b)
    (hJ : J.Nonempty) (hφ : System μ φ b) : ∃ K, IsKStar μ φ J p K := by
  let s := {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k}
  have hb0 := zero_le_one.trans hb
  have hs : s.Nonempty := ⟨_, by positivity, cap hp hb hJ hφ.measurable hφ.bounded hφ.ortho⟩
  have lower : BddBelow s := ⟨0, fun _ h => h.1⟩
  have cs : IsClosed s := closed_constants μ φ J (by linarith)
  exact ⟨sInf s, cs.csInf_mem hs lower, fun _ h => csInf_le lower h⟩

/-- This equivalence allows either a predicate of bounds or comparison of constants. -/
theorem isKStar_le_iff (hp : 0 ≤ p) (hK : IsKStar μ φ J p K) (hk : 0 ≤ K') :
    K ≤ K' ↔ Bound μ φ J p K' :=
  ⟨bound_mono hp hK.1.1 hK.1.2, fun h => hK.2 ⟨hk,h⟩⟩

theorem isKStar_bounds [IsProbabilityMeasure μ] (hp : 2 ≤ p) (hb : 1 ≤ b)
    (hJ : J.Nonempty) (hφ : System μ φ b) (hK : IsKStar μ φ J p K) :
    1 ≤ K ∧ K ≤ b^(1-2/p)*(J.card : ℝ)^((1-2/p)/2) := by
  have hb0 := zero_le_one.trans hb
  exact ⟨one_le hp hb hJ hφ.measurable hφ.bounded hφ.ortho hK.1.2 hK.1.1,
    hK.2 ⟨by positivity, cap hp hb hJ hφ.measurable hφ.bounded hφ.ortho⟩⟩

end DJR.Interpolation
end

/- DJRInterpolationActual.lean -/
section

/-! The numerical normalized restriction constant and the exact probability of
its upper-tail event under sampling without replacement. -/

open MeasureTheory Finset
namespace DJR
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

def kStar (μ : Measure Ω) (φ : Fin m → Ω → ℂ) (J : Finset (Fin m)) (p : ℝ) : ℝ :=
  sInf {k : ℝ | 0 ≤ k ∧ Bound μ φ J p k}

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {φ : Fin m → Ω → ℂ}
  {J : Finset (Fin m)} {p b C c ε : ℝ}

/-- The infimum used in the numerical definition is the least admissible bound. -/
theorem kStar_isLeast (hp : 2 ≤ p) (hb : 1 ≤ b) (hJ : J.Nonempty) (hφ : System μ φ b) :
    IsKStar μ φ J p (kStar μ φ J p) := by
  obtain ⟨k,hk⟩ := Interpolation.exists_isKStar hp hb hJ hφ
  have heq : kStar μ φ J p = k := hk.csInf_eq
  rwa [heq]

theorem kStar_bounds (hp : 2 ≤ p) (hb : 1 ≤ b) (hJ : J.Nonempty) (hφ : System μ φ b) :
    1 ≤ kStar μ φ J p ∧ kStar μ φ J p ≤ b^(1-2/p)*(J.card : ℝ)^((1-2/p)/2) :=
  Interpolation.isKStar_bounds hp hb hJ hφ (kStar_isLeast hp hb hJ hφ)

/-- A true upper tail expressed solely via the cardinality of the exceptional
family, from the corresponding bound on coefficient tests. -/
theorem true_upper_tail (hp : 2 ≤ p) (hb : 1 ≤ b) (hφ : System μ φ b)
    (he : 0 < ε) (hC : 0 < C) (hu : Upper μ φ p ε C c)
    {n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) {h : ℝ} (hlo : Real.sqrt n ≤ h) (hhi : h ≤ n) :
    ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
       (1+ε)*Real.sqrt ((n:ℝ)/m)*kStar μ φ univ p + C*(h/Real.sqrt n)^(1-2/p) <
         kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
      Real.exp (-c * h * Real.log (Real.exp 1 / ((n:ℝ) / m))) := by
  have hm : (univ : Finset (Fin m)).Nonempty := by
    rw [← card_pos, card_univ, Fintype.card_fin]
    exact hn.trans hnm
  have hK := kStar_isLeast hp hb hm hφ
  have hK0 := hK.1.1
  have hh : 0 ≤ h := (Real.sqrt_nonneg _).trans hlo
  obtain ⟨E,_,hed,hgood⟩ := hu _ hK0 hK.1.2 n hn hnm h hlo hhi
  refine le_trans ?_ hed
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro J hJ
  obtain ⟨hsub,hbad⟩ := mem_filter.mp hJ
  have hJne : J.Nonempty := by
    rw [← card_pos, (mem_powersetCard.mp hsub).2]
    exact hn
  by_contra hnot
  have hKJ := kStar_isLeast hp hb hJne hφ
  exact (not_lt.mpr (hKJ.2 ⟨by positivity, hgood J hsub hnot⟩)) hbad

end
end DJR
end

/- DJRCorollaryScale.lean -/
section

/-! Quantitative constants in passing from the upper tail to the selection
conjecture. The endpoint q = p needs no lower growth condition on K. -/

open Finset MeasureTheory
namespace DJR.Selection
noncomputable section

variable {p q b K C c : ℝ} {m n : ℕ}

/-- Coarse cap on any admissible minimum, including small m. -/
theorem cap_scale {x : ℝ} (hb : 1 ≤ b) (hx : 1 ≤ x) (hq : 2 ≤ q) :
    b^(1-2/q) * x^((1-2/q)/2) ≤ b * Real.sqrt x := by
  have hb0 : 0 < b := by linarith
  have hq0 : 0 < q := by linarith
  have ht : 0 ≤ 2/q := by positivity
  rw [Real.sqrt_eq_rpow]
  exact mul_le_mul ((Real.rpow_le_rpow_of_exponent_le hb
    (show 1-2/q ≤ 1 by linarith)).trans_eq (Real.rpow_one _))
    (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity) hb0.le

/-- A uniform range for the real target size. -/
theorem size_range (hm : 1 ≤ m) (hb : 1 ≤ b) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hK : 1 ≤ K) (hcap : K ≤ b^(1-2/q) * (m:ℝ)^((1-2/q)/2)) :
    (b^2)⁻¹ ≤ targetSize m q p K ∧ targetSize m q p K ≤ (m:ℝ) := by
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hm0 : 0 < (m:ℝ) := by linarith
  have hb0 : 0 < b := by linarith
  have hK0 : 0 < K := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q/p ≤ 1 := (div_le_one hp0).mpr hpq
  have hb2 : 1 ≤ b^2 := by nlinarith
  have hK2 : 1 ≤ K^2 := by nlinarith
  have hK2' : K^2 ≤ b^2*m := by
    have hu := pow_le_pow_left₀ hK0.le (hcap.trans (cap_scale hb hm1 hq)) 2
    rwa [mul_pow, Real.sq_sqrt hm0.le] at hu
  have hl : (b^2)⁻¹ ≤ (m:ℝ)/K^2 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (m:ℝ)]
    exact hK2'
  have hu : (m:ℝ)/K^2 ≤ m := div_le_self hm0.le hK2
  unfold targetSize
  constructor
  · have hbi : (b^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb2
    exact (le_trans (le_of_eq (Real.rpow_one _).symm)
      (Real.rpow_le_rpow_of_exponent_ge (by positivity) hbi hq1)).trans
      (Real.rpow_le_rpow (by positivity) hl (by positivity))
  · exact (Real.rpow_le_rpow (by positivity) hu (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le hm1 hq1).trans_eq (Real.rpow_one _))

theorem scale_identity {M K a : ℝ} (hM : 0 < M) (hK : 0 < K) (b : ℝ) :
    Real.sqrt (((M/K^2)^a)/M) * (b^(1-a)*M^((1-a)/2)*K^a) = b^(1-a) := by
  have he : Real.sqrt ((M/K^2)^a) = (Real.sqrt M)^a / K^a := by
    calc
      _ = (Real.sqrt (M/K^2))^a := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
            ← Real.rpow_mul (by positivity), mul_comm a]
      _ = _ := by rw [Real.sqrt_div hM.le, Real.sqrt_sq hK.le,
                       Real.div_rpow (Real.sqrt_nonneg _) hK.le]
  have hpow : (Real.sqrt M)^a*M^((1-a)/2) = Real.sqrt M := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hM.le, ← Real.rpow_add hM]
    congr 1
    ring
  rw [Real.sqrt_div (by positivity), he]
  calc
    _ = b^(1-a) * ((Real.sqrt M)^a*M^((1-a)/2)) / Real.sqrt M := by
      field_simp
    _ = _ := by rw [hpow, mul_div_cancel_right₀ _ (by positivity)]

theorem selection_scale (hm : 1 ≤ m) (hb : 1 ≤ b) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hK : 1 ≤ K) (hn : (n:ℝ) ≤ targetSize m q p K) :
    Real.sqrt ((n:ℝ)/m) * (b^(1-q/p)*(m:ℝ)^((1-q/p)/2)*K^(q/p)) ≤ b := by
  have hb0 : 0 < b := by linarith
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hK0 : 0 < K := by linarith
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  have hqm := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hn hm0.le)
  apply (mul_le_mul_of_nonneg_right hqm (by positivity :
    0 ≤ b^(1-q/p)*(m:ℝ)^((1-q/p)/2)*K^(q/p))).trans
  rw [targetSize, scale_identity hm0 hK0]
  exact (Real.rpow_le_rpow_of_exponent_le hb (sub_le_self _ (by positivity))).trans_eq
    (Real.rpow_one _)

theorem rate_lt_one (hm : n ≤ m) (hn : 1 ≤ n) (hc : 0 < c) :
    rate m n (Real.sqrt n) c < 1 := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hd : (n:ℝ)/m ≤ 1 := (div_le_one hm0).mpr (by exact_mod_cast hm)
  have hl := Real.log_pos ((one_lt_div (div_pos hn0 hm0)).mpr
      (hd.trans_lt (Real.one_lt_exp_iff.mpr zero_lt_one)))
  unfold rate
  rw [Real.exp_lt_one_iff, neg_mul, neg_mul]
  exact neg_neg_of_pos (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)}

theorem enlarge_bound {K' : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K) (hle : K ≤ K')
    (w : Bound μ φ J p K) : Bound μ φ J p K' := by
  intro a
  exact (w a).trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hle (by positivity)) hp) (by positivity))

/-- At h = √n the additive error is C. -/
theorem at_sqrt (hb : 1 ≤ b) (hp : 2 < p) (hC : 0 < C) (hc : 0 < c)
    (hA : Upper μ φ p (1/2) C c)
    (hK : 0 ≤ K) (hbound : Bound μ φ univ p K)
    (hn : 1 ≤ n) (hm : n ≤ m) (hscale : Real.sqrt ((n:ℝ)/m) * K ≤ b) :
    ∃ J : Finset (Fin m), J.card = n ∧ Bound μ φ J p (C + 2*b) := by
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hle : Real.sqrt (n:ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (.inr hn1)
  have h := hA K hK hbound n hn hm (Real.sqrt n) le_rfl hle
  obtain ⟨J,hcard,hJ⟩ := Mostly.exists_good hm (rate_lt_one hm hn hc) h
  rw [div_self (Real.sqrt_pos_of_pos hn0).ne', Real.one_rpow, mul_one] at hJ
  exact ⟨J,hcard,enlarge_bound (by linarith) (by positivity) (by linarith) hJ⟩

end
end DJR.Selection
end

/- DJRCorollary.lean -/
section

/-! Deduce the normalized selection conclusion (including q = p)
from (A) at ε = 1/2, h = √n. No asymptotic threshold is required. -/

open Finset MeasureTheory
namespace DJR
open Selection
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} {φ : Fin m → Ω → ℂ} {p q b K C c : ℝ}

/-- The upper-tail estimate specializes to *every* positive integer size
up to the predicted scale. The failure exponent keeps the density factor. -/
theorem mostly_selection_of_upper (hp : 2 < p) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hb : 1 ≤ b) (hm : 1 ≤ m) (hC : 0 < C)
    (sys : System μ φ b) (hK : IsKStar μ φ univ q K) (hA : Upper μ φ p (1/2) C c)
    {n : ℕ} (hn : 1 ≤ n) (ht : (n:ℝ) ≤ targetSize m q p K) :
    Mostly m n (rate m n (Real.sqrt n) c) fun J => Bound μ φ J p (C + 2*b) := by
  have hb0 : 0 < b := by linarith
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hK0 : 0 ≤ K := hK.1.1
  have hK1 := Interpolation.one_le hq hb hu sys.measurable sys.bounded sys.ortho hK.1.2 hK0
  have hcap := hK.2 ⟨by positivity, Interpolation.cap hq hb hu sys.measurable sys.bounded sys.ortho⟩
  rw [card_univ, Fintype.card_fin] at hcap
  have hnm : n ≤ m := by exact_mod_cast ht.trans (size_range hm hb hq hpq hK1 hcap).2
  have hpop := Interpolation.interpolate hpq hq hb hu sys.measurable sys.bounded hK.1.2 hK0
  rw [card_univ, Fintype.card_fin] at hpop
  have hscale := selection_scale hm hb hq hpq hK1 ht
  have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := by linarith
  have hle : Real.sqrt (n:ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (.inr hn1)
  have h := hA _ (by positivity) hpop n hn hnm (Real.sqrt n) le_rfl hle
  rw [div_self (Real.sqrt_pos_of_pos hn0).ne', Real.one_rpow, mul_one] at h
  exact h.weaken le_rfl fun _ _ hJ => enlarge_bound (by linarith) (by positivity) (by linarith) hJ

/-- Quantitative selection, including all small systems and q = p.
The integer rounding costs at most a factor two when the target is at
least one. Smaller targets are treated by a singleton. -/
theorem selection_of_upper (hp : 2 < p) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hb : 1 ≤ b) (hm : 1 ≤ m) (hC : 0 < C) (hc : 0 < c)
    (sys : System μ φ b) (hK : IsKStar μ φ univ q K) (hA : Upper μ φ p (1/2) C c) :
    ∃ J : Finset (Fin m), J.Nonempty ∧
      (2*b^2)⁻¹ * targetSize m q p K ≤ (J.card:ℝ) ∧
      (J.card:ℝ) ≤ (1+b^2)*targetSize m q p K ∧
      Bound μ φ J p (C+2*b) := by
  have hb0 : 0 < b := by linarith
  have hb2 : 1 ≤ b^2 := by nlinarith
  let i : Fin m := ⟨0,hm⟩
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨i, mem_univ _⟩
  have hK1 := Interpolation.one_le hq hb hu sys.measurable sys.bounded sys.ortho hK.1.2 hK.1.1
  have hcap := hK.2 ⟨by positivity, Interpolation.cap hq hb hu sys.measurable sys.bounded sys.ortho⟩
  rw [card_univ, Fintype.card_fin] at hcap
  let t := targetSize m q p K
  obtain ⟨htlo,hthi⟩ : (b^2)⁻¹ ≤ t ∧ t ≤ m := size_range hm hb hq hpq hK1 hcap
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htlo
  by_cases ht : 1 ≤ t
  · let n := ⌊t⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by simpa using ht)
    have hnt : (n:ℝ) ≤ t := Nat.floor_le ht0.le
    have hnm : n ≤ m := by exact_mod_cast hnt.trans hthi
    obtain ⟨J,hcard,hbound⟩ := Mostly.exists_good hnm (rate_lt_one hnm hn hc)
      (mostly_selection_of_upper hp hq hpq hb hm hC sys hK hA hn hnt)
    have hn1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hlt : t < (n:ℝ)+1 := Nat.lt_floor_add_one t
    refine ⟨J, card_pos.mp (by omega), ?_, ?_, hbound⟩
    · rw [hcard, inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hb2 (by positivity : 0 ≤ (n:ℝ))]
    · rw [hcard]
      exact hnt.trans (le_mul_of_one_le_left ht0.le (by linarith))
  · have hs : ({i} : Finset (Fin m)).Nonempty := singleton_nonempty i
    have hsbound := Interpolation.cap hp.le hb hs sys.measurable sys.bounded sys.ortho
    rw [card_singleton, Nat.cast_one, Real.one_rpow, mul_one] at hsbound
    refine ⟨{i},hs, ?_, ?_, enlarge_bound (by linarith) (by positivity) ?_ hsbound⟩
    · rw [card_singleton, Nat.cast_one, inv_mul_le_iff₀ (by positivity)]
      linarith
    · rw [card_singleton, Nat.cast_one]
      have hbt : 1 ≤ b^2 * t := by
        rw [← one_div, div_le_iff₀ (by positivity), mul_comm] at htlo
        exact htlo
      nlinarith
    · have hq0 : 0 < p := by linarith
      have h := (Real.rpow_le_rpow_of_exponent_le hb
        (show 1-2/p ≤ 1 by exact sub_le_self _ (by positivity))).trans_eq (Real.rpow_one _)
      linarith


end
end DJR
end

/- Selection.lean -/
section

/-!
Main statements. The ordering of the quantifiers is important: C is fixed
before the probability space, system, sample size and deviation parameter.
The numerical constant kStar is defined using all complex coefficient
vectors. Theorem kStar_isLeast justifies the infimum in its definition.
-/
open MeasureTheory Finset
open scoped Classical
namespace DJR
noncomputable section
universe v

/-- Theorem (A), with c = 1 allowed by the choice of the additive constant.
The numerator counts failing sets, not failing coefficient vectors. -/
theorem concentration {p b ε : ℝ} (hp : 2 < p) (hb : 1 ≤ b) (he : 0 < ε) (he' : ε < 1) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ} (φ : Fin m → Ω → ℂ), System μ φ b →
    ∀ n : ℕ, 1 ≤ n → n ≤ m → ∀ h : ℝ, Real.sqrt n ≤ h → h ≤ n →
      ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
        (1+ε)*Real.sqrt ((n:ℝ)/m)*kStar μ φ univ p + C*(h/Real.sqrt n)^(1-2/p) <
          kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
      Real.exp (-h * Real.log (Real.exp 1 / ((n:ℝ) / m))) := by
  obtain ⟨C,hC,ha⟩ := upper_uniform.{v} hp hb he he'
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ m φ sys n hn hnm h hlo hhi
  simpa only [neg_one_mul] using true_upper_tail hp.le hb sys he hC (ha sys) hn hnm hlo hhi

/-- A uniform choice of constants for all 2 ≤ q ≤ p, including q = p.
The lower and upper size constants are explicit, even when the nominal
sample size is less than one. -/
theorem selection_endpoint {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 2 ≤ q → q ≤ p →
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ, System μ φ b →
      ∃ J : Finset (Fin m), J.Nonempty ∧
        (2*b^2)⁻¹ * ((m:ℝ)/(kStar μ φ univ q)^2)^(q/p) ≤ (J.card:ℝ) ∧
        (J.card:ℝ) ≤ (1+b^2)*((m:ℝ)/(kStar μ φ univ q)^2)^(q/p) ∧
        kStar μ φ J p ≤ C := by
  obtain ⟨C,hC,ha⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ)<1/2) (by norm_num)
  have hC' : 0 < C+2*b := by linarith
  refine ⟨C+2*b,hC',?_⟩
  intro q hq hpq Ω _ μ _ m hm φ sys
  have hU : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨J,hJ,hlo,hhi,hK⟩ := selection_of_upper hp hq hpq hb hm hC zero_lt_one sys
    (kStar_isLeast hq hb hU sys) (ha sys)
  exact ⟨J,hJ,hlo,hhi,(kStar_isLeast hp.le hb hJ sys).2 ⟨hC'.le,hK⟩⟩

/-- Demeter--Jung--Ryou, Conjecture 4.2 in arXiv:2411.04248v1, page 15.
This statement spells out the system hypotheses and the size bounds.
Indexing by Fin m is an enumeration of the finite orthonormal family. -/
theorem conjecture_4_2 {q p b : ℝ} (hq : 2 ≤ q) (hqp : q < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ,
      (∀ i, AEStronglyMeasurable (φ i) μ) →
      (∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) →
      (∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0) →
      ∃ J : Finset (Fin m), J.Nonempty ∧
        (2*b^2)⁻¹ * ((m:ℝ)/(kStar μ φ univ q)^2)^(q/p) ≤ (J.card:ℝ) ∧
        (J.card:ℝ) ≤ (1+b^2)*((m:ℝ)/(kStar μ φ univ q)^2)^(q/p) ∧
        kStar μ φ J p ≤ C := by
  obtain ⟨C,hC,h⟩ := selection_endpoint.{v} (hq.trans_lt hqp) hb
  refine ⟨C,hC,?_⟩
  intro Ω _ μ _ m hm φ hφ hbound horth
  exact h q hq hqp.le μ hm φ ⟨hφ,hbound,horth⟩

end
end DJR
end

/- DJRInterpolationNorm.lean -/
section

/-! A reader-facing characterization of the restriction constant. The
coefficient functions here have domain the chosen subsystem itself. The two
norms are Mathlib's lpNorm on the probability space and on counting measure.
We supply MemLp certificates so there is no appeal to a default value of a
norm outside its domain. -/
open MeasureTheory
namespace DJR
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {m : ℕ} {φ : Fin m → Ω → ℂ} {J : Finset (Fin m)} {p b K : ℝ}

/-- The synthesis of each finite coefficient vector belongs to the asserted
space, even before applying the restriction bound. -/
theorem synthesis_memLp (hφ : System μ φ b) (a : J → ℂ) :
    MemLp (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (fun x => ∑ i : J, a i * φ i x) μ :=
    Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
      aestronglyMeasurable_const.mul (hφ.measurable i)
  apply MemLp.of_bound hm (∑ i : J, ‖a i‖ * b)
  filter_upwards [ae_all_iff.mpr hφ.bounded] with x hx
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)

/-- The coefficient domain is finite with counting measure. -/
theorem coefficient_memLp (a : J → ℂ) :
    MemLp a (ENNReal.ofReal p) Measure.count := by
  apply MemLp.of_bound (measurable_of_countable a).aestronglyMeasurable (∑ i : J, ‖a i‖)
  exact Filter.Eventually.of_forall fun i =>
    Finset.single_le_sum (f := fun j => ‖a j‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)

theorem bound_iff_lpNorm (hp : 0 < p) (hφ : System μ φ b) (hK : 0 ≤ K) :
    Bound μ φ J p K ↔
    ∀ a : J → ℂ, lpNorm (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ ≤
      K * (J.card:ℝ)^(1/2-1/p) * lpNorm a (ENNReal.ofReal p) Measure.count := by
  have key (a : Fin m → ℂ) :
      ((∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ) ≤
        (K * (J.card:ℝ)^(1/2-1/p))^p * (∑ i ∈ J, ‖a i‖^p)) ↔
      lpNorm (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ ≤
        K * (J.card:ℝ)^(1/2-1/p) *
        lpNorm (fun i : J => a i) (ENNReal.ofReal p) Measure.count := by
    have ht := (synthesis_memLp (p := p) hφ (fun i : J => a i)).aestronglyMeasurable
    have ha := (coefficient_memLp (p := p) (fun i : J => a i)).aestronglyMeasurable
    have hep := (ENNReal.ofReal_pos.mpr hp).ne'
    rw [lpNorm_eq_integral_norm_rpow_toReal hep ENNReal.ofReal_ne_top ht,
        lpNorm_eq_integral_norm_rpow_toReal hep ENNReal.ofReal_ne_top ha,
        ENNReal.toReal_ofReal hp.le, integral_count,
        Finset.sum_coe_sort J (fun i => ‖a i‖^p)]
    simp_rw [show ∀ x, (∑ i : J, a i * φ i x) = ∑ i ∈ J, a i * φ i x from
      fun x => Finset.sum_coe_sort J (fun i => a i * φ i x)]
    have hi : 0 ≤ ∫ x, ‖∑ i ∈ J, a i * φ i x‖ ^ p ∂μ :=
      integral_nonneg fun _ => by positivity
    rw [← Real.rpow_le_rpow_iff hi (by positivity) (inv_pos.mpr hp),
      Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (by positivity) hp.ne']
  constructor
  · intro H a
    let A (i : Fin m) := if hi : i ∈ J then a ⟨i,hi⟩ else 0
    have ha : (fun i : J => A i) = a := by
      funext i
      simp [A]
    have h := (key A).mp (H A)
    simpa only [show ∀ i : J, A i = a i from fun i => congrFun ha i] using h
  · intro H a
    exact (key a).mpr (H fun i => a i)

/-- The numerical K-star is exactly the smallest admissible nonnegative
constant in the norm inequality with complex coefficients. -/
theorem kStar_norm_characterization (hp : 2 ≤ p) (hb : 1 ≤ b)
    (hJ : J.Nonempty) (hφ : System μ φ b) :
    IsLeast {K : ℝ | 0 ≤ K ∧ ∀ a : J → ℂ,
      lpNorm (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ ≤
      K * (J.card:ℝ)^(1/2-1/p) * lpNorm a (ENNReal.ofReal p) Measure.count}
      (kStar μ φ J p) := by
  have hk := kStar_isLeast hp hb hJ hφ
  have hp0 : 0 < p := by linarith
  exact ⟨⟨hk.1.1, (bound_iff_lpNorm hp0 hφ hk.1.1).mp hk.1.2⟩,
    fun K h => hk.2 ⟨h.1, (bound_iff_lpNorm hp0 hφ h.1).mpr h.2⟩⟩

end
end DJR
end

/- Direct.lean -/
section

/-! A statement containing *no* project-defined notation. -/
namespace DJR
open MeasureTheory Finset
universe v

/-- The normalized selection theorem in ordinary norm notation.
The population constant is constructed inside the conclusion. Both coefficient
norms use counting measure and each sum is indexed by its own coefficient space. -/
theorem normalized_selection {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 2 ≤ q → q ≤ p →
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ,
      (∀ i, AEStronglyMeasurable (φ i) μ) →
      (∀ i, ∀ᵐ x ∂μ, ‖φ i x‖ ≤ b) →
      (∀ i j, (∫ x, φ i x * star (φ j x) ∂μ) = if i=j then 1 else 0) →
      ∃ K : ℝ, 1 ≤ K ∧
        IsLeast {k : ℝ | 0 ≤ k ∧ ∀ a : Fin m → ℂ,
          lpNorm (fun x => ∑ i, a i * φ i x) (ENNReal.ofReal q) μ ≤
            k * (m:ℝ)^(1/2-1/q) * lpNorm a (ENNReal.ofReal q) Measure.count} K ∧
        ∃ J : Finset (Fin m), J.Nonempty ∧
          (2*b^2)⁻¹ * ((m:ℝ)/K^2)^(q/p) ≤ (J.card:ℝ) ∧
          (J.card:ℝ) ≤ (1+b^2)*((m:ℝ)/K^2)^(q/p) ∧
          ∀ a : J → ℂ,
            lpNorm (fun x => ∑ i : J, a i * φ i x) (ENNReal.ofReal p) μ ≤
              C * (J.card:ℝ)^(1/2-1/p) * lpNorm a (ENNReal.ofReal p) Measure.count := by
  obtain ⟨C,hC,hselect⟩ := selection_endpoint.{v} hp hb
  refine ⟨C,hC,?_⟩
  intro q hq hpq Ω _ μ _ m hm φ hmeas hbound hortho
  have sys : System μ φ b := ⟨hmeas,hbound,hortho⟩
  have hU : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  obtain ⟨J,hJ,hlo,hhi,hkp⟩ := hselect q hq hpq μ hm φ sys
  have hK := kStar_isLeast hq hb hU sys
  have hK1 := (kStar_bounds hq hb hU sys).1
  refine ⟨_,hK1,?_,J,hJ,hlo,hhi,?_⟩
  · have heq (k : ℝ) (hk : 0 ≤ k) : Bound μ φ univ q k ↔
        ∀ a : Fin m → ℂ, lpNorm (fun x => ∑ i, a i * φ i x) (ENNReal.ofReal q) μ ≤
          k * (m:ℝ)^(1/2-1/q) * lpNorm a (ENNReal.ofReal q) Measure.count := by
      have hq0 : 0 < q := by linarith
      have hep := (ENNReal.ofReal_pos.mpr hq0).ne'
      unfold Bound
      rw [card_univ, Fintype.card_fin]
      apply forall_congr'
      intro a
      have ht : AEStronglyMeasurable (fun x => ∑ i, a i * φ i x) μ :=
        Finset.univ.aestronglyMeasurable_fun_sum fun i _ =>
          aestronglyMeasurable_const.mul (hmeas i)
      have ha : AEStronglyMeasurable a Measure.count :=
        (measurable_of_countable a).aestronglyMeasurable
      rw [lpNorm_eq_integral_norm_rpow_toReal hep ENNReal.ofReal_ne_top ht,
          lpNorm_eq_integral_norm_rpow_toReal hep ENNReal.ofReal_ne_top ha,
          ENNReal.toReal_ofReal hq0.le, integral_count]
      have hi : 0 ≤ ∫ x, ‖∑ i, a i * φ i x‖ ^ q ∂μ :=
        integral_nonneg fun _ => by positivity
      rw [← Real.rpow_le_rpow_iff hi (by positivity) (inv_pos.mpr hq0),
          Real.mul_rpow (by positivity) (by positivity), Real.rpow_rpow_inv (by positivity) hq0.ne']
    exact ⟨⟨hK.1.1,(heq _ hK.1.1).mp hK.1.2⟩, fun _ h => hK.2 ⟨h.1,(heq _ h.1).mpr h.2⟩⟩
  · have hkp' := kStar_isLeast hp.le hb hJ sys
    exact (bound_iff_lpNorm (by linarith : 0 < p) sys hC.le).mp
      ((Interpolation.isKStar_le_iff (by linarith) hkp' hC.le).mp hkp)

end DJR
end

/- GridOldMain.lean -/
section

/-! Recover the first theorem of the seven-page review draft from (A).
The lower restriction on the sample size can be replaced by n ≥ 1. -/
namespace DJR
open Finset MeasureTheory Real
noncomputable section
universe v

/-- At polynomially small sampling density, the exponent includes log m
and the constant at the threshold is uniform in the density parameter γ. -/
theorem original_theorem_one {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {γ : ℝ}, 0 < γ →
      ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ},
        System μ φ b → ∀ n : ℕ, 1 ≤ n → n ≤ m → (n:ℝ) ≤ (m:ℝ)^(1-γ) →
        ∀ h : ℝ, Real.sqrt n ≤ h → h ≤ n →
          ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
            C * (Real.sqrt ((n:ℝ)/m) * kStar μ φ univ p +
              (h/Real.sqrt n)^(1-2/p)) < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
            exp (-γ*h*log m) := by
  obtain ⟨C,hC,hA⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C+2, by positivity, ?_⟩
  intro γ _hγ Ω _ μ _ m φ sys n hn hnm hmesh h hl hh
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h0 : 0 ≤ h := (Real.sqrt_nonneg _).trans hl
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hn.trans hnm⟩,mem_univ _⟩
  have hK := (kStar_isLeast hp.le hb hu sys).1.1
  have htail := true_upper_tail hp.le hb sys (by norm_num : (0:ℝ)<1/2) hC (hA sys) hn hnm hl hh
  refine le_trans ?_ (htail.trans ?_)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro J hJ
    obtain ⟨hs,hbad⟩ := mem_filter.mp hJ
    refine mem_filter.mpr ⟨hs,lt_of_le_of_lt ?_ hbad⟩
    rw [mul_add (C+2),mul_assoc (1+(1/2:ℝ))]
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hlog := log_le_log hn0 hmesh
    rw [log_rpow hm0] at hlog
    have hb' : γ * log m ≤ log (exp 1 / ((n:ℝ)/m)) := by
      rw [log_div (exp_pos _).ne' (by positivity), log_exp, log_div hn0.ne' hm0.ne']
      linarith
    rw [exp_le_exp]
    linarith [mul_le_mul_of_nonneg_left hb' h0]

end
end DJR
end

/- GridOldRate.lean -/
section

/-! The original failure rate from the density-sensitive estimate.
For m ≥ b^(q−2) we can use the stated integer part without a small-size fallback.
-/
namespace DJR.Selection
open Finset MeasureTheory Real
noncomputable section

variable {m n : ℕ} {p q b C c K κ : ℝ}

theorem target_ge_one (hq : 2 ≤ q) (hpq : q ≤ p) (hb : 1 ≤ b)
    (hm : b^(q-2) ≤ (m:ℝ)) (hk : 1 ≤ K)
    (hcap : K ≤ b^(1-2/q) * (m:ℝ)^((1-2/q)/2)) :
    1 ≤ targetSize m q p K := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hb0 : 0 < b := by linarith
  have hm0 : 0 < (m:ℝ) := (rpow_pos_of_pos hb0 _).trans_le hm
  have hK0 : 0 < K := by linarith
  have hpow : b ^ (1-2/q) ≤ (m:ℝ)^(1/q) := by
    have ht := rpow_le_rpow (by positivity) hm (show 0 ≤ 1/q by positivity)
    rwa [← rpow_mul hb0.le, show (q-2)*(1/q)=1-2/q by field_simp] at ht
  have hK2 : K ≤ Real.sqrt m := by
    refine hcap.trans ((mul_le_mul_of_nonneg_right hpow (by positivity :
      0 ≤ (m:ℝ)^((1-2/q)/2))).trans ?_)
    rw [← rpow_add hm0, show 1/q+(1-2/q)/2 = 1/2 by ring, Real.sqrt_eq_rpow]
  have hK2' := pow_le_pow_left₀ hK0.le hK2 2
  rw [Real.sq_sqrt hm0.le] at hK2'
  exact one_le_rpow ((one_le_div (by positivity)).mpr hK2') (by positivity)

theorem density_rate {α : ℝ} (hm : 0 < m) (hn : 1 ≤ n)
    (hnm : (n:ℝ) ≤ (m:ℝ)^α) (hc : 0 < c) :
    rate m n (Real.sqrt n) c ≤ exp (-(c*(1-α))*Real.sqrt n*log m) := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlog := log_le_log hn0 hnm
  rw [log_rpow hm0] at hlog
  have hb : (1-α) * log m ≤ log (exp 1 / ((n:ℝ)/m)) := by
    rw [log_div (exp_pos _).ne' (by positivity), log_exp, log_div hn0.ne' hm0.ne']
    linarith
  unfold rate
  rw [exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ c * Real.sqrt n by positivity)]

theorem target_le_power (hm : 0 < m) (hq : 2 ≤ q) (hpq : q ≤ p)
    (hK : 1 ≤ K) : targetSize m q p K ≤ (m:ℝ)^(q/p) := by
  have hq0 : 0 < q := by linarith
  have hp0 : 0 < p := by linarith
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hK0 : 0 < K := by linarith
  exact rpow_le_rpow (by positivity) (div_le_self hm0.le (one_le_pow₀ hK)) (by positivity)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {φ : Fin m → Ω → ℂ}

theorem threshold_card (hq : 2 ≤ q) (hpq : q ≤ p) (hb : 1 ≤ b)
    (hm : b^(q-2) ≤ (m:ℝ)) (hφ : System μ φ b) (hK : IsKStar μ φ univ q K) :
    1 ≤ m ∧ 1 ≤ K ∧
    1 ≤ ⌊targetSize m q p K⌋₊ ∧
    ⌊targetSize m q p K⌋₊ ≤ m ∧
    (⌊targetSize m q p K⌋₊:ℝ) ≤ targetSize m q p K := by
  have hm' : 1 ≤ (m:ℝ) := (one_le_rpow hb (sub_nonneg.mpr hq)).trans hm
  have hm0 : 1 ≤ m := by exact_mod_cast hm'
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm0⟩,mem_univ _⟩
  obtain ⟨hk,hcap⟩ := Interpolation.isKStar_bounds hq hb hu hφ hK
  rw [card_univ, Fintype.card_fin] at hcap
  have ht := target_ge_one hq hpq hb hm hk hcap
  have hn := Nat.floor_le (zero_le_one.trans ht)
  exact ⟨hm0,hk,(Nat.one_le_floor_iff _).mpr ht,
    by exact_mod_cast hn.trans (size_range hm0 hb hq hpq hk hcap).2,hn⟩

/-- The probability conclusion of Corollary 2 in the circulated draft,
with an explicit population threshold and the exponent c(1−q/p). -/
theorem original_rate (hq : 2 ≤ q) (hpq : q < p) (hb : 1 ≤ b)
    (hm : b^(q-2) ≤ (m:ℝ)) (hC : 0 < C) (hc : 0 < c)
    (hφ : System μ φ b) (hA : Upper μ φ p (1/2) C c) (hK : IsKStar μ φ univ q K) :
    let n := ⌊targetSize m q p K⌋₊
    1 ≤ n ∧ n ≤ m ∧ 0 < c*(1-q/p) ∧
      Mostly m n (exp (-(c*(1-q/p))*Real.sqrt n*log m))
        (fun J => Bound μ φ J p (C+2*b)) := by
  intro n
  obtain ⟨hm0,hk,hn,hnm,ht⟩ := threshold_card hq hpq.le hb hm hφ hK
  have hp0 : 0 < p := by linarith
  have hsize : (n:ℝ) ≤ (m:ℝ)^(q/p) := ht.trans (target_le_power hm0 hq hpq.le hk)
  have hprob := mostly_selection_of_upper (hq.trans_lt hpq) hq hpq.le hb hm0 hC hφ hK hA hn ht
  exact ⟨hn,hnm, mul_pos hc (sub_pos.mpr ((div_lt_one hp0).mpr hpq)),
    hprob.weaken (density_rate hm0 hn hsize hc) (fun _ _ h => h)⟩

/-- At q = p the logarithmic rate of the original draft is recovered
under its polynomial growth hypothesis. The density rate itself
requires no such hypothesis. -/
theorem original_endpoint_rate (hp : 2 < p) (hb : 1 ≤ b)
    (hm : b^(p-2) ≤ (m:ℝ)) (hC : 0 < C) (hc : 0 < c)
    (hφ : System μ φ b) (hA : Upper μ φ p (1/2) C c) (hK : IsKStar μ φ univ p K)
    (hκ : 0 < κ) (hg : (m:ℝ)^κ ≤ K) :
    let n := ⌊targetSize m p p K⌋₊
    1 ≤ n ∧ n ≤ m ∧ 0 < 2*c*κ ∧
      Mostly m n (exp (-(2*c*κ)*Real.sqrt n*log m))
        (fun J => Bound μ φ J p (C+2*b)) := by
  intro n
  obtain ⟨hm0,_,hn,hnm,ht⟩ := threshold_card hp.le le_rfl hb hm hφ hK
  have hp0 : 0 < p := by linarith
  have hm1 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm0)
  have hsize : (n:ℝ) ≤ (m:ℝ)^(1-2*κ) := by
    refine ht.trans ?_
    rw [targetSize, div_self hp0.ne', rpow_one, rpow_sub hm1, rpow_one,
      mul_comm (2:ℝ) κ, rpow_mul hm1.le, rpow_two]
    exact div_le_div_of_nonneg_left hm1.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hg 2)
  have hprob := mostly_selection_of_upper hp hp.le le_rfl hb hm0 hC hφ hK hA hn ht
  have hr := density_rate hm0 hn hsize hc
  rw [show c * (1 - (1 - 2*κ)) = 2*c*κ by ring] at hr
  exact ⟨hn,hnm,by positivity,hprob.weaken hr (fun _ _ h => h)⟩

end
end DJR.Selection
end

/- GridOldRateFinal.lean -/
section

/-! Corollary 2 of the seven-page review draft with its exact sample size
and probability of the numerical exceptional event. In the strict case the
constant in the threshold can even be chosen independently of q. -/
namespace DJR
open Finset Real MeasureTheory
noncomputable section
universe v

theorem threshold_exception {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m n : ℕ} {φ : Fin m → Ω → ℂ} {p b M R : ℝ}
    (hp : 2 ≤ p) (hb : 1 ≤ b) (hφ : System μ φ b)
    (hn : 1 ≤ n) (hM : 0 ≤ M)
    (ht : Mostly m n R (fun J => Bound μ φ J p M)) :
    ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
          M < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤ R := by
  obtain ⟨E,_,hE,hgood⟩ := ht
  refine le_trans ?_ hE
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro J hJ
  obtain ⟨hsub,hbad⟩ := mem_filter.mp hJ
  have hJne : J.Nonempty := by
    rw [← card_pos, (mem_powersetCard.mp hsub).2]
    exact hn
  by_contra hnot
  exact (not_lt.mpr ((kStar_isLeast hp hb hJne hφ).2 ⟨hM, hgood J hsub hnot⟩)) hbad

/-- Corollary 2 at the exact size ⌊(m/K_q^*²)^(q/p)⌋. The explicit condition
on m ensures the specified sample size is positive. The coefficient in the
exponential is strictly positive because q < p. -/
theorem original_corollary {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℝ}, 2 ≤ q → q < p →
      ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ},
        b^(q-2) ≤ (m:ℝ) → System μ φ b →
      let n := ⌊((m:ℝ) / (kStar μ φ univ q)^2)^(q/p)⌋₊
      1 ≤ n ∧ n ≤ m ∧ 0 < 1-q/p ∧
        ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
          C < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
          exp (-(1-q/p)*Real.sqrt n*log m) := by
  have hb0 : 0 < b := by linarith
  obtain ⟨C,hC,hA⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C+2*b, by positivity, ?_⟩
  intro q hq hpq Ω _ μ _ m φ hm sys n
  have hm' : 1 ≤ (m:ℝ) := (one_le_rpow hb (sub_nonneg.mpr hq)).trans hm
  have hm0 : 1 ≤ m := by exact_mod_cast hm'
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm0⟩,mem_univ _⟩
  obtain ⟨hn,hnm,hpos,hev⟩ := Selection.original_rate hq hpq hb hm hC zero_lt_one
    sys (hA sys) (kStar_isLeast hq hb hu sys)
  rw [one_mul] at hpos hev
  exact ⟨hn,hnm,hpos,threshold_exception hp.le hb sys hn (by positivity) hev⟩

/-- The additional q=p statement in the seven-page draft, with its growth
assumption. The general upper bound (A) does not require that assumption. -/
theorem original_endpoint_corollary {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {κ : ℝ}, 0 < κ →
      ∀ {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω}
        [IsProbabilityMeasure μ] {m : ℕ} {φ : Fin m → Ω → ℂ},
        b^(p-2) ≤ (m:ℝ) → System μ φ b → (m:ℝ)^κ ≤ kStar μ φ univ p →
      let n := ⌊(m:ℝ) / (kStar μ φ univ p)^2⌋₊
      1 ≤ n ∧ n ≤ m ∧
        ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
          C < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
          exp (-(2*κ)*Real.sqrt n*log m) := by
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨C,hC,hA⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  refine ⟨C+2*b, by positivity, ?_⟩
  intro κ hκ Ω _ μ _ m φ hm sys hg n
  have hm' : 1 ≤ (m:ℝ) := (one_le_rpow hb (sub_nonneg.mpr hp.le)).trans hm
  have hm0 : 1 ≤ m := by exact_mod_cast hm'
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm0⟩,mem_univ _⟩
  have ho := Selection.original_endpoint_rate hp hb hm hC zero_lt_one
    sys (hA sys) (kStar_isLeast hp.le hb hu sys) hκ hg
  simp only [targetSize,div_self hp0.ne',rpow_one,mul_one] at ho
  exact ⟨ho.1,ho.2.1,threshold_exception hp.le hb sys ho.1 (by positivity) ho.2.2.2⟩

end
end DJR
end

/- Typical.lean -/
section

/-! A numerical exceptional-set bound at every positive size up to the
selection scale, including its rounded value with the singleton fallback. -/
namespace DJR
open Finset Real MeasureTheory
noncomputable section
universe v

/-- Take n = max 1 ⌊(m/K_q^*²)^(q/p)⌋, or any smaller positive size.
The constant is chosen before q. The density factor also applies at q = p. -/
theorem typical_selection {p b : ℝ} (hp : 2 < p) (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 2 ≤ q → q ≤ p →
    ∀ {Ω : Type v} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      {m : ℕ}, 1 ≤ m → ∀ φ : Fin m → Ω → ℂ, System μ φ b →
    ∀ n : ℕ, 1 ≤ n → n ≤ max 1 ⌊((m:ℝ) / (kStar μ φ univ q)^2)^(q/p)⌋₊ →
      n ≤ m ∧
      ((((univ : Finset (Fin m)).powersetCard n).filter fun J =>
        C < kStar μ φ J p).card : ℝ) / (m.choose n : ℝ) ≤
        exp (-Real.sqrt n * log (exp 1 / ((n:ℝ) / m))) := by
  obtain ⟨C,hC,hA⟩ := upper_uniform.{v} hp hb (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  have hb0 : 0 < b := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨C+2*b, by positivity, ?_⟩
  intro q hq hpq Ω _ μ _ m hm φ sys n hn hmax
  have hu : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have hK := kStar_isLeast hq hb hu sys
  obtain ⟨hk,hcap⟩ := kStar_bounds hq hb hu sys
  rw [card_univ,Fintype.card_fin] at hcap
  obtain ⟨hl,hh⟩ := Selection.size_range hm hb hq hpq hk hcap
  have hnm : n ≤ m := by
    refine hmax.trans (max_le hm ?_)
    exact Nat.floor_le_of_le hh
  refine ⟨hnm,threshold_exception hp.le hb sys hn (by positivity) ?_⟩
  rcases le_max_iff.mp hmax with h1 | ht
  · have hn1 : n = 1 := le_antisymm h1 hn
    refine ⟨∅, empty_subset _, by simp only [card_empty,Nat.cast_zero,zero_div]; positivity, ?_⟩
    intro J hJ _
    have hcard := (mem_powersetCard.mp hJ).2.trans hn1
    have hs := Interpolation.cap hp.le hb (card_pos.mp (show 0 < J.card by omega))
      sys.measurable sys.bounded sys.ortho
    rw [hcard,Nat.cast_one, Real.one_rpow,mul_one] at hs
    have h := (Real.rpow_le_rpow_of_exponent_le hb
      (show 1-2/p ≤ 1 by exact sub_le_self _ (by positivity))).trans_eq (Real.rpow_one _)
    exact Selection.enlarge_bound hp0.le (by positivity) (by linarith) hs
  · have hs := mostly_selection_of_upper hp hq hpq hb hm hC sys hK (hA sys) hn
      ((Nat.cast_le.mpr ht).trans (Nat.floor_le ((show 0 ≤ (b^2)⁻¹ by positivity).trans hl)))
    simpa only [rate,neg_one_mul] using hs

end
end DJR
end

/- Audit.lean -/
section

#check DJR.normalized_selection
#print axioms DJR.normalized_selection

#check DJR.conjecture_4_2
#print axioms DJR.conjecture_4_2

#check DJR.selection_endpoint
#print axioms DJR.selection_endpoint

#check DJR.concentration
#print axioms DJR.concentration

#check DJR.kStar_norm_characterization
#print axioms DJR.kStar_norm_characterization

#check DJR.upper_uniform
#print axioms DJR.upper_uniform

#check DJR.original_theorem_one
#print axioms DJR.original_theorem_one

#check DJR.original_corollary
#print axioms DJR.original_corollary

#check DJR.original_endpoint_corollary
#print axioms DJR.original_endpoint_corollary

#check DJR.typical_selection
#print axioms DJR.typical_selection
end
