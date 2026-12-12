import Sampling
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp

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
