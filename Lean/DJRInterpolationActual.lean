import DJRInterpolationLeast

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
