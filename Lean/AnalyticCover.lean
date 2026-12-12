import AnalyticCoverStep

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

#print axioms cover
end DJR.AnalyticCover
