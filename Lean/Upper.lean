import AnalyticCoverNet
import DJRDualSmall
import TailApply
import GridJoin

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

#print axioms upper_uniform
end
end DJR
