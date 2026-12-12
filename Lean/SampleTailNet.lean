import SampleTail
import Mostly
import Levels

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
