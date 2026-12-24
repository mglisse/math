import Voronoi.Assignments.Caps

/-!
# All marks with separated projections
-/

namespace Voronoi.Assignments

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Copies Bundle Chords
variable {τ κ : ℝ} {β : Type}

theorem count (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (a : 0 < τ) :
    Guard.Bound (χ:=χ) (ChordsAt τ) (Rate μ 2) := by
  let c := min τ 1 / 5
  have p : 0 < c := by unfold c; positivity
  have m : c ≤ 1/4 := by unfold c; linarith only [min_le_right τ (1:ℝ)]
  have t : 5*c ≤ τ := by unfold c; linarith only [min_le_left τ (1:ℝ)]
  obtain ⟨B,A,K,R,⟨d⟩⟩ := parameters P p m
  have b := d.room.pb
  have h := (P.atQ 0).pos
  let κ := min (c/(80*B)) ((P.atQ 0).δ*(c/2)/1608)
  have k : 0 < κ := by unfold κ; positivity
  have u : 20*B*(4*κ) ≤ c := by
    have e : κ ≤ c/(80*B) := min_le_left _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 80*B)).mp e]
  have v : 402*(4*κ) ≤ (P.atQ 0).δ*(c/2) := by
    have e : κ ≤ (P.atQ 0).δ*(c/2)/1608 := min_le_right _ _
    linarith only [e]
  refine (caps d pv pz t k u v).split (Turning.all pv pz (by positivity : 0 < 4/(κ^2/2))) ?_
  intro S f
  let y := fun i : Finset S.label =>
    decide (∀ x ∈ i, ∀ z ∈ i, gap (S.L x).u (S.L z).u ≤ κ)
  refine ⟨y,?_⟩
  intro i _
  by_cases e : y i = true
  · exact .inl ⟨fun _ _ _ l => f ⟨(mem_fiber.mp l.mem).1,l.left,l.right,l.ne⟩,
      fun _ m => of_decide_eq_true ((mem_fiber.mp m).2.trans e)⟩
  right
  intro j w
  have l : ¬∀ x ∈ j, ∀ z ∈ j, gap (S.L x).u (S.L z).u ≤ κ :=
    fun r => e ((mem_fiber.mp w).2.symm.trans (decide_eq_true r))
  push Not at l
  obtain ⟨x,g,z,l,r⟩ := l
  have s := pow_le_pow_left₀ k.le r.le 2
  rw [gap_sq (S.L x).unit (S.L z).unit] at s
  have w : |inner ℝ (S.L x).u (S.L z).u| ≤ 1-κ^2/2 := by linarith only [s]
  exact ⟨x,g,z,l,across (by positivity) (S.L x).unit (S.L z).unit w⟩

end
end Voronoi.Assignments
