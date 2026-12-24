import Voronoi.Soft.Blocks

/-!
# Using a common threshold at every selected row
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open Chords
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n}

def UsefulAt (S : Sample R3 χ) (c B ε : ℝ) (i : Finset S.label) (x y : S.label) :=
  ∀ T, T ≤ ε*S.d i →
    (‖S.Q i x‖ ≤ T → ReadyAt S c B (fun _ => T) i x y) ∧
    (‖S.Q i y‖ ≤ T → ReadyAt S c B (fun _ => T) i y x)

variable (d : Parameters P c B A J r) (V : Motion χ)

def choice (S : Sample R3 χ) (W₀ : Chords.Table S n) (T : ℝ)
    (key : Bundle.Keys (Fin d.patches)) (t : Fin n) (x y : S.label) :=
  match key with
  | none => False
  | some (true,l) => ‖S.Q (W₀ t x y) x‖ ≤ T ∧ d.cell (view S (W₀ t x y)) = l
  | some (false,l) => ‖S.Q (W₀ t x y) y‖ ≤ T ∧ d.cell (view S (W₀ t x y)) = l

theorem fixed {W₀ : Chords.Table S (d.size V)} (a : Schedule.Located S F W₀)
    (g : Limits c (P.atQ 0).δ B S) (p : Schedule S F W₀ r)
    (le : ε ≤ c^2/10000) (bound : ∀ ⦃x y⦄, F x y → ∀ t, T ≤ ε*S.d (W₀ t x y))
    (near : ∀ ⦃x y⦄, F x y → ∀ t, ‖S.Q (W₀ t x y) x‖ ≤ T ∨ ‖S.Q (W₀ t x y) y‖ ≤ T)
    (use : ∀ ⦃x y⦄, F x y → ∀ t, UsefulAt S c B ε (W₀ t x y) x y)
    (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name J (Chords.slope S)) (vol : Locked S name J (volume S)) :
    Price π₀ name F (d.cost V (levels S.n)) := by
  refine Price.steps (m:=d.span V) (choice d S W₀ T) (Nat.lt_succ_self _) ?_ ?_
  · intro x y e t
    let l := d.cell (view S (W₀ t x y))
    rcases near e t with u|u
    · exact ⟨some (true,l),u,rfl⟩
    exact ⟨some (false,l),u,rfl⟩
  intro key w
  let G := fun x y => F x y ∧ ∀ t, choice d S W₀ T key (w t) x y
  have sub : ∀ ⦃x y⦄, G x y → F x y := fun _ _ h => h.1
  have z : Schedule S G W₀ r := p.take sub strictMono_id
  have loc : Schedule.Located S G W₀ := fun _ _ h => a (sub h)
  have too : ∀ ⦃x y⦄, G x y → ∀ t, T ≤ c^2/10000*S.d (W₀ t x y) :=
    fun _ _ h t => (bound h.1 t).trans
      (mul_le_mul_of_nonneg_right le (S.positive_d _ (z.hit h t).mem).le)
  cases key with
  | none => exact Price.empty fun _ _ h => h.2 0
  | some pair =>
    obtain ⟨i,u⟩ := pair
    cases i
    · exact (d.price_ready V (limit:=fun _ => T) loc.swap g z.swap w u
        (fun _ _ e t => ⟨(e.2 t).1.trans (too e _),(e.2 t).2⟩)
        (fun _ _ e t => (use e.1 _ _ (bound e.1 _)).2 (e.2 t).1)
        left lock vol).symm.grow (Nat.le_add_left _ _)
    exact (d.price_ready V (limit:=fun _ => T) loc g z w u
      (fun _ _ e t => ⟨(e.2 t).1.trans (too e _),(e.2 t).2⟩)
      (fun _ _ e t => (use e.1 _ _ (bound e.1 _)).1 (e.2 t).1)
      left lock vol).grow (Nat.le_add_left _ _)

end
end Voronoi.Soft
