import Voronoi.ColumnChoices.Packet

/-!
# A comparison measured at either of the two edges
-/

namespace Voronoi.ColumnChoices

open Finset Log.Cut.Overlap OffsetWalks
open scoped Classical
noncomputable section

variable {β : Type} {E F W : Finset (β × β)} {e f k : β × β}
variable {n m h r : ℕ} {P : Fin n → (β × β) → (β × β) → Prop}
variable {T U : Finset (Fin n)}

open Exponent Exponent.Count Nearest Synchrony Exposure Sectors WalkSteps
variable {c ε η J s : ℝ} {d k l : ℕ} {S : Sample R3 (some d)}
variable {G : S.label → S.label → Prop} {w : Finset S.label → ℝ} {Y : Layout S}
variable {X : LocalSteps S c ε η J s w G n} {L : S.label → Site R3}
variable {E W F B : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r' b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

def earlier (X : LocalSteps S c ε η J s w G n) (L : S.label → Site R3)
    (i : Fin n) (e f : S.label × S.label) :=
  ∃ g, (g = e ∨ g = f) ∧ (L e.1).station (observation X i g) ≤ (L f.1).station (observation X i g)

theorem complete (X : LocalSteps S c ε η J s w G n) (L : S.label → Site R3) (t : Fin m → Fin n)
    (E : Finset (S.label × S.label)) : Complete E (earlier X L ∘ t) := by
  intro i e _ f _ _
  rcases le_total ((L e.1).station (observation X (t i) e))
      ((L f.1).station (observation X (t i) e)) with a|a
  · exact .inl ⟨e,.inl rfl,a⟩
  exact .inr ⟨e,.inr rfl,a⟩

def positive (X : LocalSteps S c ε η J s w G n) (L : S.label → Site R3)
    (i : Fin n) (e : S.label × S.label) :=
  0 ≤ inner ℝ ((L e.2).p-(L e.1).p) (observation X i e)

structure Fixed (X : LocalSteps S c ε η J s w G n) (L : S.label → Site R3)
    (t : Fin m → Fin n) (E : Finset (S.label × S.label)) : Prop where
  forward : ∀ i, ∀ e ∈ E, (L e.1).station (observation X (t i) e) ≤
    (L e.2).station (observation X (t i) e)
  lower : ∀ e ∈ E, AngleRules.offset L e.1 ≤ AngleRules.offset L e.2
  division : (∀ e ∈ E, AngleRules.offset L e.2 ≤ 2*AngleRules.offset L e.1) ∨
    ((∀ e ∈ E, 2*AngleRules.offset L e.1 < AngleRules.offset L e.2) ∧
     ∀ i, ∀ e ∈ E, ∀ f ∈ E, positive X L (t i) e → positive X L (t i) f)

theorem Fixed.times (d₀ : Fixed X L t E) (u : Fin k ↪o Fin m) : Fixed X L (t ∘ u) E := by
  refine ⟨fun i => d₀.forward (u i),d₀.lower,?_⟩
  exact d₀.division.imp_right fun h => ⟨h.1,fun i => h.2 (u i)⟩

end
end Voronoi.ColumnChoices
