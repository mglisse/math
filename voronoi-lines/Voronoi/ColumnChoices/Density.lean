import Voronoi.ColumnChoices.Single

/-!
# Counting all edges after the sign choice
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

def cost (k r : ℕ) := 2^(2*k+1)*OffsetTests.expense r+1

theorem density (ready : LocalFrames.Ready Y c (k+1)) (roles : RoleGraph S G r' b)
    (many : 2*Fintype.card S.label ≤ Towers.tower r)
    (sub : ∀ e ∈ E, G e.1 e.2)
    {t : Fin (2*k+1) → Fin n} (p : Fixed X (directed Y.1 o) t E)
    (space : Spaced t (span (11*r+1))) :
    Thin Prod.fst Prod.snd E (cost k r) := by
  refine price (complete X (directed Y.1 o) t E) (Nat.lt_succ_self (2*k)) ?_
  intro F s U l ref
  obtain ⟨v,u⟩ := at_times ref l
  exact AngleRules.thin many (sufficient ready roles sub (p.times v) (space.sub v) s u)

end
end Voronoi.ColumnChoices
