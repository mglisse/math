import Voronoi.RunLists.Event

/-!
# Supplying events for point requests and for separated path requests
-/

namespace Voronoi.RunLists

open Finset Timeline Tickets Branches CellLists Compression StarTriples Endpoint
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν Z : Type}
variable {I J : Finset ι} {i j : ι} {E W : Finset Z} {z u v : Z}
variable {p q r : ι → γ} {e : ι → α × α} {k : ι → κ} {R R' : ι → ι → Prop}
variable {x y : ι → τ} {w w' : γ → τ} {t : ι → ν}
variable {b n C D K L h m N F : ℕ}
variable {V : Bool → Z → β} {l : Z → α × α} {X : Fin b → Z → ι} {a : Bool}
variable {A : α × α → Finset ν} {P : α → Finset ν}

variable [Fintype α] [LinearOrder τ]

theorem Test.of_unique (test : Test I x e R h b D) (size : I.card ≤ 2^h) (big : 2 ≤ b)
    (run : Tickets.Unique I x e k b) (rel : ∀ i ∈ I, ∀ j ∈ I, e i = e j → k i = k j → R i j) :
    Pays I e x (units I e k) (LocalGrid.price b h) (LocalGrid.price b h * D) := by
  intro ν _ _ _ t c A P sub obs
  exact test.event size big run rel c sub obs

theorem Test.pays (test : Test I x e R h b D) (size : I.card ≤ 2^h) (big : 2 ≤ b)
    (run : RunsOf I x e k) (rel : ∀ i ∈ I, ∀ j ∈ I, e i = e j → k i = k j → R i j) :
    Pays I e x (units I e k) (LocalGrid.price b h) (LocalGrid.price b h * D) :=
  test.of_unique size big (run.unique big) rel

theorem Test.ready (test : Test I x e R h b D) (size : I.card ≤ 2^h) (big : 2 ≤ b)
    (run : RunsOf I x e k)
    (rel : ∀ i ∈ I, ∀ j ∈ I, e i = e j → k i = k j → (x i < x j → x i < y j) → R i j) :
    Ready I y x e k (LocalGrid.price b h) (LocalGrid.price b h * D) := by
  intro J sub apart
  exact Test.pays (test.sub sub) ((card_le_card sub).trans size) big (run.sub sub)
    (fun i a j t v g => rel i (sub a) j (sub t) v g (apart i a j t v))

end
end Voronoi.RunLists
