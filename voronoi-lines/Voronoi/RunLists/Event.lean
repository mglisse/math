import Voronoi.RunLists.Lift

/-!
# A bound in terms of occupied names and events on individual lines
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

variable [Fintype α]
variable [LinearOrder τ] [LinearOrder ν]

variable (test : Test I x e R h b D) (size : I.card ≤ 2^h) (big : 2 ≤ b)
    (run : Tickets.Unique I x e k b) (rel : ∀ i ∈ I, ∀ j ∈ I, e i = e j → k i = k j → R i j)
include test size big run rel

theorem Test.event [Fintype ν] (c : Clock I x t) (sub : ∀ a, A a ⊆ entries I e t a)
    (obs : Charged univ A P) :
    mass univ A ≤ LocalGrid.price b h * units I e k +
      LocalGrid.price b h * D * weight P := by
  have sz (a) : (P a).card ≤ 2^h := (card_le_univ _).trans (c.size.trans size)
  have f := test.window size big run rel c A
  have g : LocalWindows.Test Prod.fst (named I e k t A) (I.image fun i => (e i,k i))
      (b-1+1) D := by rwa [Nat.sub_add_cancel (by omega : 1 ≤ b)]
  have l := LocalWindows.estimate (by omega : 0 < b-1) sz (paid obs I e k t) g
  rw [mul_add,←mul_assoc] at l
  exact (count sub k).trans l

end
end Voronoi.RunLists
