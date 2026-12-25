import Voronoi.RunLists.Budget

/-!
# Intervals for a family with named requests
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

theorem Test.ends (test : Test I x e R h b D) (size : I.card ≤ 2^h) (a : Cost F h b D N)
    (run : RunsOf I x e k) (rel : ∀ i ∈ I, ∀ j ∈ I, e i = e j → k i = k j → R i j)
    (price : units I e k ≤ K) :
    Nonempty (Ends I x e k (N*K) N) := by
  obtain ⟨z⟩ := CellLists.ends (Test.pays test size a.big run rel) run
  exact z.larger (Nat.mul_le_mul a.toll price) a.load

end
end Voronoi.RunLists
