import Voronoi.RunLists.Visible

/-!
# Reading a local window of observations in the original order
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

variable [LinearOrder τ] [LinearOrder ν]

variable (test : Test I x e R h b D) (size : I.card ≤ 2^h) (big : 2 ≤ b)
    (run : Tickets.Unique I x e k b) (rel : ∀ i ∈ I, ∀ j ∈ I, e i = e j → k i = k j → R i j)
include test size big run rel

theorem Test.window (c : Clock I x t) (A : α × α → Finset ν) :
    LocalWindows.Test Prod.fst (named I e k t A) (I.image fun i => (e i,k i)) b D := by
  intro Z β _ f V U _ seen fixed unique inj ord
  choose X mem label key clock using fun i z => member (seen i z)
  have tr : Trace I x e k X V f := by
    refine ⟨fixed,unique,mem,label,key,?_⟩
    intro a i j lt u v eq
    exact (c.lt (mem i u) (mem j v)).mp (by rw [clock,clock]; exact ord a i j lt u v eq)
  have le : Fintype.card Z ≤ I.card := by
    let i : Fin b := ⟨0,by omega⟩
    apply tr.visible i t
    intro u v eq
    apply inj i
    simpa only [clock] using eq
  have y := test (small (le.trans size)) (tr.observed run rel)
  rwa [ThinAt,Log.Cut.Overlap.Thin,Log.Cut.Overlap.mass,card_univ] at y

end
end Voronoi.RunLists
