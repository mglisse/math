import Voronoi.ReturnLists.Narrow

/-!
# The two estimates at the return step
-/

namespace Voronoi.ReturnLists

open Finset Fine Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable [PartialOrder γ] [LinearOrder τ]
variable [LinearOrder δ] {y : ι → τ} {H W : ι → δ}
variable [Fintype α] {v₀ : ι → γ}
open Revisits (Comes returning Given charge closeCount narrow smaller larger Finish Localized Free Times both)

theorem smaller_count (z : Ready I a p q d s G f h K N)
    (u : Close I a p t r v₀ G f R k y H W h K N)
    (last : ∀ J ⊆ I, (∀ j ∈ J, Comes I R j ∧ ¬ G j) → Finish J a p t f m) :
    I.card ≤ K*smaller N m := by
  obtain ⟨J,j,b,g,u⟩ := close z u
  exact (b.trans (Nat.add_le_add_left (last _ j g J Subset.rfl _ u) _)).trans_eq
    (by unfold smaller; ring)

variable [Fintype γ] [Nonempty γ]

theorem larger_count (tree : Tree γ F) (ord : Walks w w') (z : Ready I a p q d s G f h K N)
    (u : Large I a t p d w w' G f R h F N) (last : Finish I a p t (fun _ => ()) m) :
    I.card ≤ K*larger N m :=
  large tree ord z u last

end
end Voronoi.ReturnLists
