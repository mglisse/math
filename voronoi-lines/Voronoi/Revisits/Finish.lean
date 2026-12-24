import Voronoi.Revisits.Close
import Voronoi.Revisits.Narrow

/-!
# Two uses of the same count from a given node
-/

namespace Voronoi.Revisits

open Fine Depot Finset Timeline Tickets Branches Lanes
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

/-- What the last two sections must prove with the lists supplied
by the previous ones. -/
def Finish (I : Finset ι) (a : Trio ι α) (p t : ι → γ) (k : ι → κ) (m : ℕ) :=
  ∀ J ⊆ I, ∀ L, Given J a p t k L → J.card ≤ L*m

theorem Finish.sub (u : Finish I a p t k m) (s : J ⊆ I) : Finish J a p t k m :=
  fun _ j => u _ (j.trans s)

def smaller (N m : ℕ) := charge N (closeCount N) + (closeCount N+1)*m

def larger (N m : ℕ) := charge N (narrow N m)

theorem smaller_small {u v : ℕ → ℕ} (a : Repetition.Small u) (b : Repetition.Small v) :
    Repetition.Small (fun h => smaller (u h) (v h)) :=
  (charge_small a (close_small a)).add (((close_small a).add (.const 1)).mul b)

theorem larger_small {u v : ℕ → ℕ} (a : Repetition.Small u) (b : Repetition.Small v) :
    Repetition.Small (fun h => larger (u h) (v h)) :=
  charge_small a (narrow_small a b)

variable [Fintype α] {v₀ : ι → γ}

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
end Voronoi.Revisits
