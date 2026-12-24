import Voronoi.Double.Launch

/-!
# Combining the two ways of using the short chord
-/

namespace Voronoi.Double

open Origins Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition
variable [Fintype α]
variable [PartialOrder γ] [LinearOrder τ]
variable {C : ι → ι → Prop} {A : Bool → ι → γ} {z : ι → γ}

/-- The two alternatives at H. For close groups we only ask for
the angular tests on the remainder with a previous visit and no
witness. A band is retained with the short pair in that case. -/
def Cases (a : Trio ι α) (p d : ι → γ) (w w' : γ → τ) (G : ι → Prop) (f : ι → β)
    (h F K N : ℕ) (I : Finset ι) :=
  ∃ (R : ι → ι → Prop) (t : ι → γ),
    (Large I a t p d w w' G f R h F N ∧ Sight.Final I a p t (fun _ => ()) f h N) ∨
    (∃ (κ δ ν : Type) (_ord : LinearOrder δ) (_len : LinearOrder ν)
      (k : ι → κ) (y : ι → δ) (H W : ι → ν) (r v : ι → γ),
      Close I a p t r v G f R k y H W h K N ∧
      ∀ J ⊆ I, (∀ j ∈ J, Comes I R j ∧ ¬ G j) → Sight.Final J a p t f f h N)

def tail (h N : ℕ) := (larger N (Sight.cost h N) + smaller N (Sight.cost h N))*N

theorem tail_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => tail h (u h)) :=
  ((larger_small a (Sight.cost_small a)).add (smaller_small a (Sight.cost_small a))).mul a

variable [Nonempty γ] [Fintype γ]

theorem Cases.count (tree : Tree γ F) (ord : Walks w w') (z : Ready I a p q d s G f h K N)
    (y : Cases a p d w w' G f h F K N I) :
    I.card ≤ K*(larger N (Sight.cost h N) + smaller N (Sight.cost h N)) := by
  obtain ⟨R,t,⟨v,u⟩|⟨κ,δ,ν,o,l,k,y,H,W,r,x,v,u⟩⟩ := y
  · have c := u.count tree.chain z.ok z.size z.single
    exact (larger_count tree ord z v c).trans (Nat.mul_le_mul_left _ (Nat.le_add_right ..))
  have c (J) (j : J ⊆ I) (m) := (u _ j m).count tree.chain (z.sub j).ok
    (z.sub j).size (z.sub j).single
  exact (smaller_count z v c).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..))

theorem cases_count (tree : Tree γ F) (ord : Walks w w') (z : Ready I a p q d s G f h K N)
    (y : Sight.Select I N (Cases a p d w w' G f h F K N)) : I.card ≤ K*tail h N := by
  rw [tail,←mul_assoc]
  exact y.pay fun _ j _ v => Cases.count tree ord (z.sub j) v

end
end Voronoi.Double
