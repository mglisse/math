import Voronoi.Double.Steps

/-!
# Acquiring the first two long records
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

/-- The order on nodes is the ancestor order. The outer path
starts at z, a little below p. The node q starts the shorter path. -/
structure Launch (I : Finset ι) (a : Trio ι α) (p q d r z : ι → γ)
    (w w' : γ → τ) (h F N : ℕ) : Prop where
  size : I.card ≤ 2^h
  begins : ∀ i ∈ I, p i ≤ z i
  endAt : ∀ i ∈ I, z i ≤ d i
  leaf : ∀ i ∈ I, d i ≤ r i
  low : ∀ i ∈ I, q i ≤ d i
  wide : ∀ b, Start I z d (a.pair b) w w' h F N
  fine : Start I q d a.short w w' h F N
  long : ∃ b D, Allowed h N b D ∧ ∀ c, Depot.Repeated I p r (a.long c) w b D

theorem Launch.sub (x : Launch I a p q d r z w w' h F N) (j : J ⊆ I) :
    Launch J a p q d r z w w' h F N := by
  obtain ⟨b,D,c,g⟩ := x.long
  exact ⟨(card_le_card j).trans x.size,fun _ l => x.begins _ (j l),fun _ l => x.endAt _ (j l),
    fun _ l => x.leaf _ (j l),fun _ l => x.low _ (j l),fun b => (x.wide b).sub j,
    x.fine.sub j,b,D,c,fun w => (g w).sub j⟩

omit [Fintype α] in
theorem width (I : Finset ι) (a : Trio ι α) (b : Option Bool) :
    (I.image (a.pair b)).card ≤ a.width I := by
  unfold Trio.width
  rcases b with _|(_|_) <;> simp only [Trio.pair,Option.elim] <;> omega

def setup (N : ℕ) := (2*N + 2*N + 2*N)*(3*(N+N+(N+N)+(N+N)))

theorem setup_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => setup (u h)) := by
  have x := (Small.const 2).mul a
  exact ((x.add x).add x).mul ((Small.const 3).mul (((a.add a).add (a.add a)).add (a.add a)))

variable [Nonempty γ] [Fintype γ]

theorem Launch.obtain (x : Launch I a p q d r z w w' h F N)
    (tree : Tree γ F) (ord : Walks w w') (ok : a.Valid I) :
    ∃ J ⊆ I, I.card ≤ a.width I * setup N + J.card ∧
      ∃ A, Stock J a w p r A h (a.width I*N) N ∧ (∀ c, ∀ i ∈ J, A c i ≤ d i) := by
  let serve (b) := ((x.wide b).get tree ord x.size x.endAt (width I a b)).some
  have offer (b) := (serve b).offer ord x.endAt
  obtain ⟨J,j,b,g⟩ := thin ok (fun _ _ => fun _ _ h t => tree.chain h t)
    x.endAt (offer none) (offer (some false)) (offer (some true))
  have low (c) (i) (m : i ∈ J) : z i ≤ (serve (some c)).cell i := by
    cases c
    · exact not_not.mp (g _ m).2.1
    exact not_not.mp (g _ m).2.2
  have last (c) (i) (m : i ∈ J) := (serve (some c)).last x.endAt (j m)
  exact ⟨J,j,b.trans_eq (by unfold setup; ring),fun c => (serve (some c)).cell,
    ⟨(x.sub j).size,fun c => (units_sub j _ _).trans (serve (some c)).size,
      fun c _ m => (x.begins _ (j m)).trans (low c _ m),
      fun c _ m => (last c _ m).trans (x.leaf _ (j m)),(x.sub j).long⟩,last⟩

end
end Voronoi.Double
