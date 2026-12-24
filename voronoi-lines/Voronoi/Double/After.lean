import Voronoi.Double.Cases

/-!
# From the coarse and fine spatial tests to the angular tests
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

/-- The assumptions after the greedy removal. The short record is
not specified in advance. It will only be needed to bound the number
of close groups and to furnish a point below each coarse node. -/
structure After (I : Finset ι) (a : Trio ι α) (t p q d r : ι → γ)
    (w w' : γ → τ) (G : ι → Prop) (f : ι → β) (h F N : ℕ) : Prop where
  top : ∀ i ∈ I, t i ≤ p i
  hi : ∀ i ∈ I, p i ≤ q i
  gaps : ∀ c, Stretch I (a.long c) t p q r
  wide : PathTest I t q d a.short w w' h F N
  witness : Fine.Tests I a p q w w' G f h N
  travel : a.Local I p N
  last : ∀ J ⊆ I, ∀ (s : ι → γ) (L : ℕ), (∀ i ∈ J, q i ≤ s i ∧ s i ≤ d i) →
    units J a.short s ≤ L → Sight.Select J N (Cases a p d w w' G f h F L N)

theorem After.sub (u : After I a t p q d r w w' G f h F N) (j : J ⊆ I) :
    After J a t p q d r w w' G f h F N :=
  ⟨fun _ l => u.top _ (j l),fun _ l => u.hi _ (j l),fun c => (u.gaps c).sub j,
    u.wide.sub j,u.witness.sub j,u.travel.sub j,fun _ l => u.last _ (l.trans j)⟩

def late (h N : ℕ) := Fine.expense N + volume N*tail h N

theorem late_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => late h (u h)) :=
  (Fine.expense_small a).add ((volume_small a).mul (tail_small a))

variable [Nonempty γ] [Fintype γ]

theorem After.count (u : After I a t p q d r w w' G f h F N)
    (tree : Tree γ F) (ord : Walks w w') (ok : a.Valid I)
    (v : Stock I a w p r A h K N) (start : File I q d a.short w w' K N)
    (lo : ∀ i ∈ I, q i ≤ d i) (inside : ∀ c, ∀ i ∈ I, A c i ≤ d i)
    (leaf : ∀ i ∈ I, d i ≤ r i) (single : a.Local I f N) :
    I.card ≤ K*late h N := by
  obtain ⟨J,j,b,z⟩ := obtain_fine tree ord ok v start u.top u.hi lo inside
    (fun _ m => (lo _ m).trans (leaf _ m)) u.gaps u.wide u.witness single u.travel
  have g := u.last _ j start.cell _ (fun _ m => ⟨z.low _ m,z.last _ m⟩) z.short
  exact (b.trans (Nat.add_le_add_left (cases_count tree ord z g) _)).trans_eq
    (by unfold late; ring)

end
end Voronoi.Double
