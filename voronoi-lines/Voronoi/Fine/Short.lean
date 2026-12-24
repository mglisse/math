import Voronoi.Fine.Starts

/-!
# The residual estimate when a short interval starts above the fine node
-/

namespace Voronoi.Fine

open Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}

variable [PartialOrder γ] [LinearOrder τ] [Fintype α]
variable {P : ι → Prop} {d : ι → γ} {tag : Bool → ι → κ}

def shortCost (N : ℕ) := (N+1+1)*(3*N+6*N)

theorem short_small {d : ℕ → ℕ} (u : Repetition.Small d) :
    Repetition.Small (fun h => shortCost (d h)) :=
  ((u.add (.const 1)).add (.const 1)).mul
    (((Repetition.Small.const 3).mul u).add ((Repetition.Small.const 6).mul u))

theorem short {p : ι → τ} (ok : a.Valid I) (sz : I.card ≤ 2^h) (al : Allowed h N b D)
    (price : units I a.short k ≤ K) (long : ∀ c, units I (a.long c) p ≤ K)
    (one : Tickets.Unique I p a.short k b) (test : Recurs I p a.short k b D)
    (local₀ : a.Local I p N) :
    I.card ≤ K*shortCost N := by
  have t := Tickets.short ok sz (by have := al.1; omega : 0 < b) price long one test local₀
  refine t.trans (Nat.mul_le_mul_left _ ?_)
  unfold Tickets.one shortCost
  gcongr
  · exact al.cells
  exact al.2.2

omit [Fintype α] in
theorem injective (v : Traversal w) : Function.Injective w := by
  intro i j h
  exact le_antisymm (v.between le_rfl h.le h.ge) (v.between le_rfl h.ge h.le)

omit [Fintype α] in
theorem transform (a₀ : a.Local I p L) (v : Traversal w) :
    a.Local I (w ∘ p) L :=
  fun _ s f => a₀ _ s fun _ m _ t => injective v (f _ m _ t)

variable [Fintype γ]

/-- Every repeated edge has all its starts in the finest tested
coarse cell. Thus the remaining graph test is a spatial one. -/
theorem lacking (tree : Tree γ F) (ord : Traversal w)
    (ok : a.Valid I) (sz : I.card ≤ 2^h)
    (high : ∀ i ∈ I, p i ≤ r i)
    (price : units I a.short r ≤ K) (long : ∀ c, units I (a.long c) p ≤ K)
    (test : ∃ b D, Allowed h N b D ∧ Depot.Repeated I p r a.short w b D)
    (local₀ : a.Local I p N) :
    I.card ≤ 2*K*shortCost N := by
  obtain ⟨b,D,y,x⟩ := test
  exact short ok sz y ((cheap tree high a.short).trans (Nat.mul_le_mul_left 2 price))
    (fun c => (map_record ..).trans ((long c).trans (by omega)))
    ((runs tree ord high a.short).unique y.1) (at_node high x) (transform local₀ ord)

end
end Voronoi.Fine
