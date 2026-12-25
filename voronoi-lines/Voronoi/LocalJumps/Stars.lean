import Voronoi.LocalJumps.Permit

/-!
# One vertex per chain and word
-/

namespace Voronoi.LocalJumps

open Finset Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork LocalGrid
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

open Recursive (cuts Settled bill watches watches_valid watches_cost ceiling packets)

open Recursive (reduced moments listed intervals)

variable {w : H → Bool → Fin b → ℕ} {X : H → Fin b → ℕ}

def vertex (w : H → Bool → Fin b → ℕ) (a : Bool) (z : H) :=
  (side a z.val,w z a)

omit [Nonempty ι] [Fintype α] [Fintype ι] in
theorem enough (c : Copies H L) : CopiesAt (fun z : H => z.val) (vertex w) L := by
  refine ⟨fun _ _ _ l => (Prod.mk.inj l).1,fun _ _ _ _ h => Subtype.ext h,fun a z => ?_⟩
  apply subcopies c
  intro t m
  obtain ⟨v,_,rfl⟩ := mem_image.mp m
  exact v.property

omit [Nonempty ι] in
theorem ordered_at (h : ∀ z i, X z i ∈ g.levels)
    (s : ∀ z a i j, i < j → Timeline.index g.levels (X z i) ≤ w z a i ∧
        w z a i < Timeline.index g.levels (X z j)) :
    LocalWindows.Ordered (fun i z => X z i) (vertex w) := by
  intro a i j l z v u
  have t := (s z a i j l).1
  rw [(Prod.mk.inj u).2] at t
  exact ((Timeline.index_strict g.levels).lt_iff_lt (h z i) (h v j)).mp
    (t.trans_lt (s v a i j l).2)

end
end Voronoi.LocalJumps
