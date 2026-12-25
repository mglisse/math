import Voronoi.StarTriples.Multiplicity
import Voronoi.OffsetWalks.Near

/-!
# Walks through either endpoint of an indexed edge
-/

namespace Voronoi.GraphCopies

open Finset Endpoint StarTriples Compression OffsetOrder
open scoped Classical
noncomputable section

variable {Z α β γ : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b J : ℕ} {a : Bool} {e x y z u v : Z} {j : β}
variable {F : Z → γ}

/-- Repetitions are allowed. The two sides of the graph are kept separate. -/
inductive Walk (V : Bool → Z → β) (E : Finset Z) (e : Z) : ℕ → Z → Prop where
  | start (h : e ∈ E) : Walk V E e 0 e
  | next {n x y a} (p : Walk V E e n x) (t : V a x = V a y) (m : y ∈ E) :
      Walk V E e (n+1) y

namespace Walk

theorem root (p : Walk V E e n x) : e ∈ E := by induction p <;> assumption

theorem last (p : Walk V E e n x) : x ∈ E := by cases p <;> assumption

theorem long (p : Walk V E e n x) (l : n ≤ m) : Walk V E e m x := by
  induction l with
  | refl => exact p
  | step _ ih => exact .next (a:=false) ih rfl p.last

theorem sub (p : Walk V E e n x) (l : E ⊆ H) : Walk V H e n x := by
  induction p with
  | start h => exact .start (l h)
  | next _ t h ih => exact .next ih t (l h)

theorem join (p : Walk V E e n x) (q : Walk V E x m y) : Walk V E e (n+m) y := by
  induction q with
  | start => exact p
  | next _ t h ih => exact .next ih t h

theorem flip (p : Walk V E e n x) : Walk V E x n e := by
  induction p with
  | start t => exact .start t
  | next q t h ih =>
    rw [Nat.add_comm]
    exact (Walk.next (.start h) t.symm q.last).join ih

end Walk

def Simple (V : Bool → Z → β) (l : Z → α × α) (E : Finset Z) :=
  ∀ a, ∀ e ∈ E, ∀ x ∈ E, V a e = V a x → l e = l x → e = x

end
end Voronoi.GraphCopies
