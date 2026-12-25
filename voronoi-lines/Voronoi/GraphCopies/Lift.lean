import Voronoi.GraphCopies.Sets

/-!
# Lifting local comparisons to walks in the original multigraph
-/

namespace Voronoi.GraphCopies

open Finset Endpoint StarTriples Compression OffsetOrder
open scoped Classical
noncomputable section

variable {Z α β γ : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b J : ℕ} {a : Bool} {e x y z u v : Z} {j : β}
variable {F : Z → γ}

theorem lift (p : Bounded V l E L) (s : Simple V l E) (m : x ∈ E)
    {w : Pair Z} (q : OffsetWalks.Steps (graph V E) (edge V E x) n w)
    (h : y ∈ E) (eq : edge V E y = w) : Walk V E x n y := by
  induction q generalizing y with
  | start =>
    rw [injective p s h m eq]
    exact .start m
  | next u t _ ih =>
    obtain ⟨z,j,rfl⟩ := mem_image.mp u.last
    rw [← eq] at t
    rcases t with a|a
    · exact .next (a:=false) (ih j rfl) ((vertex_eq j h).mp a) h
    exact .next (a:=true) (ih j rfl) ((vertex_eq j h).mp a) h

theorem between (p : Bounded V l E L) (s : Simple V l E) (m : x ∈ E) (h : y ∈ E)
    {w : Pair Z} (u : edge V E x ∈ OffsetWalks.near (graph V E) w n)
    (v : edge V E y ∈ OffsetWalks.near (graph V E) w n) :
    Walk V E x (n+n) y := lift p s m (OffsetWalks.spread u v) h rfl

end
end Voronoi.GraphCopies
