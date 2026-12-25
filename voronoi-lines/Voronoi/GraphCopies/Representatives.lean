import Voronoi.GraphCopies.Neighbors

/-!
# Representing each vertex by one incident edge
-/

namespace Voronoi.GraphCopies

open Finset Endpoint StarTriples Compression OffsetOrder
open scoped Classical
noncomputable section

variable {Z α β γ : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b J : ℕ} {a : Bool} {e x y z u v : Z} {j : β}
variable {F : Z → γ}

def vertex (V : Bool → Z → β) (E : Finset Z) (a : Bool) (x : Z) : Bool × Z :=
  (a,if h : ∃ e ∈ E, V a e = V a x then h.choose else x)

def label (l : Z → α × α) (v : Bool × Z) := side v.1 (l v.2)

theorem vertex_mem (V : Bool → Z → β) (a : Bool) (m : x ∈ E) :
    (vertex V E a x).2 ∈ E ∧ V a (vertex V E a x).2 = V a x := by
  have h : ∃ e ∈ E, V a e = V a x := ⟨x,m,rfl⟩
  simp only [vertex,dif_pos h]
  exact h.choose_spec

theorem vertex_eq (m : x ∈ E) (w : y ∈ E) :
    vertex V E a x = vertex V E a y ↔ V a x = V a y := by
  constructor
  · intro h
    exact (vertex_mem V a m).2.symm.trans ((congrArg (fun v => V a v.2) h).trans
      (vertex_mem V a w).2)
  intro k
  have h : ∃ e ∈ E, V a e = V a x := ⟨x,m,rfl⟩
  have g : ∃ e ∈ E, V a e = V a y := ⟨y,w,rfl⟩
  simp only [vertex,dif_pos h,dif_pos g]
  congr 2
  exact funext fun _ => by rw [k]

theorem vertex_label (p : Bounded V l E L) (m : x ∈ E) (a : Bool) :
    label l (vertex V E a x) = side a (l x) :=
  p.fixed a (vertex_mem V a m).1 m (vertex_mem V a m).2

def edge (V : Bool → Z → β) (E : Finset Z) (x : Z) :=
  (vertex V E false x,vertex V E true x)

theorem endpoint (V : Bool → Z → β) (E : Finset Z) (x : Z) (a : Bool) :
    ends a (edge V E x) = vertex V E a x := by cases a <;> rfl

end
end Voronoi.GraphCopies
