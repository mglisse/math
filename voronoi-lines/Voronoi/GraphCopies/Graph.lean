import Voronoi.GraphCopies.Representatives

/-!
# Lifting a simple graph and recovering its labels
-/

namespace Voronoi.GraphCopies

open Finset Endpoint StarTriples Compression OffsetOrder
open scoped Classical
noncomputable section

variable {Z α β γ : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b J : ℕ} {a : Bool} {e x y z u v : Z} {j : β}
variable {F : Z → γ}

def graph (V : Bool → Z → β) (E : Finset Z) := E.image (edge V E)

theorem labels (p : Bounded V l E L) (m : x ∈ E) :
    (label l (edge V E x).1,label l (edge V E x).2) = l x :=
  Prod.ext (vertex_label p m false) (vertex_label p m true)

theorem injective (p : Bounded V l E L) (s : Simple V l E) :
    Set.InjOn (edge V E) (E : Set Z) := by
  intro x m y n h
  exact s false x m y n ((vertex_eq m n).mp (congrArg Prod.fst h))
    (by rw [← labels p m,← labels p n,h])

theorem diff (p : Bounded V l E L) (s : Simple V l E) (m : x ∈ E) (n : y ∈ E)
    (t : ends a (edge V E x) = ends a (edge V E y))
    (h : edge V E x ≠ edge V E y) :
    label l (ends (!a) (edge V E x)) ≠ label l (ends (!a) (edge V E y)) := by
  rw [endpoint,endpoint] at t
  rw [endpoint,endpoint,vertex_label p m,vertex_label p n]
  intro eq
  have b := (vertex_eq m n).mp t
  apply h
  apply congrArg
  apply s a x m y n b
  have d := p.fixed a m n b
  cases a
  · exact Prod.ext d eq
  exact Prod.ext eq d

theorem vertices (V : Bool → Z → β) (E : Finset Z) (a : Bool) :
    ((graph V E).image (ends a)).card ≤ (E.image (V a)).card := by
  have r : (graph V E).image (ends a) = E.image (vertex V E a) := by
    rw [graph,image_image]
    exact image_congr (fun e _ => endpoint V E e a)
  rw [r]
  apply card_le_card_of_injOn (fun u => V a u.2)
  · intro u m
    obtain ⟨x,n,rfl⟩ := mem_image.mp m
    exact mem_image_of_mem _ (vertex_mem V a n).1
  intro u m v n t
  obtain ⟨x,hx,rfl⟩ := mem_image.mp m
  obtain ⟨y,hy,rfl⟩ := mem_image.mp n
  exact (vertex_eq (V:=V) (a:=a) hx hy).mpr
    ((vertex_mem V a hx).2.symm.trans (t.trans (vertex_mem V a hy).2))

end
end Voronoi.GraphCopies
