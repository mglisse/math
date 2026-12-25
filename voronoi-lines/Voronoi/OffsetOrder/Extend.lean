import Voronoi.OffsetOrder.Arms

/-!
# Extending either or both arms
-/

namespace Voronoi.OffsetOrder

open Finset Fast
open scoped Classical
noncomputable section

variable {β : Type} {S T E : Finset (β × β)} {a : Bool}
variable {x y u v w b d z g i j : β} {e f k : β × β} {m n h r : ℕ}
variable {D : Ranges β}

def Ahead (D : Ranges β) (e f : β × β) :=
  D.r e.1 ≤ D.r f.1 ∧ D.p f.2 ≤ D.p e.2 ∧ Increasing D e f

namespace Balanced

theorem row_gain (s : Tests D S) (p : Balanced D S e f)
    (m : k ∈ S) (u : f.2 = k.2) (a : Increasing D f k) : Ahead D e k := by
  rcases e with ⟨y,b⟩
  rcases f with ⟨x,d⟩
  rcases k with ⟨w,z⟩
  change d = z at u
  subst z
  have t := (p.rows s m (a.resolve_right (lt_irrefl _))).2
  exact ⟨t.le,p.sizes.2,.inl t⟩

theorem column_gain (s : Tests D S) (p : Balanced D S e f)
    (m : k ∈ S) (u : e.1 = k.1) (a : Increasing D e k) : Ahead D f k := by
  rcases e with ⟨y,b⟩
  rcases f with ⟨x,d⟩
  rcases k with ⟨w,g⟩
  change y = w at u
  subst w
  have t := p.column s m (a.resolve_left (lt_irrefl _))
  exact ⟨p.sizes.1,t.le,.inr t⟩

theorem extend (s : Tests D S) (p : Balanced D S e f)
    {l : β × β} (m : e ∈ S) (n : f ∈ S)
    (r : k ∈ S) (v : f.2 = k.2) (a : Increasing D f k)
    (c : l ∈ S) (t : e.1 = l.1) (h : Increasing D e l) : Balanced D S k l := by
  rcases e with ⟨y,b⟩
  rcases f with ⟨x,d⟩
  rcases k with ⟨w,z⟩
  rcases l with ⟨i,g⟩
  change d = z at v
  change y = i at t
  subst z i
  have j := a.resolve_right (lt_irrefl _)
  have f := h.resolve_left (lt_irrefl _)
  obtain ⟨u,i,o⟩ := p.older
  have xy : Below D x y := by
    cases p with
    | start => exact .inl rfl
    | later _ _ _ _ _ _ _ g => exact .inr g
  exact .later r c n m i o xy (p.rows s r j) (p.column s c f) f

end Balanced

end
end Voronoi.OffsetOrder
