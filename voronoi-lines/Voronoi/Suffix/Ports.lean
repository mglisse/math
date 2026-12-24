import Voronoi.Suffix.Rooms

/-!
# Both pairs use the same local rooms at a common vertex
-/

namespace Voronoi.Suffix

open Finset Timeline Endpoint Tickets Joint Lookup Relation
open scoped Classical
noncomputable section

variable {ι α β γ κ δ : Type} {i j k : ι} {u : ι → ℕ} {R P : ι → ι → Prop}
variable {s t L M h b C r D : ℕ} {a e : Bool} {o : Option Bool}

def outer (v : Vertex α γ) : Bool := Sum.elim (fun _ => false) (fun _ => true) v

namespace Board
variable (f : Board ι α β γ)

def ports : Role → ι → Vertex α γ × Vertex α γ
  | none, i => (.inl (false,f.trio.x i),.inl (true,f.trio.y i))
  | some e, i => (.inl (e,f.trio.atEnd e i),.inr (f.trio.z i,f.cell i))

theorem ports_eq (l : f.name o i = f.name o j) : f.ports o i = f.ports o j := by
  cases o with
  | none =>
    have x : f.trio.short i = f.trio.short j := f.know l
    have q : f.trio.x i = f.trio.x j := congrArg Prod.fst x
    have w : f.trio.y i = f.trio.y j := congrArg Prod.snd x
    rw [ports,ports,q,w]
  | some c =>
    have x : f.trio.long c i = f.trio.long c j := f.know l
    have q : f.trio.atEnd c i = f.trio.atEnd c j := congrArg Prod.fst x
    have w : f.trio.z i = f.trio.z j := congrArg Prod.snd x
    rw [ports,ports,q,w,f.coarse l]

theorem same (h : f.name o i = f.name o j) (a : Bool)
    (x : t ≤ u i) (y : t ≤ u j) :
    let v := side a (f.ports o i)
    (f.rooms u v).room t i = (f.rooms u v).room t j := by
  cases o with
  | none =>
    cases a
    · exact (room (f.near_symm false)).mpr (one x y (.inl h))
    exact (room (f.near_symm true)).mpr (one x y (.inl h))
  | some e =>
    cases a
    · exact (room (f.near_symm e)).mpr (one x y (.inr h))
    exact (room f.far_symm).mpr (one x y (.inr ⟨e,h⟩))

theorem shared (o : Role) (a : Bool) (i : ι) :
    ∃ p : Role, p ≠ o ∧ ∃ c, side a (f.ports o i) = side c (f.ports p i) := by
  cases o with
  | none => exact ⟨some a,by simp,false,by cases a <;> rfl⟩
  | some e =>
    cases a
    · exact ⟨none,by simp,e,by cases e <;> rfl⟩
    exact ⟨some (!e),by cases e <;> decide,true,rfl⟩

end Board

end
end Voronoi.Suffix
