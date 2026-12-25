import Voronoi.GraphCopies.Graph

/-!
# Separating repeated partners at a single star
-/

namespace Voronoi.GraphCopies

open Finset Endpoint StarTriples Compression OffsetOrder
open scoped Classical
noncomputable section

variable {Z α β γ : Type} {E H : Finset Z} {V : Bool → Z → β} {l : Z → α × α}
variable {L n m k b J : ℕ} {a : Bool} {e x y z u v : Z} {j : β}
variable {F : Z → γ}

def number (E : Finset Z) (p : E.card ≤ L) (x : Z) : Fin (L+1) :=
  if h : x ∈ E then
    ⟨(Fintype.equivFin ↥E ⟨x,h⟩).val,by
      have q := (Fintype.equivFin ↥E ⟨x,h⟩).isLt
      have := Fintype.card_coe E
      omega⟩
  else 0

theorem number_inj (p : E.card ≤ L) (m : x ∈ E) (n : y ∈ E)
    (t : number E p x = number E p y) : x = y := by
  rw [number,number,dif_pos m,dif_pos n] at t
  have v := congrArg Fin.val t
  exact congrArg Subtype.val ((Fintype.equivFin ↥E).injective (Fin.ext v))

def code (p : Bounded V l E L) (a : Bool) (x : Z) :=
  number _ (p.limit a (V a x) (l x)) x

theorem code_inj (p : Bounded V l E L) (m : x ∈ E) (n : y ∈ E)
    (t : V a x = V a y) (u : l x = l y) (h : code p a x = code p a y) : x = y := by
  unfold code at h
  simp only [t,u] at h
  exact number_inj _ (mem_filter.mpr ⟨m,t,u⟩) (mem_filter.mpr ⟨n,rfl,rfl⟩) h

end
end Voronoi.GraphCopies
