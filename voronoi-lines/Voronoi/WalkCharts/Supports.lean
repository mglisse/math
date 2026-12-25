import Voronoi.WalkCharts.Edges

/-!
# The two support edges and three further extensions
-/

namespace Voronoi.WalkCharts

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash OffsetWalks
open scoped Classical
noncomputable section

variable {α β : Type} {V : Bool → α × α → β} {E F S T U W : Finset (α × α)}
variable {P Q : α × α → α × α → Prop} {a : Bool} {e f g u v x y z : α × α}
variable {k r n h m i j M : ℕ} {Z : Bool → ℕ → α × α → α × α}
variable {A : Palette 4}

theorem support (w : Refines V) (s : S ⊆ E) (p : Supported V S T P) :
    Supported V (patch E z (m+1) S) (patch E z m T) P := by
  refine ⟨mono p.1 (by omega),?_⟩
  intro e t a
  obtain ⟨j,l⟩ := mem.mp t
  obtain ⟨f,u,v,x⟩ := p.2 e j a
  exact ⟨f,mem.mpr ⟨u,.next l (w v) (s u)⟩,v,x⟩

theorem move (w : Refines V) (s : S ⊆ E) (p : Move V S P a e f)
    (u : Steps E z m e) (l : m+1 ≤ h) :
    Move V (patch E z h S) P a e f ∧ Steps E z (m+1) f := by
  have t := u.next (w p.keep) (s p.new)
  exact ⟨⟨mem.mpr ⟨p.old,u.long (by omega)⟩,mem.mpr ⟨p.new,t.long l⟩,p.keep,p.bigger⟩,t⟩

theorem extra (w : Refines V) (s : T ⊆ E) (p : Reserve V T U P) :
    Reserve V (patch E z (m+3) T) (patch E z m U) P := by
  refine ⟨mono p.sub (by omega),?_⟩
  intro e t a
  obtain ⟨j,l⟩ := mem.mp t
  obtain ⟨x,y,u,b,c,d⟩ := p.extra j a
  obtain ⟨b',j'⟩ := move w s b l (h:=m+3) (by omega)
  obtain ⟨c',l'⟩ := move w s c j' (h:=m+3) (by omega)
  exact ⟨x,y,u,b',c',(move w s d l' le_rfl).1⟩

end
end Voronoi.WalkCharts
