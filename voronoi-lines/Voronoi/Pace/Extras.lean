import Voronoi.Dash.Range

/-!
# Getting three extra steps from a reserved path
-/

namespace Voronoi.Pace

open Finset Log Log.Cut Log.Cut.Overlap Compression Fast Chase Dash
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {N B A : ℕ} {U W : Finset ι}
variable {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {Z : Bool → ℕ → α → α} {L R : Bool → α → α}
variable {Q : ι → Finset α → Prop}

theorem three (d : Paths V S T P Z 3) : Reserve V T S P := by
  refine ⟨inside d,?_⟩
  intro e m a
  obtain ⟨x,u,v,xs⟩ := (d.run m a 3 le_rfl).next
  obtain ⟨y,r,w,ys⟩ := xs.next
  obtain ⟨z,l,t,zs⟩ := ys.next
  exact ⟨x,y,z,⟨inside d m,xs.root,by simpa using u,v⟩,
    ⟨xs.root,ys.root,r,w⟩,ys.root,zs.root,l,t⟩

def Extra (V : Bool → α → β) (E : Finset α) (W : Finset ι) (C : ι → α → α → Prop)
    (Q : ι → Finset α → Prop) (Z : Bool → ℕ → α → α) (N k n : ℕ) :=
  Checked E W N k (fun i S => ∃ T, Paths V S T (C i) Z n ∧ Q i T)

theorem begin_with (v : Checked E W N k Q) :
    Extra V E W C Q (fun _ _ => id) N k 0 := by
  intro S s sz U t p
  obtain ⟨i,m,l⟩ := v _ s sz _ t p
  exact ⟨i,m,S,Fast.trivial ..,l⟩

theorem extended (v : Extra V E W C Q Z (3*N) k n)
    (sub : U ⊆ W) (l : Later V E F U C R) : Extra V F U C Q (extend R Z) N k (n+1) := by
  intro S s sz W' t w
  obtain ⟨i,m,T,z,c⟩ := v _ (l.contains s) ((expanded_size ..).trans (Nat.mul_le_mul_left 3 sz))
    W' (t.trans sub) w
  exact ⟨i,m,T,Fast.grow l (t m) s z,c⟩

end
end Voronoi.Pace
