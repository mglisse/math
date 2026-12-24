import Voronoi.Chase.Observations

/-!
# Read the reserved paths starting at the two distant vertices
-/

namespace Voronoi.Chase

open Finset Fast Compression
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T U W : Finset α}
variable {P Q : α → α → Prop} {a : Bool} {e f g x y z u v w : α}
variable {c : α → ℕ} {p q : Track α} {Z : Bool → ℕ → α → α}

theorem continued (s : Paths V S T P Z (h+1)) (l : Arm V S P e a n f) (t : i ≤ h) :
    Arm V T P e a (n+(i+1)) (Z (role a n) (i+1) f) :=
  append (l.mono (inside s)) (s.run l.last _ _ (by omega))

theorem tracks (s : Paths V S T P Z (h+1)) (cl : Clear V T P c (k+(h+1)) M) :
    Along V S P (record c Z) h M k := by
  refine ⟨initial_rules s cl,?_,?_⟩
  · intro n a e f d t i l
    obtain ⟨z,b,u,v,rfl⟩ := d
    have r := continued s v l
    rw [toggle,opposite,Bool.not_not,show n+1+(i+1) = n+(i+1)+1 by omega] at r
    exact cl.arms (n:=n+(i+1)) (by omega) (continued s u l) r
  · intro n a e f g d y t i l
    obtain ⟨z,b,u,v,rfl⟩ := d
    have w := one v (g:=g) (by rwa [toggle,opposite,Bool.not_not])
    have r := continued s w l.le
    rw [toggle,toggle,opposite,Bool.not_not,show n+1+1+(i+1) = n+(i+1+1)+1 by omega] at r
    exact cl.arms (n:=n+(i+1+1)) (by omega) (continued s u (show i+1 ≤ h from l)) r

end
end Voronoi.Chase
