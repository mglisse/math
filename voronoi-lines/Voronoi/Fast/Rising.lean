import Voronoi.Fast.Paths

/-!
# From the two arms to the three compression inequalities
-/

namespace Voronoi.Fast

open Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {Y : Track α} {Z : Bool → ℕ → α → α}
variable {C : ι → α → α → Prop} {U W : Finset ι}
variable {L R : Bool → α → α} {D : ι → α → ℕ}
variable {N B A : ℕ}

def record (c : α → ℕ) (Z : Bool → ℕ → α → α) : Track α :=
  fun a i e => c (Z a (i+1) e)

theorem rules (s : Paths V S T P Z (h+1)) (clear : Clear V T P c (h+1) M) :
    Rules V S P (record c Z) h M := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro e m a i t
    exact clear.cap (s.run m a (i+1) (by omega)).last
  · intro e f _ _ a eq i t
    exact congrArg c (s.vertex eq i (by omega))
  · intro e m a i t
    obtain ⟨l,x,eq⟩ := s.link m a (i+1) (by omega)
    exact clear.strict (s.run m a (i+1) (by omega)).last (s.run m a (i+2) (by omega)).last eq l
  · intro e m a i t
    exact clear.arms (n:=i+1) (by omega)
      (s.run m a _ (by omega)) (s.run m (!a) (i+2) (by omega))
  · intro e f m n a eq l i t
    have d := s.run n a (i+1) (by omega)
    have z : Arm V T P f (!(!a)) (i+1) (Z a (i+1) f) := by simpa using d
    have y := s.run m a (i+1) (by omega)
    exact clear.arms (by omega) y (.step y.root eq l z)
  · intro a e f g u i t
    have d := s.run u.last (!a) (i+1) (by omega)
    have v := (s.run u.middle a 0 (Nat.zero_le _)).root
    have z : Arm V T P f (!(!a)) (i+2) (Z (!a) (i+1) g) := by
      rw [Bool.not_not]
      exact .step v u.two u.finish d
    have y := s.run u.first a (i+2) (by omega)
    exact clear.arms (by omega) y (.step y.root u.one u.rise z)

end
end Voronoi.Fast
