import Voronoi.Screen.First

/-!
# Extending both paths without propagating their old exceptions
-/

namespace Voronoi.Screen

open Finset Fast Homogeneous Cohesion Pivots
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α}
variable {H K R B : α → Finset ι} {l u : Bool → α → α} {t v w : ℕ}

theorem Bounds.extend (c : Bounds V E F W D P H n lo hi) (r : F ⊆ E) (s : G ⊆ F)
    (q : Reserved V F G P l u) (e : Steady V F W P D lo R) (f : Steady V F W P D hi B) :
    Bounds V E G W D P (more H R B l u) (n+1) (prepend lo l) (prepend hi u) := by
  refine ⟨longer c.lower r s (fun a x m => (q a x m).1),
    longer c.upper r s (fun a x m => (q a x m).2.1),?_⟩
  intro j w x a g path
  obtain ⟨y,h,t,v⟩ := path.next
  have b := bracket q s e f w path.root v.root h t
  have z := c.covers w (v.mono (narrow s (grows G H R B l u) _))
  exact ⟨b.1.trans z.1,z.2.trans b.2⟩

theorem advance (c : Ready V E F W D P H n) (r : F ⊆ E) (s : G ⊆ F)
    (q : Reserved V F G P l u) (z : Bounds V E F W D P H n lo hi)
    (e : Steady V F W P D lo R) (f : Steady V F W P D hi B) :
    Ready V E G W D P (more H R B l u) (n+1) := by
  intro i h
  rcases Nat.eq_or_lt_of_le h with rfl|a
  · exact ⟨_,_,z.extend r s q e f⟩
  exact c.keep s (grows G H R B l u) i (Nat.le_of_lt_succ a)

end
end Voronoi.Screen
