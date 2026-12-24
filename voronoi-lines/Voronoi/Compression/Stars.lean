import Voronoi.Compression.Stamp

/-!
# Small tests at a common vertex

In these tests every edge in the star has a smaller and a larger
edge at its opposite end. The stars on the two sides can use
different layers.
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

structure Hub (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (a : Bool) (T : Finset α) : Prop where
  size : T.card = 66
  sub : T ⊆ S
  center : ∀ ⦃f g⦄, f ∈ T → g ∈ T → V a f = V a g
  total : ∀ ⦃f g⦄, f ∈ T → g ∈ T → f ≠ g → P f g ∨ P g f
  earlier : ∀ ⦃f⦄, f ∈ T → ∃ e ∈ S, V (!a) e = V (!a) f ∧ P e f
  later : ∀ ⦃f⦄, f ∈ T → ∃ e ∈ S, V (!a) f = V (!a) e ∧ P f e

namespace Hub

theorem rev (u : Hub V S P a T) : Hub V S (rev P) a T := by
  refine ⟨u.size,u.sub,u.center,fun _ _ m n ne => (u.total m n ne).symm,?_,?_⟩
  · intro f m
    obtain ⟨e,s,x,t⟩ := u.later m
    exact ⟨e,s,x.symm,t⟩
  · intro f m
    obtain ⟨e,s,x,t⟩ := u.earlier m
    exact ⟨e,s,x.symm,t⟩

theorem pair (u : Hub V S P a T) : ∃ f ∈ T, ∃ g ∈ T, P f g := by
  obtain ⟨f,m,g,n,ne⟩ := one_lt_card.mp (show 1 < T.card by rw [u.size]; decide)
  rcases u.total m n ne with l|l
  · exact ⟨f,m,g,n,l⟩
  · exact ⟨g,n,f,m,l⟩

theorem front (u : Hub V S P a T) (m : f ∈ T) (n : g ∈ T) (t : P f g) :
    ∃ e, Turn V S P a e f g := by
  obtain ⟨e,s,x,l⟩ := u.earlier m
  exact ⟨e,s,u.sub m,u.sub n,x,u.center m n,l,t⟩

theorem rear (u : Hub V S P a T) (m : f ∈ T) (n : g ∈ T) (t : P f g) :
    ∃ e, Turn V S P (!a) f g e := by
  obtain ⟨e,s,x,l⟩ := u.later n
  exact ⟨e,u.sub m,u.sub n,s,by simpa using u.center m n,x,t,l⟩

theorem walk (u : Hub V S P a T) : ∃ e f g, Turn V S P a e f g := by
  obtain ⟨f,m,g,n,t⟩ := u.pair
  obtain ⟨e,h⟩ := u.front m n t
  exact ⟨e,f,g,h⟩

end Hub

def Rich (V : Bool → α → β) (h M : ℕ) (c : Stamp h) :=
  ∀ a : Bool, ∃ S T P p, Hub V S P a T ∧ Rules V S P p h M ∧ ∀ e ∈ S, stamp h p e = c

def Plentiful (V : Bool → α → β) (H M : ℕ) (c : Palette H) :=
  ∀ a : Bool, ∃ S T P p, Hub V S P a T ∧ Rules V S P p (2*H) M ∧ ∀ e ∈ S, paint H M p e = c

variable {c : Palette H}

theorem Plentiful.full (u : Plentiful V H M c) : Rich V (2*H) M c.1 := by
  intro a
  obtain ⟨S,T,P,p,k,o,z⟩ := u a
  exact ⟨S,T,P,p,k,o,fun e m => congrArg Prod.fst (z e m)⟩

theorem Plentiful.last (u : Plentiful V H M c) : Rich V H M c.2.1 := by
  intro a
  obtain ⟨S,T,P,p,k,o,z⟩ := u a
  exact ⟨S,T,P,_,k,o.suffix,fun e m => congrArg (fun w : Palette H => w.2.1) (z e m)⟩

theorem Plentiful.first (u : Plentiful V H M c) : Rich V H M c.2.2 := by
  intro a
  obtain ⟨S,T,P,p,k,o,z⟩ := u a
  exact ⟨S,T,_,_,k.rev,o.back,fun e m => congrArg (fun w : Palette H => w.2.2) (z e m)⟩

end
end Voronoi.Compression
