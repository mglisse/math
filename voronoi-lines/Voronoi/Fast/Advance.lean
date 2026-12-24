import Voronoi.Fast.Total

/-!
# An induction principle for the two arms

If two arms have lengths n and n+1 then the last edges both
changed the same endpoint role. Remove the last edge of each arm.
The shorter comparison is now about the opposite role.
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

structure Move (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (a : Bool) (e f : α) : Prop where
  old : e ∈ S
  new : f ∈ S
  keep : V (!a) e = V (!a) f
  bigger : P e f

structure Progress (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (A : Bool → α → α → Prop) : Prop where
  start : ∀ ⦃a e f⦄, Move V S P a e f → A a e f
  grow : ∀ ⦃a e f g z⦄, Move V S P a e g → Move V S P a f z → A (!a) e f → A a g z

theorem Progress.compare {A : Bool → α → α → Prop} (d : Progress V S P A)
    (u : Arm V S P e a n f) (v : Arm V S P e (!a) (n+1) g) :
    A (role a n) f g := by
  induction n generalizing f g with
  | zero =>
    obtain ⟨x,t,h,l⟩ := v.prev
    rw [u.zero,← t.zero]
    exact d.start ⟨t.last,v.last,h,l⟩
  | succ n ih =>
    obtain ⟨x,r,h,l⟩ := u.prev
    obtain ⟨y,s,k,m⟩ := v.prev
    rw [toggle]
    rw [toggle,opposite,Bool.not_not] at k
    exact d.grow ⟨r.last,u.last,by simpa using h,l⟩ ⟨s.last,v.last,by simpa using k,m⟩
      (by simpa using ih r s)

theorem Progress.proper {A : Bool → α → α → Prop} (d : Progress V S (ascend c) A)
    (cap : ∀ ⦃e⦄, e ∈ S → c e ≤ M)
    (adj : ∀ ⦃a e f⦄, e ∈ S → f ∈ S → V a e = V a f → e ≠ f → c e ≠ c f)
    (lt : ∀ ⦃a e f⦄, e ∈ S → f ∈ S → A a e f → c e < c f) (h : ℕ) :
    Proper V S c h M :=
  ⟨cap,adj,fun _ _ _ _ _ _ u v => lt u.last v.last (d.compare u v)⟩

end
end Voronoi.Fast
