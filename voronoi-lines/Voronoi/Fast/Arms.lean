import Voronoi.Compression

/-!
# Increasing arms of a walk

The central edge is e. An arm of length n adds n edges and starts
through endpoint a of e. The edge that finishes it is f.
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

inductive Arm (V : Bool → α → β) (S : Finset α) (P : α → α → Prop) :
    α → Bool → ℕ → α → Prop where
  | start {e a} (m : e ∈ S) : Arm V S P e a 0 e
  | step {e f g a n} (m : e ∈ S) (v : V a e = V a f) (p : P e f)
      (tail : Arm V S P f (!a) n g) : Arm V S P e a (n+1) g

namespace Arm

theorem root (l : Arm V S P e a n f) : e ∈ S := by cases l <;> assumption

theorem last (l : Arm V S P e a n f) : f ∈ S := by induction l <;> assumption

theorem zero (l : Arm V S P e a 0 f) : f = e := by cases l; rfl

theorem next (l : Arm V S P e a (n+1) g) :
    ∃ f, V a e = V a f ∧ P e f ∧ Arm V S P f (!a) n g := by
  cases l with | step _ v p d => exact ⟨_,v,p,d⟩

theorem mono (l : Arm V S P e a n f) (sub : S ⊆ T) : Arm V T P e a n f := by
  induction l with
  | start m => exact .start (sub m)
  | step m v p _ ih => exact .step (sub m) v p ih

end Arm

/-- The extra edge changes the end opposite to this role. -/
def role : Bool → ℕ → Bool
  | a, 0 => a
  | a, n+1 => role (!a) n

theorem opposite (a : Bool) (n : ℕ) : role (!a) n = !role a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => exact ih _

theorem toggle (a : Bool) (n : ℕ) : role a (n+1) = !role a n := opposite ..

theorem Arm.prev (l : Arm V S P e a (n+1) g) :
    ∃ f, Arm V S P e a n f ∧ V (role a n) f = V (role a n) g ∧ P f g := by
  induction n generalizing a e with
  | zero =>
    obtain ⟨f,v,p,d⟩ := l.next
    exact ⟨e,.start l.root,d.zero.symm ▸ v,d.zero.symm ▸ p⟩
  | succ n ih =>
    obtain ⟨f,v,p,d⟩ := l.next
    obtain ⟨z,u,h,b⟩ := ih d
    exact ⟨z,.step l.root v p u,h,b⟩

/-- The longer of two opposite arms has the larger final color.
In the usual linear reading of the walk this excludes fast walks.
For length zero this follows from strict ordering at the vertex. -/
structure Clear (V : Bool → α → β) (S : Finset α) (P : α → α → Prop)
    (c : α → ℕ) (h M : ℕ) : Prop where
  cap : ∀ ⦃e⦄, e ∈ S → c e ≤ M
  strict : ∀ ⦃a e f⦄, e ∈ S → f ∈ S → V a e = V a f → P e f → c e < c f
  arms : ∀ ⦃n e a f g⦄, n ≤ h → Arm V S P e a n f →
    Arm V S P e (!a) (n+1) g → c f < c g

end
end Voronoi.Fast
