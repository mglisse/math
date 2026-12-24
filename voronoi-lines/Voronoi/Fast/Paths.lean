import Voronoi.Fast.Arms

/-!
# Attaching an increasing path to each incident vertex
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

structure Paths (V : Bool → α → β) (S T : Finset α) (P : α → α → Prop)
    (Z : Bool → ℕ → α → α) (h : ℕ) : Prop where
  start : ∀ a e, Z a 0 e = e
  run : ∀ ⦃e⦄, e ∈ S → ∀ a i, i ≤ h → Arm V T P e a i (Z a i e)
  vertex : ∀ ⦃e f a⦄, V a e = V a f → ∀ i, i < h → Z a (i+1) e = Z a (i+1) f
  link : ∀ ⦃e⦄, e ∈ S → ∀ a i, i < h →
    P (Z a i e) (Z a (i+1) e) ∧ ∃ x, V x (Z a i e) = V x (Z a (i+1) e)

theorem trivial (V : Bool → α → β) (S : Finset α) (P : α → α → Prop) :
    Paths V S S P (fun _ _ => id) 0 := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · intro e m a i t
    rw [Nat.eq_zero_of_le_zero t]
    exact .start m
  · intro e f a eq i t; omega
  · intro e m a i t; omega

def extend (R : Bool → α → α) (Z : Bool → ℕ → α → α) : Bool → ℕ → α → α
  | _, 0, e => e
  | a, i+1, e => Z (!a) i (R a e)

theorem grow (r : Later V E F W C R) {j : ι} (w : j ∈ W) (sub : S ⊆ F)
    (s : Paths V (expandSet R S) T (C j) Z h) : Paths V S T (C j) (extend R Z) (h+1) := by
  refine ⟨fun _ _ => rfl,?_,?_,?_⟩
  · rintro e m a (_|i) t
    · exact .start (s.run (expanded m) a 0 (Nat.zero_le _)).root
    have d := s.run (in_expanded m a) (!a) i (by omega)
    have l := (s.run (expanded m) a 0 (Nat.zero_le _)).root
    exact .step l (r.atEnd (sub m) a).2.symm (r.order (sub m) a j w) (by simpa using d)
  · intro e f a eq i _
    rw [extend,extend,r.fixed eq]
  · rintro e m a (_|i) t
    · rw [extend,extend,s.start]
      exact ⟨r.order (sub m) _ _ w,_,(r.atEnd (sub m) a).2.symm⟩
    exact s.link (in_expanded m a) (!a) i (by omega)

end
end Voronoi.Fast
