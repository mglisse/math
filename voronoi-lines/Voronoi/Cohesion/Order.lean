import Voronoi.Homogeneous.Common
import Voronoi.Fast.Extensions

/-!
# A common order at every copy of a vertex
-/

namespace Voronoi.Cohesion

open Finset Fast Homogeneous
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

/-- Only the incident pairs have to agree with the order P. Its
extension to the other pairs will be used to take extrema. -/
structure Agrees (V : Bool → α → β) (E : Finset α) (W : Finset ι)
    (D : ι → α → ℕ) (P : α → α → Prop) : Prop where
  strict : Strict E P
  total : ∀ ⦃e f⦄, e ≠ f → P e f ∨ P f e
  order : ∀ ⦃i⦄, i ∈ W → ∀ ⦃e f a⦄, e ∈ E → f ∈ E → V a e = V a f →
    P e f → earlier (D i) e f

theorem step (l : earlier c e f) (t : earlier c f g) : earlier c e g := by
  rcases l with l|⟨b,w⟩ <;> rcases t with t|⟨q,y⟩
  · exact .inl (l.trans t)
  · exact .inl (l.trans_eq q)
  · exact .inl (b.trans_lt t)
  · exact .inr ⟨b.trans q,_root_.trans w y⟩

theorem unequal (l : earlier c e f) : e ≠ f := (wins (fun _ : Unit => c)).diff () e f l

theorem alt (c : α → ℕ) (ne : e ≠ f) : earlier c e f ∨ earlier c f e :=
  or_iff_not_imp_left.mpr ((wins (fun _ : Unit => c)).flip () ne)

theorem never (l : earlier c e f) : ¬earlier c f e :=
  fun t => unequal (step l t) rfl

theorem ordered (c : α → ℕ) (E : Finset α) : Strict E (earlier c) :=
  ⟨fun _ _ w => unequal w rfl,fun _ _ _ _ _ _ => step⟩

def sameAs (c : α → ℕ) (D : ι → α → ℕ) (_ : Bool) (i : ι) (e f : α) :=
  earlier c e f ∧ earlier (D i) e f

theorem strict (c : α → ℕ) (D : ι → α → ℕ) (E : Finset α) (a : Bool) (i : ι) :
    Strict E (sameAs c D a i) :=
  ⟨fun _ _ l => unequal l.1 rfl,fun _ _ _ _ _ _ u v => ⟨step u.1 v.1,step u.2 v.2⟩⟩

end
end Voronoi.Cohesion
