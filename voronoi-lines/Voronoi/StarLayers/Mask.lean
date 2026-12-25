import Voronoi.StarLayers.Blocks

/-!
# The matched masks freeze the order at each end
-/

namespace Voronoi.StarLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {D : Bool → ι → α → ℕ}
variable {m n h d b k i M r p t : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {A : Bool → α → Finset α} {L : Bool → Finset ι}

theorem mask (s : Split V E F (pattern D) W A L) (u : I ⊆ W) (l : j ∈ I)
    (t : ∀ i ∈ I, ∀ a, i ∈ L a ↔ j ∈ L a) {w : ι} (o : w ∈ I)
    (m : e ∈ F) (n : f ∈ F) (x : A a e = A a f) (v : earlier (D a j) e f) :
    earlier (D a w) e f := by
  have ne := unequal v
  have r := (s.same m n x ne (u o)).symm.trans ((t w o a).trans (s.same m n x ne (u l)))
  rcases alt (fun _ => 0) ne with b|b
  · exact ((r.mpr (.inl ⟨b,v⟩)).resolve_right fun q => never b q.1).2
  exact (alt (D a w) ne).resolve_right fun z =>
    (r.mp (.inr ⟨b,z⟩)).elim (fun y => never b y.1) (fun y => never v y.2)

structure Fixed (U : Bool → α → γ) (F : Finset α) (I : Finset ι)
    (D : Bool → ι → α → ℕ) (P : α → α → Prop) : Prop where
  tournament : Log.Tournament fun _ : Unit => P
  agree : ∀ ⦃j⦄, j ∈ I → ∀ ⦃e f a⦄, e ∈ F → f ∈ F → U a e = U a f →
    P e f → earlier (D a j) e f

end
end Voronoi.StarLayers
