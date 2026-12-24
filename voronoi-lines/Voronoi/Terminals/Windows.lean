import Voronoi.Cohesion.Pair

/-!
# Fixed witnesses bounding the last colors of every arm
-/

namespace Voronoi.Terminals

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

/-- The two comparison paths lie in the original graph. They need no
longer be available after the vertices are split. -/
structure Window (V : Bool → α → β) (E : Finset α)
    (U : Bool → α → γ) (F : Finset α) (W : Finset ι) (D : ι → α → ℕ)
    (P : α → α → Prop) (n : ℕ) (lo hi : Bool → α → α) : Prop where
  left : ∀ ⦃e⦄, e ∈ F → ∀ a, Arm V E P e a n (lo a e)
  right : ∀ ⦃e⦄, e ∈ F → ∀ a, Arm V E P e a n (hi a e)
  valid : ∀ ⦃i⦄, i ∈ W → ∀ ⦃e⦄, e ∈ F → ∀ a, D i (lo a e) ≤ D i (hi a e)
  covers : ∀ ⦃e a f⦄, Arm U F P e a n f →
      ∀ ⦃i⦄, i ∈ W → D i (lo a e) ≤ D i f ∧ D i f ≤ D i (hi a e)

/-- We need just two windows per length and initial edge, one at each end. -/
def Ready (V : Bool → α → β) (E : Finset α)
    (U : Bool → α → γ) (F : Finset α) (W : Finset ι) (D : ι → α → ℕ)
    (P : α → α → Prop) (n : ℕ) :=
  ∀ m ≤ n, ∃ lo hi, Window V E U F W D P m lo hi

theorem start (V : Bool → α → β) (E : Finset α) (W : Finset ι)
    (D : ι → α → ℕ) (P : α → α → Prop) : Ready V E V E W D P 0 := by
  intro m s
  rw [Nat.eq_zero_of_le_zero s]
  refine ⟨fun _ => id,fun _ => id,fun _ p _ => .start p,fun _ p _ => .start p,
    fun _ _ _ _ _ => le_rfl,?_⟩
  intro e a f q i _
  simp [q.zero]

theorem Ready.keep (t : Ready V E U F W D P n) (p : Refines U F Z G) (l : I ⊆ W) :
    Ready V E Z G I D P n := by
  intro m u
  obtain ⟨lo,hi,r⟩ := t m u
  exact ⟨lo,hi,fun _ s => r.left (p.sub s),fun _ s => r.right (p.sub s),
    fun _ i _ s => r.valid (l i) (p.sub s),fun _ _ _ x _ i => r.covers (p.arm x) (l i)⟩

end
end Voronoi.Terminals
