import Voronoi.Screen.Active

/-!
# Keeping the old bounds while adding exceptions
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

theorem start (V : Bool → α → β) (E : Finset α) (W : Finset ι)
    (D : ι → α → ℕ) (P : α → α → Prop) : Ready V E E W D P (fun _ => ∅) 0 := by
  intro m s
  rw [Nat.eq_zero_of_le_zero s]
  refine ⟨fun _ => id,fun _ => id,fun _ p _ => .start p,fun _ p _ => .start p,
    fun _ _ _ _ _ q => ?_⟩
  simp [q.zero]

theorem Ready.keep (z : Ready V E F W D P H n) (s : G ⊆ F) (e : Enlarges G H K) :
    Ready V E G W D P K n := by
  intro m l
  obtain ⟨lo,hi,p⟩ := z m l
  exact ⟨lo,hi,fun _ u => p.lower (s u),fun _ u => p.upper (s u),
    fun _ w _ _ _ a => p.covers w (a.mono (narrow s e _))⟩

/-- Each continuation uses its own comparisons and the comparisons
of both reserved alternatives at that vertex. -/
def more (H R B : α → Finset ι) (l u : Bool → α → α) (x : α) : Finset ι :=
  H x ∪ ((R x ∪ R (l false x) ∪ R (l true x)) ∪ (B x ∪ B (u false x) ∪ B (u true x)))

theorem grows (G : Finset α) (H R B : α → Finset ι) (l u : Bool → α → α) :
    Enlarges G H (more H R B l u) :=
  fun _ _ => subset_union_left

def Reserved (V : Bool → α → β) (F G : Finset α) (P : α → α → Prop)
    (l u : Bool → α → α) :=
  ∀ a x, x ∈ G → Terminals.FirstLast V F P a x (l a x) (u a x)

end
end Voronoi.Screen
