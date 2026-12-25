import Voronoi.OrderedLayers.Ranks

/-!
# One order for each comparison word
-/

namespace Voronoi.OrderedLayers

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {p t : ℕ} {L : Finset (Finset ι)} {v : α → β}

def word (D : ι → α → ℕ) (W : Finset ι) (x y : α) : Finset ι :=
  W.filter fun i => earlier (D i) x y

theorem mem (w : j ∈ W) : j ∈ word D W x y ↔ earlier (D j) x y := by
  simp [word,w]

def before (c : α → ℕ) (D : ι → α → ℕ) (W J : Finset ι) (x y : α) :=
  earlier c x y ∧ word D W x y = J

theorem before.atLayer (p : before c D W J x y) (w : j ∈ W) :
    j ∈ J ↔ earlier (D j) x y := by
  rw [← p.2]
  exact mem w

theorem before.reverse (p : before c D W J x y) (w : j ∈ W) (l : j ∉ J) :
    earlier (D j) y x := (alt _ (unequal p.1)).resolve_left fun a => l ((p.atLayer w).mpr a)

theorem order (c : α → ℕ) (D : ι → α → ℕ) (W J : Finset ι) (S : Finset α) :
    Strict S (before c D W J) := by
  refine ⟨fun _ _ l => unequal l.1 rfl,?_⟩
  intro x y z _ _ _ l t
  refine ⟨step l.1 t.1,?_⟩
  ext i
  by_cases s : i ∈ W
  · rw [mem s]
    exact ⟨fun v => Classical.byContradiction fun a => never v (step (t.reverse s a) (l.reverse s a)),
      fun v => step ((l.atLayer s).mp v) ((t.atLayer s).mp v)⟩
  rw [← l.2]
  simp [word,s]

theorem whole (s : J ⊆ W) (z : IsChain (before c D W J) (S : Set α)) :
    Pattern (sameAs c D a) W J S := by
  refine ⟨s,?_,?_⟩
  · intro j l x b y d ne
    rcases z b d ne with w|w
    · exact .inl ⟨w.1,(w.atLayer (s l)).mp l⟩
    exact .inr ⟨w.1,(w.atLayer (s l)).mp l⟩
  intro j u l x b y d ne p
  have t := (z b d ne).resolve_right (fun k => never p.1 k.1)
  exact l ((t.atLayer u).mpr p.2)

end
end Voronoi.OrderedLayers
