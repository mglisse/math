import Voronoi.Screen.Costs

/-!
# The first and last choices bracket the next step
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

def prepend (lo l : Bool → α → α) := fun a x => lo (!a) (l a x)

theorem longer (p : Paths V E F P n lo) (r : F ⊆ E) (s : G ⊆ F)
    (q : ∀ a x, x ∈ G → l a x ∈ Terminals.next V F P a x) :
    Paths V E G P (n+1) (prepend lo l) := by
  intro x m a
  obtain ⟨i,u,v⟩ := mem_filter.mp (q a x m)
  exact .step (r (s m)) u v (p i _)

theorem bracket (q : Reserved V F G P l u) (s : G ⊆ F)
    (e : Steady V F W P D lo R) (f : Steady V F W P D hi B) (w : j ∈ W)
    (m : x ∈ active G (more H R B l u) j) (p : y ∈ active G (more H R B l u) j)
    (h : V a x = V a y) (d : P x y) :
    D j (prepend lo l a x) ≤ D j (lo (!a) y) ∧
      D j (hi (!a) y) ≤ D j (prepend hi u a x) := by
  obtain ⟨z,g⟩ := member.mp m
  obtain ⟨v,t⟩ := member.mp p
  obtain ⟨b,i,k⟩ := q a x z
  have cmp := k y (mem_filter.mpr ⟨s v,h,d⟩)
  obtain ⟨o,w₁,_⟩ := mem_filter.mp b
  obtain ⟨a₂,w₂,_⟩ := mem_filter.mp i
  obtain ⟨_,r,_,b⟩ := no_more g a
  obtain ⟨r',_,b',_⟩ := no_more t a
  exact ⟨e w o (s v) (w₁.symm.trans h) cmp.1 r r',
    f w (s v) a₂ (h.symm.trans w₂) cmp.2 b' b⟩

end
end Voronoi.Screen
