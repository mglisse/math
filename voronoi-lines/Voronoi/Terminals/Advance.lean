import Voronoi.Terminals.Last

/-!
# Extremal continuations chosen independently of the layer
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

def FirstLast (Z : Bool → α → δ) (G : Finset α) (P : α → α → Prop)
    (a : Bool) (x y z : α) :=
  y ∈ next Z G P a x ∧ z ∈ next Z G P a x ∧
  ∀ e ∈ next Z G P a x, (y = e ∨ P y e) ∧ (e = z ∨ P e z)

theorem choices (p : Strict G P) (t : ∀ ⦃x y⦄, x ≠ y → P x y ∨ P y x)
    (w : ∀ x ∈ S, ∀ a, (next Z G P a x).Nonempty) :
    ∃ (l r : Bool → α → α), ∀ a x, x ∈ S → FirstLast Z G P a x (l a x) (r a x) := by
  have g (a : Bool) (x : α) : ∃ y z, x ∈ S → FirstLast Z G P a x y z := by
    by_cases m : x ∈ S
    · obtain ⟨y,h,z,b,c⟩ := ends (p.sub (inside ..)) t (w x m a)
      exact ⟨y,z,fun _ => ⟨h,b,c⟩⟩
    exact ⟨x,x,fun h => (m h).elim⟩
  choose l r q using g
  exact ⟨l,r,q⟩

theorem increase (u : Window V E U F W D P n lo hi) (q : Refines U F Z G)
    (d : DisjointEnds Z G W D P lo hi)
    (x : e ∈ next Z G P a g) (y : f ∈ next Z G P a g)
    (t : e = f ∨ P e f) (w : j ∈ W) :
    D j (lo (!a) e) ≤ D j (lo (!a) f) ∧ D j (hi (!a) e) ≤ D j (hi (!a) f) := by
  rcases t with rfl|b
  · exact ⟨le_rfl,le_rfl⟩
  obtain ⟨m,v,_⟩ := mem_filter.mp x
  obtain ⟨s,r,_⟩ := mem_filter.mp y
  have z := (d m s (v.symm.trans r) b w).le
  exact ⟨(u.valid w (q.sub m) _).trans z,z.trans (u.valid w (q.sub s) _)⟩

theorem longer (p : Refines V E Z G) (m : x ∈ G)
    (s : y ∈ next Z G P a x) (t : Arm V E P y (!a) n f) :
    Arm V E P x a (n+1) f := by
  obtain ⟨v,u,l⟩ := mem_filter.mp s
  exact .step (p.sub m) (p.same m v u) l t

end
end Voronoi.Terminals
