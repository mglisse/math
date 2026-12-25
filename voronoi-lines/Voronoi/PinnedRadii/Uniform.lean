import Voronoi.PinnedRadii.Edge

/-!
# A common subsequence for incident edges with the same code
-/

namespace Voronoi.PinnedRadii

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N T X Y U V W O : R3} {a d m r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {D L : ℝ}
variable {I J : Fin n → Finset S.label} {g₀ : RayGrid}
variable {I₀ J₀ : Fin (steps n) → Finset S.label} {a₁ a₂ : Fin n}

variable {g : RayGrid} {I' J' : Fin (count g n) → Finset S.label} {m₀ : Color g n}

def takeRow (m₀ : Color g n) (i : Fin n) : Fin (count g n) := m₀.1 (pos i)

theorem Coded.mono (a : Coded g n S c B x y I' m₀) : StrictMono (takeRow m₀) :=
  a.1.comp increasing

omit [Fintype β] in
/-- Two incident edges use the origin attached to their common first
vertex. Each chooses its code independently of all the other edges.
The conclusion includes the case of one edge compared to itself. -/
theorem Boost.radii (b : Boost c B A K R D L) (p : Link S c B A K R x y z I' J')
    (l : Coded g n S c B x y I' m₀) (r : Coded g n S c B x z J' m₀)
    (sl : Locked S name K (slope S)) (vl : Locked S name K (volume S))
    (eq : name x y = name x z) (lt : a₁ < a₂) :
    L*S.r (I' (takeRow m₀ a₁)) ≤ S.r (J' (takeRow m₀ a₂)) := by
  have t := p.pick l.1
  have u := l.2.1
  have v := r.2.1
  cases h : m₀.2.1 with
  | none =>
    rw [h] at u v
    refine b.above t u v vl eq ?_ lt
    exact (g.close _ _ (t.right.mixed (here x z) (pos a₁)).axis_unit.le
      (t.left.mixed (here x y) (pos a₁)).axis_unit.le (r.2.2.trans l.2.2.symm)).le
  | some a =>
    rw [h] at u v
    exact b.below t u v sl eq lt

end
end Voronoi.PinnedRadii
