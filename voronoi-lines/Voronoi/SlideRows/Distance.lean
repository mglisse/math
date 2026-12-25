import Voronoi.SlideRows.Near

/-!
# All later contacts move by an amount comparable to the later radius
-/

namespace Voronoi.SlideRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {u₀ : Z → Fin n} {u₁ : Fin b → Z → Fin n}
variable {Y : Z → R3} {T : Table S Z b} {r₁ : Fin b → Z → ℝ}

theorem compare (s : Scene f) (p : Beam.Pair f e i i')
    (r : 256*(s.fine i).radius ≤ (s.fine i').radius) {x : S.label}
    (l : x = f.R.atEnd e i ∨ x = f.R.z i) :
    (s.fine i').radius ≤ dist (S.Q i' x) (f.pos i) ∧
    dist (S.Q i' x) (f.pos i) ≤ 10^23*(s.fine i').radius := by
  have a := (s.low p.mem).2
  obtain ⟨b,c⟩ := s.low p.later
  have h := Scene.any f p.mem (p.first.hit.mem_of l)
  obtain ⟨v,u⟩ := p.contacts l
  have d : 16*S.d i ≤ S.d i' := by linarith only [a,r,b]
  constructor
  · linarith only [d,b,h,u,(s.fine i').pos,dist_triangle_right (S.Q i' x) (S.Q i x) (f.pos i)]
  linarith only [d,c,h,v,(s.fine i').pos,dist_triangle (S.Q i' x) (S.Q i x) (f.pos i)]

end
end Voronoi.SlideRows
