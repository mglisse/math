import Voronoi.AngularOrder.Origin

/-!
# An outer annulus in angular space
-/

namespace Voronoi.AngularOrder

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
open AngularTest
variable {u : Test p} {v : Finset S.label → R3} {g : Canopy.Net R3}
variable {w : g.Cell → ℕ} {D₁ D₂ : ℕ}
variable {B₀ : g.Cell}

/-- Separating the true angle from the radius of the proposed
cell is enough to relate the order to actual angular positions. -/
structure Outer (f : Model S p) (big : Bool) (v : Finset S.label → R3)
    (N : R3) (i : Finset S.label) (Z : ℝ) : Prop where
  pos : 0 < Z
  size : error f big i ≤ 32*Z
  upper : dist (v i) N ≤ 6*Z
  lower : Z ≤ 4*error f big i + 2*dist (v i) N

namespace Origin
variable (h₀ : Origin u B₀ T N)
include h₀

theorem small (l : spacing u*T ≤ D) : 100*dist B₀.center N ≤ D ∧ 100*T ≤ D := by
  have a := mul_le_mul_of_nonneg_right (large u) h₀.pos.le
  have b := mul_le_mul_of_nonneg_right u.one h₀.pos.le
  constructor <;> linarith only [l,a,b,h₀.shift,h₀.pos]

theorem outer (c : Cells u f big I O v g) (mi : i ∈ I)
    (l : spacing u*T ≤ offset g f big v B₀ i) :
    Outer f big v N i (offset g f big v B₀ i) := by
  have h := (mul_pos (positive u) h₀.pos).trans_le l
  obtain ⟨x,y⟩ := h₀.small l
  refine ⟨h,c.size mi h,?_,?_⟩
  · linarith only [h,c.first mi h (le_refl _),x,dist_triangle (v i) B₀.center N]
  have z : offset g f big v B₀ i ≤
      2*error f big i+dist (v i) N+dist B₀.center N+2*T := by
    rw [offset,Node.dist_nodes,max_le_iff]
    have w := (cell g f big v i).pos
    have r := c.near mi
    have b := (c.bounds mi).1
    have p := dist_nonneg (x:=v i) (y:=N)
    have q := dist_nonneg (x:=B₀.center) (y:=N)
    constructor
    · linarith only [h₀.pos,r,b,dist_triangle (cell g f big v i).center (v i) B₀.center,
        dist_triangle_right (v i) B₀.center N]
    rw [abs_le]
    constructor <;> linarith only [w,p,q,b,h₀.radius,B₀.pos,h₀.pos]
  linarith only [z,x,y,h]

theorem distant (c : Cells u f big I O v g) (mi : i ∈ I) (mj : j ∈ I)
    (l : spacing u*T ≤ offset g f big v B₀ i)
    (h : 0 < offset g f big v B₀ j) (d : offset g f big v B₀ j ≤ T)
    (e₀ : f.R.long e i = f.R.long e j) :
    10^6*u.A*error f big i ≤ offset g f big v B₀ i := by
  obtain ⟨x,y⟩ := h₀.small l
  have v₀ : cell g f big v i ≠ cell g f big v j := by
    intro w
    unfold offset at y d
    rw [w] at y
    linarith only [y,d,h₀.pos]
  linarith only [c.apart mi mj e₀ v₀,x,y,c.first mj h d,(h₀.outer c mi l).upper,
    dist_triangle_right (v i) (v j) N,dist_triangle (v j) B₀.center N,h₀.pos]

end Origin

end
end Voronoi.AngularOrder
