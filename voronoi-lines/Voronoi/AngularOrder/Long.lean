import Voronoi.AngularOrder.Cells

/-!
# Separation of different angular times on a long pair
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
namespace Cells
variable (c₀ : Cells u f big I O v g)
include c₀

theorem nearby (mi : i ∈ I) (mj : j ∈ I)
    (h : dist (v i) (v j) ≤ 10^10*u.A*error f big i) :
    dist (normalAt f i) (normalAt f j) ≤
      10^12*u.A * max (error f big i) (error f big j) := by
  have t := c₀.accurate i mi
  have r := c₀.accurate j mj
  unfold AngularTest.radius at t r
  linarith only [h,t,r,mul_pos u.pos (actual f big (c₀.mem mi)),
    mul_le_mul_of_nonneg_left (le_max_left (error f big i) (error f big j)) u.pos.le,
    mul_le_mul_of_nonneg_left (le_max_right (error f big i) (error f big j)) u.pos.le,
    dist_triangle_left (normalAt f i) (normalAt f j) (v i),
    dist_triangle (v i) (v j) (normalAt f j)]

theorem fix (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.long e i = f.R.long e j)
    (h : dist (v i) (v j) ≤ 10^10*u.A*error f big i) :
    Guard.band S i = Guard.band S j ∧ cell g f big v i = cell g f big v j := by
  have t := c₀.nearby mi mj h
  obtain ⟨eq,l⟩ := c₀.compare mi mj a u.allows t
  rw [dist_comm,max_comm] at t
  have y := (c₀.compare mj mi a.symm u.allows t).2
  have q : level f big i = level f big j := by
    rcases lt_trichotomy (level f big i) (level f big j) with d|d|d
    · have r := c₀.sparse _ mi _ mj d
      unfold level at *
      omega
    · exact d
    have r := c₀.sparse _ mj _ mi d
    unfold level at *
    omega
  refine ⟨eq,?_⟩
  by_contra v₀
  have z := c₀.color _ mi _ mj q v₀
  rw [←c₀.scale mi] at z
  unfold shade at z
  have p := (cell g f big v i).pos
  linarith only [p,z,h,mul_le_mul_of_nonneg_right u.large p.le,
    mul_le_mul_of_nonneg_left (c₀.bounds mi).2 u.pos.le]

theorem same (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.long e i = f.R.long e j)
    (h : cell g f big v i ≤ cell g f big v j) :
    Guard.band S i = Guard.band S j ∧ cell g f big v i = cell g f big v j := by
  apply c₀.fix mi mj a
  linarith only [c₀.comparable mi mj h,(c₀.bounds mi).1,
    mul_le_mul_of_nonneg_right u.large (actual f big (c₀.mem mi)).le,actual f big (c₀.mem mi)]

theorem apart (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.long e i = f.R.long e j)
    (h : cell g f big v i ≠ cell g f big v j) :
    10^10*u.A*error f big i < dist (v i) (v j) :=
  lt_of_not_ge (fun t => h (c₀.fix mi mj a t).2)

end Cells

end
end Voronoi.AngularOrder
