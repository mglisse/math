import Voronoi.AngularOrder.Short

/-!
# Changing the origin to an actual normal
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

def spacing (u : Test p) := 10^18*u.A^4

theorem beyond (u : Test p) : 10^18*u.A^3 ≤ spacing u :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ u.one (by decide : (3:ℕ) ≤ 4)) (by norm_num)

theorem large (u : Test p) : 10^18*u.A ≤ spacing u :=
  mul_le_mul_of_nonneg_left (by simpa using pow_le_pow_right₀ u.one (by decide : (1:ℕ) ≤ 4))
    (by norm_num)

theorem positive (u : Test p) : 0 < spacing u := by linarith only [large u,u.one]

def offset (g : Canopy.Net R3) (f : Model S p) (big : Bool) (v : Finset S.label → R3)
    (B : g.Cell) (i : Finset S.label) := dist (cell g f big v i) B

/-- At the innermost retained annulus we may take the actual
normal of any one observation. -/
structure Origin (u : Test p) (B : g.Cell) (T : ℝ) (N : R3) : Prop where
  pos : 0 < T
  radius : B.radius ≤ 2*T
  shift : dist B.center N ≤ 10^6*u.A*T

namespace Cells
variable (c₀ : Cells u f big I O v g)
include c₀

theorem size (mi : i ∈ I) (h : 0 < offset g f big v B₀ i) :
    error f big i ≤ 32*offset g f big v B₀ i := by
  unfold offset
  linarith only [(c₀.bounds mi).2,Node.small (dist_pos.mp h)]

theorem first (mi : i ∈ I) (h : 0 < offset g f big v B₀ i)
    (d : offset g f big v B₀ i ≤ T) : dist (v i) B₀.center ≤ 5*T := by
  have a := Node.small (dist_pos.mp h)
  have w := d
  rw [offset,Node.dist_nodes,max_le_iff] at w
  unfold offset at d
  linarith only [c₀.near mi,w.1,a,d,dist_triangle_left (v i) B₀.center (cell g f big v i).center]

theorem origin (mk : k ∈ I) (h : 0 < offset g f big v B₀ k)
    (d : offset g f big v B₀ k ≤ T) : Origin u B₀ T (normalAt f k) := by
  have a := c₀.accurate _ mk
  unfold AngularTest.radius at a
  refine ⟨h.trans_le d,(Horizon.small h (show offset g f big v B₀ k ∈
    Set.Icc (offset g f big v B₀ k) T from ⟨le_rfl,d⟩)).2,?_⟩
  have s := (c₀.size mk h).trans (mul_le_mul_of_nonneg_left d (by norm_num))
  linarith only [a,c₀.first mk h d,mul_le_mul_of_nonneg_left s u.pos.le,
    mul_le_mul_of_nonneg_right u.one (h.trans_le d).le,h.trans_le d,
    dist_triangle_left B₀.center (normalAt f k) (v k)]

end Cells

end
end Voronoi.AngularOrder
