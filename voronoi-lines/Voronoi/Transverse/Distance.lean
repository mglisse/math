import Voronoi.Transverse.Places
import Voronoi.Transverse.Order

/-!
# Consequences of one separated annulus
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3 χ} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {E : Type} [MetricSpace E] {T : R3 → E}
variable {X₀ : Finset S.label → R3} {g₀ : Finset S.label → Finset S.label}
variable {w : Finset S.label → ℝ}

namespace Places
variable (a : Places S T w X₀ g₀)
include a

theorem error (hi : i ∈ S.M) (hj : j ∈ S.M)
    (len : R = dist (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j)) (p : 0 < R) :
    w i ≤ 40*R ∧
    99*R/100 ≤ dist (plot T w X₀ i) (reprPt T w X₀ g₀ j) ∧
    dist (plot T w X₀ i) (reprPt T w X₀ g₀ j) ≤ 101*R/100 := by
  obtain ⟨v,h⟩ := a.apart hi hj (p.trans_eq len)
  refine ⟨v.trans_eq (by rw [len]),?_,?_⟩
  · linarith only [len,h,dist_triangle_left (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j) (plot T w X₀ i)]
  · linarith only [len,h,dist_triangle (plot T w X₀ i) (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j)]

theorem far (hi : i ∈ S.M) (hj : j ∈ S.M)
    (len : R = dist (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j)) (p : 0 < R)
    (big : 100*w i < R) (reserved : 10*w (g₀ j) ≤ R) (l) (hl : l ∈ i) :
    R/2 ≤ dist (T (S.Q i l)) (T (X₀ (g₀ j))) ∧ dist (T (S.Q i l)) (T (X₀ (g₀ j))) ≤ 2*R := by
  obtain ⟨_,v,u⟩ := a.error hi hj len p
  change _ ≤ dist (plot T w X₀ i) (plot T w X₀ (g₀ j)) at v
  rw [plots] at v
  have small : |w i-w (g₀ j)| < 99*R/100 := by
    rw [abs_lt]
    constructor <;> linarith only [p,big,reserved,a.positive i hi,
      a.positive (g₀ j) (a.groups.mem _ hj)]
  have l₀ := (le_max_iff.mp v).resolve_right small.not_ge
  have u₀ := (plot_pos (S:=S) (T:=T) (w:=w) (X₀:=X₀) (i:=i) (j:=g₀ j)).trans u
  have z := a.reach hi l hl
  constructor
  · linarith only [p,z,l₀,big,dist_triangle_left (T (X₀ i)) (T (X₀ (g₀ j))) (T (S.Q i l))]
  · linarith only [p,z,u₀,big,dist_triangle (T (S.Q i l)) (T (X₀ i)) (T (X₀ (g₀ j)))]

theorem near (hi : i ∈ S.M) (hj : j ∈ S.M)
    (len : R = dist (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j)) (p : 0 < R)
    (low : R ≤ 100*w i) (l) (hl : l ∈ i) :
    dist (T (S.Q i l)) (T (X₀ (g₀ j))) ≤ 201*w i := by
  have u := (plot_pos (S:=S) (T:=T) (w:=w) (X₀:=X₀) (i:=i) (j:=g₀ j)).trans (a.error hi hj len p).2.2
  linarith only [p,u,low,a.reach hi l hl,dist_triangle (T (S.Q i l)) (T (X₀ i)) (T (X₀ (g₀ j)))]

theorem outer (hi : i ∈ S.M) (hj : j ∈ S.M)
    (len : R = dist (reprPt T w X₀ g₀ i) (reprPt T w X₀ g₀ j)) (p : 0 < R)
    (big : 100*w i < R) (l) (hl : l ∈ i) :
    dist (T (S.Q i l)) (T (X₀ (g₀ j))) ≤ 2*R := by
  have u₀ := (plot_pos (S:=S) (T:=T) (w:=w) (X₀:=X₀) (i:=i) (j:=g₀ j)).trans
    (a.error hi hj len p).2.2
  linarith only [p,a.reach hi l hl,u₀,big,
    dist_triangle (T (S.Q i l)) (T (X₀ i)) (T (X₀ (g₀ j)))]

/-- At the outer step use a preceding contact of the same line.
Expansion of the measuring map in transverse directions is harmless. -/
theorem travels {u : Finset S.label} (hi : i ∈ S.M) (hu : u ∈ S.M) {Z : R3}
    (l) (hl : l ∈ i) (m₀ : l ∈ u) (a₀ : dist (T (S.Q u l)) (T Z) ≤ R/10)
    (v : R/2 ≤ dist (T (S.Q i l)) (T Z)) :
    R/4 ≤ dist (S.Q i l) Z := by
  have z := dist_triangle (T (S.Q i l)) (T (S.Q u l)) (T Z)
  rw [a.along i hi u hu l hl m₀] at z
  linarith only [z,a₀,v,dist_triangle_right (S.Q i l) (S.Q u l) Z,
    a.expand (S.Q u l) Z,dist_nonneg (x:=T (S.Q u l)) (y:=T Z)]

end Places

theorem Separated.shift (a : Separated τ S) (O : R3) :
    Separated τ (S.inUnits O one_pos) := by
  intro i hi
  refine ⟨(a i hi).1,?_⟩
  intro x hx y hy d
  have z := (a i hi).2 x hx y hy d
  change τ*(S.d i/1) ≤ dist (((S.L x).inUnits O 1).foot (Site.moved O 1 (S.X i)))
    (((S.L y).inUnits O 1).foot (Site.moved O 1 (S.X i)))
  rw [div_one,Site.inUnits_foot,Site.inUnits_foot,Site.moved,Site.moved,inv_one,one_smul,
    one_smul,dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
  exact z

end
end Voronoi.Transverse
