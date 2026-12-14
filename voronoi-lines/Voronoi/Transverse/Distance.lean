import Voronoi.Transverse.Places
import Voronoi.Transverse.Order

/-!
# Consequences of one separated annulus
-/

namespace Voronoi.Transverse

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {n m k b q : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H ξ C c η δ M R : ℝ} {D : ℕ}
variable {τ ε B D₀ : ℝ} {u v X Y U V : R3} {i j : Finset S.label} {x y : S.label}

variable {X₀ : Finset S.label → R3} {g₀ : Finset S.label → Finset S.label}

namespace Places
variable (a : Places S X₀ g₀)
include a

theorem error (hi : i ∈ S.M) (hj : j ∈ S.M)
    (len : R = dist (reprPt S X₀ g₀ i) (reprPt S X₀ g₀ j)) (p : 0 < R) :
    S.d i ≤ 40*R ∧
    99*R/100 ≤ dist (place S X₀ i) (reprPt S X₀ g₀ j) ∧
    dist (place S X₀ i) (reprPt S X₀ g₀ j) ≤ 101*R/100 := by
  obtain ⟨v,h⟩ := a.apart hi hj (p.trans_eq len)
  refine ⟨v.trans_eq (by rw [len]),?_,?_⟩
  · linarith only [len,h,dist_triangle_left (reprPt S X₀ g₀ i) (reprPt S X₀ g₀ j) (place S X₀ i)]
  · linarith only [len,h,dist_triangle (place S X₀ i) (reprPt S X₀ g₀ i) (reprPt S X₀ g₀ j)]

theorem far (hi : i ∈ S.M) (hj : j ∈ S.M)
    (len : R = dist (reprPt S X₀ g₀ i) (reprPt S X₀ g₀ j)) (p : 0 < R)
    (big : 100*S.d i < R) (reserved : 10*S.d (g₀ j) ≤ R) (l) (hl : l ∈ i) :
    R/2 ≤ dist (S.Q i l) (X₀ (g₀ j)) ∧ dist (S.Q i l) (X₀ (g₀ j)) ≤ 2*R := by
  obtain ⟨_,v,u⟩ := a.error hi hj len p
  change _ ≤ dist (place S X₀ i) (place S X₀ (g₀ j)) at v
  rw [places] at v
  have small : |S.d i-S.d (g₀ j)| < 99*R/100 := by
    rw [abs_lt]
    constructor <;> linarith only [p,big,reserved,S.positive_d i hi,
      S.positive_d (g₀ j) (a.groups.mem _ hj)]
  have l₀ := (le_max_iff.mp v).resolve_right small.not_ge
  have u₀ := (limit_pos (S:=S) (X₀:=X₀) (i:=i) (j:=g₀ j)).trans u
  have z := a.spread i hi l hl
  constructor
  · linarith only [p,z,l₀,big,dist_triangle_left (X₀ i) (X₀ (g₀ j)) (S.Q i l)]
  · linarith only [p,z,u₀,big,dist_triangle (S.Q i l) (X₀ i) (X₀ (g₀ j))]

theorem near (hi : i ∈ S.M) (hj : j ∈ S.M)
    (len : R = dist (reprPt S X₀ g₀ i) (reprPt S X₀ g₀ j)) (p : 0 < R)
    (low : R ≤ 100*S.d i) (l) (hl : l ∈ i) :
    dist (S.Q i l) (X₀ (g₀ j)) ≤ 201*S.d i := by
  have u := (limit_pos (S:=S) (X₀:=X₀) (i:=i) (j:=g₀ j)).trans (a.error hi hj len p).2.2
  linarith only [p,u,low,a.spread _ hi l hl,dist_triangle (S.Q i l) (X₀ i) (X₀ (g₀ j))]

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
