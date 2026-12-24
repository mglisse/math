import Voronoi.Shelter.Cover

/-!
# Testing the far contact of the covering mark
-/

namespace Voronoi.Shelter

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial

def arm (f : Model S p) (e : Bool) (j : Finset S.label) :=
  (S.L (f.R.atEnd e j)).residual (S.Q j (f.R.z j))

theorem bound (f : Model S p) (mj : j ∈ S.M) (e : Bool) :
    ‖arm f e j‖ ≤ f.height j :=
  (f.group.band _ mj).2 _ (role f mj e) _ (f.roles.long mj e).right

theorem own (f : Model S p) (mj : j ∈ S.M) (e : Bool) :
    S.d j^2 ≤ 8*S.r j*inner ℝ (pole f e j) (arm f e j) := by
  unfold pole arm
  rw [Stations.residual_dot S j _ j]
  have z := pow_le_pow_left₀ (S.positive_d _ mj).le (f.roles.reach mj e) 2
  unfold length at z
  linarith only [z,Breadth.chord mj (role f mj e) (f.roles.long mj e).right]

theorem change (f : Model S p) (mj : j ∈ S.M) (e : Bool) (i k : Finset S.label) :
    inner ℝ (pole f e i) (arm f e j) - inner ℝ (pole f e k) (arm f e j) ≤
      delta f e i k * f.height j := by
  rw [← inner_sub_left]
  exact (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (bound f mj e) (norm_nonneg _))

namespace Comparison
variable (h : Comparison f i j)
include h

theorem probe (mi : i ∈ S.M) (mj : j ∈ S.M) (e : Bool) :
    S.d j^2 ≤ 20*S.r i*inner ℝ (pole f e i) (arm f e j) := by
  have v := change f mj e j i
  rw [Dial.flip] at v
  have a : S.d j^2 ≤ 10*S.r j*inner ℝ (pole f e i) (arm f e j) := by
    linarith only [own f mj e,mul_le_mul_of_nonneg_left v (S.positive_r _ mj).le,
      mul_le_mul_of_nonneg_right (h.both mi mj e) (f.ph mj).le,
      Dial.identity f mj,sq_nonneg (S.d j)]
  have t := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans a)
    (mul_pos (by norm_num) (S.positive_r _ mj))
  linarith only [a,mul_le_mul_of_nonneg_right (same mj mi h.band.symm) t]

theorem distance (mi : i ∈ S.M) (mj : j ∈ S.M)
    (b : 10*dist (point f e k) (point f e i) ≤ S.d j) :
    ‖S.Q j (f.R.z j)-point f e k‖ ≤ 2*S.d j := by
  have u := (Stations.at_contact mj (f.roles.long mj e).right).near mj (role f mj e)
  rw [←dist_eq_norm] at u ⊢
  change 1000*dist (S.Q j (f.R.z j)) (point f e j) ≤ 1001*S.d j at u
  linarith only [b,h.near_end mi mj e,S.positive_d _ mj,u,
    dist_triangle_right (S.Q j (f.R.z j)) (point f e k) (point f e j),
    dist_triangle (point f e k) (point f e i) (point f e j)]

theorem avoid (mi : i ∈ S.M) (mj : j ∈ S.M) (mk : k ∈ S.M)
    (a : f.R.atEnd e i = f.R.atEnd e k)
    (b : 10*dist (point f e k) (point f e i) ≤ S.d j) :
    S.r k * inner ℝ (pole f e k) (arm f e j) ≤ 2*S.d j^2 := by
  have u := (Stations.at_contact mj (f.roles.long mj e).right).avoid mk (role f mk e)
  have v := pow_le_pow_left₀ (norm_nonneg _) (h.distance mi mj b) 2
  unfold Dial.point at v
  unfold pole arm
  rw [←common h.pair e,a,Stations.residual_dot S k _ k]
  linarith only [u,v]

end Comparison

end
end Voronoi.Shelter
