import Voronoi.Shelter.Free
import Voronoi.Strides.Shift

/-!
# A two-ended graph test on the short pairs
-/

namespace Voronoi.Duo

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

structure Located (f : Model S p) (O : R3) (T : ℝ) (i : Finset S.label) : Prop where
  mem : i ∈ S.M
  near : ∀ e, dist (point f e i) O ≤ T
  small : T ≤ p.ε*f.t i

def span (S : Sample R3 χ) (T : ℝ) (i : Finset S.label) := max (S.d i) (20*T)

def Gap (f : Model S p) (T : ℝ) (i j : Finset S.label) :=
  10^20 * Dial.cost f i (span S T i) ≤ f.t j

structure Advance (s : Scene f) (T : ℝ) (i j : Finset S.label) : Prop where
  pair : f.R.short i = f.R.short j
  turn : ∀ e, Turn s e i j
  clear : ∀ e, 1000*T ≤ p.c*S.r j*delta f e i j

theorem Gap.discount (h : Gap f T i j) (m : i ∈ S.M) :
    10^20 * f.t i * (span S T i)^2 ≤ f.t j*S.d i^2 := by
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (S.d i)),
    Dial.exact f m (span S T i)]

namespace Located
variable (h : Located f O T i)
include h

theorem pos : 0 ≤ T := dist_nonneg.trans (h.near false)

theorem chord (e : Bool) : ‖point f e i-f.pos i‖ ≤ 2*T := by
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ O).trans (by rw [two_mul]; exact add_le_add (h.near e) (h.near false))

theorem tiny (e : Bool) : 10000*‖point f e i-f.pos i‖ ≤ f.t i := by
  have v : 1000000*p.ε ≤ 1 :=
    ((p.units.small.trans p.units.cube).trans p.units.sq).trans p.units.toSetup.cap
  linarith only [h.chord e,h.small,mul_le_mul_of_nonneg_right v (f.pt h.mem).le,f.pt h.mem]

theorem watch (v : Located f O T j) (a : f.R.atEnd e i = f.R.atEnd e j) :
    Watch f e i j (span S T i) :=
  ⟨h.mem,v.mem,a,le_max_left ..,le_max_of_le_right (by
    linarith only [v.near e,h.near e,dist_triangle_right (point f e j) (point f e i) O])⟩

theorem later (a : Advance s T i j) :
    Clearance p.c T (S.r i) (S.r j) (normal S i (f.R.x i)) (normal S j (f.R.x j)) := by
  right
  change 2*T ≤ p.c*S.r j*delta f false i j
  linarith only [a.clear false,h.pos]

end Located

end
end Voronoi.Duo
