import Voronoi.Duo.Graph

/-!
# Constants for the increasing short pair tests
-/

namespace Voronoi.Compass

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
open Duo
variable {q₀ t₀ r₂ : Finset S.label → s.Cell}
variable {step : Finset S.label → Finset S.label → Prop}
variable {h : ℕ}

structure Settings (p : Plot.Parameters χ) where
  rows : ℕ
  fee : ℕ → ℕ
  slow : Slow fee
  test : Stations.AngleTest (χ:=χ) p.c rows fee
  R : ℝ
  big : 10^30 ≤ R
  small : 10^30 ≤ p.ε*R
  D : ℕ
  pack : Spatial.Packing (R3 × ℝ) (64*Horizon.gap R+2) D

theorem settings_at {depth₀ : ℕ} (p : Plot.Parameters χ)
    (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    ∃ c : Settings p, Agreement.Bound depth₀ c.fee := by
  obtain ⟨l,g,q,v⟩ := Synchrony.local_test_at p.angles pz p.units.pos p.units.low
  let R := max (10^30) (10^30/p.ε)
  obtain ⟨D,r⟩ := Spatial.packing (R3 × ℝ) (64*Horizon.gap R+2)
  exact ⟨⟨l+1,g,q.slow,v,R,le_max_left ..,(div_le_iff₀' p.units.pe).mp (le_max_right ..),D,r⟩,
    Recursive.earlier q⟩

theorem settings (p : Plot.Parameters χ) : Nonempty (Settings p) := by
  obtain ⟨c,_⟩ := settings_at p p.angles.slow.iterated
  exact ⟨c⟩

namespace Settings
variable (c₀ : Settings p)
include c₀

theorem large : 1 < c₀.R := by linarith only [c₀.big]

theorem tiny (d : 0 < T) (a : c₀.R*T ≤ A) : 10^30*T ≤ p.ε*A :=
  (mul_le_mul_of_nonneg_right c₀.small d.le).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left a p.units.pe.le)

theorem angular (d : 0 < T) (a : c₀.R*T ≤ A) (b : A ≤ 10^12*B) :
    1000*T ≤ p.c*B := by
  have v := c₀.tiny d a
  have q : 0 ≤ A := (mul_pos (zero_lt_one.trans c₀.large) d).le.trans a
  have w := mul_le_mul_of_nonneg_right p.units.ec q
  linarith only [v,w,mul_le_mul_of_nonneg_left b p.units.pos.le,d]

theorem locate (m : i ∈ S.M) (d : 0 < T) (a : c₀.R*T ≤ f.t i)
    (w : ∀ e, dist (point f e i) O ≤ T) :
    Located f O T i := ⟨m,w,by linarith only [c₀.tiny d a,d]⟩

end Settings

end
end Voronoi.Compass
