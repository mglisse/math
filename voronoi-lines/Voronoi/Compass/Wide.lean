import Voronoi.Compass.Both

/-!
# Disjoint wide paths force a diameter gap and negligible motion
-/

namespace Voronoi.Compass

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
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
variable {c₀ : Settings p}

def Wide (s : Scene f) (i j : Finset S.label) := s.fine j < s.wide i

theorem fine (s : Scene f) (mi : i ∈ S.M) : (s.fine i).radius ≤ S.d i := by
  linarith only [(s.low mi).1,(s.fine i).pos]

theorem Wide.jump (h : Wide s i j) (mi : i ∈ S.M) (mj : j ∈ S.M) :
    D₀[i] + 201*f.q i < Model.lower (S:=S) j := by
  have v : (s.wide i).radius < (s.fine j).radius := s.net.f.strict (Node.ht h)
  rw [s.high mi,s.lo mj,Ticks.lt] at v
  exact v

theorem Wide.size (h : Wide s i j) (mi : i ∈ S.M) (mj : j ∈ S.M) :
    10^20*f.t i < (s.fine j).radius := by
  have v := h.jump mi mj
  have w : Ticks.tick (f.t i) ≤ D₀[i]+f.q i+1 := (f.raised mi).2
  have := f.enough mi
  apply Ticks.jump (f.pt mi) (s.fine j).pos
    (by norm_num [Ticks.pow16] : (10:ℝ)^20 ≤ Ticks.pow16 20)
  rw [s.lo mj,Ticks.exact_level]
  omega

theorem Wide.gap (h : Wide s i j) (mi : i ∈ S.M) (mj : j ∈ S.M) :
    1005*f.q i ≤ 1000*(D₀[j]-D₀[i]) := by
  have := h.jump mi mj
  have := (s.order mj).2.1
  have := f.enough mi
  omega

theorem small (mi : i ∈ S.M) (mj : j ∈ S.M)
    (h : s.fine i ≤ s.bottom j) (e : Bool) :
    10*dist (point f e j) (point f e i) ≤ S.d i := by
  have t := inside s mi (s.chain mi).2.1 e
  have v := inside s mj h e
  linarith only [(s.low mi).1,t,v,(s.fine i).pos,
    dist_triangle_left (point f e j) (point f e i) (s.fine i).center]

theorem examine (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (h : s.fine i ≤ s.bottom j) (e : Bool) :
    Watch f e i j (S.d i) :=
  ⟨mi,mj,common a e,le_rfl,small mi mj h e⟩

end
end Voronoi.Compass
