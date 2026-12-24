import Voronoi.Rings.Comparison

/-!
# Ruling out a change of band using the extra comparison
-/

namespace Voronoi.Rings

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {I : Finset (Finset S.label)}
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
variable {κ₁ : Type} {tag : Finset S.label → κ₁} {h : ℕ}
variable {I₁ : Finset (Finset S.label)} {b : Option Bool}
open Bend
variable {big : Bool}

namespace Near
variable (a : Near f big e K i j)
include a

theorem near_d (v : Place f I O) (mi : i ∈ I) (mj : j ∈ I) :
    S.d j ≤ reach f i 30 := by
  apply (Ticks.upper _).le.trans
  apply Ticks.grow
  have := v.distance mi mj a.calm
  have := f.enough a.mem
  unfold level Model.diam at *
  omega

theorem shift (v : Place f I O) (mi : i ∈ I) (mj : j ∈ I) :
    dist (point f e j) (point f e i) ≤ reach f i 40 := by
  have z : S.d i ≤ reach f i 30 :=
    (under f a.mem).trans (sooner f a.mem (by decide : (20:ℤ) ≤ 30))
  linarith only [z,a.near_d v mi mj,a.calm.station.1,Bend.pos f i 30,
    Bend.gap f a.mem (by decide : (30:ℤ) < 40)]

omit a in
theorem extra (a : Near f false e K i j) (v : Place f I O) (mi : i ∈ I) (mj : j ∈ I)
    (b : Peak.Extra f i) : Guard.band S j ≤ Guard.band S i := by
  by_contra! h
  obtain ⟨k,m,g,c⟩ := b.use
  have u : reach f i 990 ≤ S.d k := by
    apply Ticks.above (S.positive_d _ m)
    unfold level Model.diam at *
    omega
  have w : 10*dist (point f e j) (point f e i) ≤ S.d k := by
    linarith only [u,a.shift v mi mj,Bend.pos f i 40,
      Bend.gap f a.mem (by decide : (40:ℤ) < 990)]
  have l := c.extra a.mem m a.later a.calm.left w (by
    linarith only [Dial.band f a.mem a.later h,S.positive_r _ a.mem])
  have t : S.r i * delta f e i j ≤ reach f i 985 := a.small v mi mj
  linarith only [l,t,u,Beam.late f m,Bend.pos f i 985,
    Bend.gap f a.mem (by decide : (985:ℤ) < 990)]

end Near

end
end Voronoi.Rings
