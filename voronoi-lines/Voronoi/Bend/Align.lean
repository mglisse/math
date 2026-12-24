import Voronoi.Bend.Ready

/-!
# The same short chord at two large values of H
-/

namespace Voronoi.Bend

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
variable {a₁' b₁' : ℤ}

theorem match_length (h : f.R.short i = f.R.short j) :
    length S j (f.R.x i) (f.R.y i) = f.len j := by
  rw [(f.same_pair h).1,(f.same_pair h).2]
  rfl

theorem match_angle (h : f.R.short i = f.R.short j) :
    ShortPairs.angle S i j (f.R.x i) = delta f false i j := by
  change _ = ‖normal S i (f.R.x i)-normal S j (f.R.x j)‖
  rw [←(f.same_pair h).1]
  rfl

theorem match_dist (h : f.R.short i = f.R.short j) :
    ‖S.Q j (f.R.x i)-S.Q i (f.R.x i)‖ = dist (f.pos j) (f.pos i) := by
  rw [dist_eq_norm,Model.pos,Model.pos,←(f.same_pair h).1]

theorem match_ready (mj : j ∈ S.M) (z : Big f j) (h : f.R.short i = f.R.short j) :
    Passes.Ready S f.a f.t j (f.R.x i) (f.R.y i) (reach f j 900) := by
  rw [(f.same_pair h).1,(f.same_pair h).2]
  exact ready mj z

structure Both (f : Model S p) (i j : Finset S.label) : Prop where
  mem : i ∈ S.M
  later : j ∈ S.M
  first : Big f i
  second : Big f j
  pair : f.R.short i = f.R.short j

namespace Both
variable (b : Both f i j)
include b

theorem symm : Both f j i := ⟨b.later,b.mem,b.second,b.first,b.pair.symm⟩

theorem clear (l : S.r i*delta f false i j ≤ reach f i 850) :
    Interior.Clear S i j (f.R.x i) (f.R.y i) := by
  apply Passes.see (ready b.mem b.first) (match_ready b.later b.second b.pair)
    (f.tiny_angle b.mem)
  rw [match_angle b.pair]
  have z := gap f b.mem (by decide : (850:ℤ) < 900)
  norm_num at z
  linarith only [z,l,pos f i 850]

theorem small (l : S.r i*delta f false i j ≤ reach f i 850) (r : S.r j ≤ 2*S.r i) :
    10000*dist (f.pos j) (f.pos i) ≤ S.d i := by
  rw [←match_dist b.pair]
  exact ((b.clear l).close r).1

theorem radius (l : S.r i*delta f false i j ≤ reach f i 850) :
    Guard.band S j ≤ Guard.band S i := by
  have v := ready b.mem b.first
  have g := (b.clear l).order f.measured v.thin v.same (by
    rw [match_angle b.pair]
    have z := gap f b.mem (by decide : (850:ℤ) < 900)
    norm_num at z
    linarith only [limit f b.mem,z,l,pos f i 850])
  by_contra! h
  linarith only [g,Dial.band f b.mem b.later h,S.positive_r _ b.mem]

end Both

end
end Voronoi.Bend
