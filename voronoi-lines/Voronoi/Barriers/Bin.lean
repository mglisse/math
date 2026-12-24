import Voronoi.Barriers.Middle

/-!
# Two observations in a long-pair record limit returns of both short pairs
-/

namespace Voronoi.Barriers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs
variable {b : Finset S.label → ℕ}
open Stations Midpoints
variable {f : Frame R3} {o : Bool} {P₀ : R3} {a₁ b₁ δ₁ : ℝ}
variable {o' : Bool}

structure Mark (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i : Finset S.label) (x y z : S.label) (D B : ℝ)
    (f : Frame R3) (o o' : Bool) : Prop
    extends Root S a i x y D B f o o' where
  long : Stretch.Visit S a t i x z
  labels : i = {x,y,z}
  short : 10^10*length S i x y ≤ length S i x z

/-- Two marks have the same long pair and much different radii.
The short partner is free to change. -/
structure Bin (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (i j : Finset S.label) (x y v z : S.label) (D B : ℝ)
    (f : Frame R3) (o o' : Bool) : Prop where
  first : Mark S a t i x y z D B f o o'
  last : Mark S a t j x v z D B f o o'
  near : 10*‖S.Q j x-S.Q i x‖ ≤ D
  jump : 1000*S.r i ≤ S.r j

namespace Bin
variable (p : Bin S a t i j x y v z D B f o o')
include p

theorem rise : Rise S a t i j x z f o := by
  refine ⟨p.first.caps,p.first.sight p.first.long p.first.labels,
    p.last.sight p.last.long p.last.labels,p.jump,?_⟩
  have g := p.first.shift p.last.toEnd p.near
    (by linarith only [p.jump,S.positive_r _ p.first.hit.mem])
  rw [norm_sub_rev]
  linarith only [g,p.last.short,length_pos p.last.hit]

theorem exclude (other : View S a k x u D B) (sign : Sign S a f k x o)
    (way : Rungs.Predict S k x u o') (d : 10*‖S.Q k x-S.Q i x‖ ≤ D)
    (h : 10*‖S.Q k x-S.Q j x‖ ≤ D) (ret : u = y ∨ u = v)
    (small : 10^16*E*length S j x v ≤ t i)
    (size : t k ≤ E*length S k x u) (he : 0 ≤ E) (eq : S.d k = t k*a k)
    (l : 1000*S.r i ≤ S.r k) (g : S.r k ≤ 2*S.r j) : False := by
  have q : End S a k x u D B f o o' := by
    rcases ret with rfl|rfl
    · exact p.first.transfer other sign way d
    exact p.last.transfer other sign way h
  have b : Stop S a t i j k x y v u z D B f o o' :=
    ⟨p.first.toEnd,p.last.toEnd,q,p.near,d,h,ret,p.last.short,eq,p.rise⟩
  exact b.exclude l g small size he

end Bin

end
end Voronoi.Barriers
