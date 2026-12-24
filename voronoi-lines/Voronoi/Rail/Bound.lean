import Voronoi.Rail.Sign

/-!
# Propagating to a later use of the neighboring cell
-/

namespace Voronoi.Rail

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Dial Batch Pointer Scalar
variable {b c : Frame R3} {zone : Zone} {h L₀ K₀ : ℕ}
variable {β₁ : Type} {q : Finset S.label → β₁} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I}
variable {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ} {hard : Prop}

def Toward (s : Scene f) (x : S.label) (i j : Finset S.label) (τ : ℝ) :=
  τ*Rim.station S x j i ≤ S.d i/10^6 + 6*Rim.size s j

theorem toward (mj : j ∈ S.M) (mk : k ∈ S.M) (hx : x ∈ j) (hy : x ∈ k)
    (d : s.coarse j = s.coarse k) (p : |τ| = 1)
    (z : τ*Rim.station S x k i ≤ S.d i/10^6) : Toward s x i j τ := by
  have t := le_abs_self (τ*Rim.station S x j k)
  rw [signed S x _ _ p] at t
  unfold Toward
  rw [add S x j i k,mul_add,add_comm]
  exact add_le_add z (t.trans (Rim.same mj mk d hx hy))

theorem close (mi : i ∈ S.M) (mj : j ∈ S.M) (p : |τ| = 1)
    (l : Toward s x i j τ) (r : Toward s x j i τ) :
    dist (S.Q i x) (S.Q j x) ≤ 90*max (Rim.size s i) (Rim.size s j) := by
  rw [← signed S x i j p,abs_le]
  unfold Toward at l r
  rw [reverse S x j i] at l
  have vi : S.d i ≤ Rim.size s i := (s.scale mi).le
  have vj : S.d j ≤ Rim.size s j := (s.scale mj).le
  constructor <;> linarith only [l,r,vi,vj,Rim.positive s i,Rim.positive s j,
    le_max_left (Rim.size s i) (Rim.size s j),le_max_right (Rim.size s i) (Rim.size s j)]

end
end Voronoi.Rail
