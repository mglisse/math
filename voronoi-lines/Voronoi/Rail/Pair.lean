import Voronoi.Rail.Bound

/-!
# A direct comparison supplies the other sign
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

theorem decide_side (mi : i ∈ S.M) (mk : k ∈ S.M) (mj : j ∈ S.M)
    (hx : x ∈ j) (hy : x ∈ k) (d : s.coarse j = s.coarse k)
    (p : |τ| = 1) (a : |ε| = 1)
    (z : Toward s x i j τ) (y : τ*Rim.station S x i k ≤ S.d k/10^6) :
    -(ε*Rim.station S x i j) ≤ S.d i/1000+100*Rim.size s j := by
  have t := le_abs_self (τ*Rim.station S x k j)
  rw [signed S x _ _ p,dist_comm] at t
  have l := t.trans (Rim.same mj mk d hx hy)
  have w : S.d k ≤ Rim.size s j := (s.scale mk).le.trans_eq (congrArg Node.radius d.symm)
  have h : τ*Rim.station S x i j ≤ 7*Rim.size s j := by
    rw [add S x i j k]
    linarith only [y,w,l,Rim.positive s j]
  unfold Toward at z
  rw [reverse S x j i] at z
  rcases Arena.signs p with rfl|rfl <;> rcases Arena.signs a with rfl|rfl <;>
    linarith only [h,z,Rim.positive s j,S.positive_d _ mi]

theorem local_bound (mi : i ∈ S.M)
    (hx : x = f.R.atEnd e i) (hy : x = f.R.atEnd e j)
    (w : Pointer.Test f e mi j K τ False D)
    (g : 10^100*allowance f i K ≤ S.d i) (l : S.d i ≤ Rim.size s j)
    (m : dist (S.Q i x) (S.Q j x) ≤ 90*Rim.size s j) (z : 100*Rim.size s j ≤ D) :
    τ*Rim.station S x j i ≤ S.d i/10^6 := by
  refine held mi hx hy (hard:=False) ?_ g
  apply Voyage.single mi w
  rw [on_line hx hy,dist_comm]
  linarith only [l,g,m,z,S.positive_d _ mi]

end
end Voronoi.Rail
