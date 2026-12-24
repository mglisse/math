import Voronoi.Clasp.Push

/-!
# A spare observation gives the opposite sign
-/

namespace Voronoi.Clasp

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d θ τ ε δ σ A B C D T K R ρ κ η J L : ℝ}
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

open Pitch Voyage
variable {hard hard' : Prop}

def Direct (f : Model S p) (e : Bool) (k i : Finset S.label) (τ C T : ℝ) :=
  C + dist (point f e i) (point f e k) ≤ 10^16*T → τ*shift f e k i ≤ 10^5*C

theorem direct {mk : k ∈ S.M} (v : Pointer.Test f e mk i L τ False D)
    (l : 10^16*T ≤ D) : Direct f e k i τ (allowance f k L) T :=
  fun h => (Voyage.single mk v (h.trans l)).1

theorem spare (a : f.R.atEnd e i = f.R.atEnd e k) (p : |τ| = 1)
    (x : Push f e i k τ B R hard) (y : Push f e k i τ C T hard')
    (v : B ≤ 10^9*T) (w : C ≤ 10^9*R) (u : 0 < T) (z : 0 < R)
    (l : Direct f e k i τ C T) :
    τ*shift f e k i ≤ 10^15*R := by
  rcases le_total T R with h|h
  · linarith only [y.upper,w,h,z]
  have r := rough a p x y v w u z
  have t := l (by linarith only [r,h,w,u])
  linarith only [t,w,z]

theorem pull (a : f.R.atEnd e j = f.R.atEnd e k) (p : |τ| = 1)
    (h : dist (point f e j) (point f e k) ≤ 40*R) (z : 0 < R)
    (l : τ*shift f e k i ≤ 10^15*R) :
    τ*shift f e j i ≤ 10^16*R := by
  have t := le_abs_self (τ*shift f e j k)
  rw [signed a p,dist_comm] at t
  rw [Encounter.add a,mul_add]
  linarith only [t,h,l,z]

end
end Voronoi.Clasp
