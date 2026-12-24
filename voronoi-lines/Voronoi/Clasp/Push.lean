import Voronoi.Brace.Tilt
import Voronoi.Encounter.Line

/-!
# Transferring the path estimate to any observation on the incident row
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

structure Push (f : Model S p) (e : Bool) (i j : Finset S.label) (τ B R : ℝ)
    (hard : Prop) : Prop where
  upper : τ * shift f e i j ≤ 10^5*B + 40*R
  negative : hard → τ * shift f e i j ≤ -(B/3000) + 40*R

theorem flip (a : f.R.atEnd e i = f.R.atEnd e j) :
    shift f e i j = -shift f e j i := by
  have t := Encounter.add (k:=i) a
  rw [show shift f e i i = 0 from sub_self _] at t
  linarith only [t]

theorem signed (a : f.R.atEnd e i = f.R.atEnd e j) (p : |τ| = 1) :
    |τ*shift f e i j| = dist (point f e j) (point f e i) := by
  rw [abs_mul,p,one_mul,Encounter.length a]

theorem move (a : f.R.atEnd e i = f.R.atEnd e k)
    (d : f.R.atEnd e j = f.R.atEnd e k) (p : |τ| = 1)
    (h : dist (point f e j) (point f e k) ≤ 40*R) (z : Held f e i k τ B hard) :
    Push f e i j τ B R hard := by
  have t := le_abs_self (τ*shift f e k j)
  rw [signed d.symm p] at t
  constructor
  · rw [Encounter.add a,mul_add]
    exact add_le_add z.1 (t.trans h)
  intro w
  rw [Encounter.add a,mul_add]
  exact add_le_add (z.2 w) (t.trans h)

theorem rough (a : f.R.atEnd e i = f.R.atEnd e j) (p : |τ| = 1)
    (x : Push f e i j τ B R hard) (y : Push f e j i τ C T hard')
    (v : B ≤ 10^9*T) (w : C ≤ 10^9*R) (u : 0 < T) (z : 0 < R) :
    dist (point f e i) (point f e j) ≤ 10^15*(T+R) := by
  rw [dist_comm,←signed a p,abs_le]
  have h := y.upper
  rw [flip a.symm] at h
  constructor <;> linarith only [h,x.upper,v,w,u,z]

end
end Voronoi.Clasp
