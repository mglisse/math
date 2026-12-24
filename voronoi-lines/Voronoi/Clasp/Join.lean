import Voronoi.Clasp.Pull

/-!
# Station estimates without extremal points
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

/-- B is the allowance at i. R is the scale of the other row. -/
structure Joined (f : Model S p) (e : Bool) (i j : Finset S.label) (τ B R : ℝ)
    (hard : Prop) : Prop where
  back : τ*shift f e j i ≤ 10^16*R
  distance : dist (point f e i) (point f e j) ≤ 10^17*(B+R)
  strong : hard → B ≤ 10^21*R

theorem join (a : f.R.atEnd e i = f.R.atEnd e j) (p : |τ| = 1)
    (v : 0 < B) (w : 0 < R) (x : Push f e i j τ B R hard)
    (l : τ*shift f e j i ≤ 10^16*R) : Joined f e i j τ B R hard := by
  refine ⟨l,?_,?_⟩
  · rw [dist_comm,←signed a p,abs_le]
    rw [flip a.symm] at l
    constructor <;> linarith only [v,w,x.upper,l]
  intro y
  rw [flip a.symm] at l
  linarith only [x.negative y,l,w]

theorem combine (a : f.R.atEnd e i = f.R.atEnd e j)
    (d : f.R.atEnd e j = f.R.atEnd e k) (p : |τ| = 1)
    (v : 0 < B) (w : 0 < R) (u : 0 < T)
    (t : B ≤ 10^9*T) (r : C ≤ 10^9*R)
    (x : Push f e i j τ B R hard)
    (y : Push f e i k τ B R hard) (z : Push f e k i τ C T hard')
    (h : dist (point f e j) (point f e k) ≤ 40*R) (l : Direct f e k i τ C T) :
    Joined f e i j τ B R hard :=
  join a p v w x (pull d p h w (spare (a.trans d) p y z t r u w l))

theorem Joined.forget (x : Joined f e i j τ B R hard) (z : hard' → hard) :
    Joined f e i j τ B R hard' := ⟨x.back,x.distance,fun y => x.strong (z y)⟩

end
end Voronoi.Clasp
