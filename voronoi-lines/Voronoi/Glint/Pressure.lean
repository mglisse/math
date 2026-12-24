import Voronoi.Glint.Away

/-!
# Pressure and the next fine node on a short pair
-/

namespace Voronoi.Glint

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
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
open Batch Propagation
variable {b : Frame R3} {zone : Zone} {α₁ ε₁ ε₂ γ₁ γ₂ ξ₁ t₁ t₂ : ℝ}
variable {h L₀ K₀ : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon

theorem price (s : Scene f) (mi : i ∈ S.M) :
    f.height i ≤ 16*(s.fine i).radius := by
  have t := f.over_height mi
  unfold Model.mid at t
  linarith only [t,(s.low mi).2]

theorem pressure (mi : i ∈ S.M) (mj : j ∈ S.M)
    (l : color s false i = color s false j) (b : f.R.short i = f.R.short j)
    (a : Apart f i j) (r : S.r i ≤ S.r j)
    (w : dist (f.pos i) (f.pos j) ≤ 10*min (S.d i) (S.d j)) :
    10^16*S.r i < S.r j ∧ 10^16*f.t i < (s.fine j).radius := by
  have z := nearby mi mj l b a r w
  exact ⟨z.1,by linarith only [z.2,price s mj,f.pt mi]⟩

theorem short (s : Scene f) (mi : i ∈ S.M) : (s.coarse i).radius > (s.fine i).radius := by
  linarith only [s.scale mi,(s.low mi).1,(s.fine i).pos]

theorem follows (mi : i ∈ S.M) (mj : j ∈ S.M)
    (l : color s false i = color s false j) (b : f.R.short i = f.R.short j)
    (a : Apart f i j) (r : S.r i ≤ S.r j)
    (w : dist (f.pos i) (f.pos j) ≤ 10*min (S.d i) (S.d j))
    (p : s.fine j ≤ s.leaf i) : s.fine j < s.coarse i := by
  have h : (s.coarse i).radius < (s.fine j).radius :=
    (s.short_travel mi).2.trans_lt (lt_of_le_of_lt (le_mul_of_one_le_left (f.pt mi).le
      (by norm_num)) (pressure mi mj l b a r w).2)
  have t := Ramp.strict (s:=s) h
  exact lt_of_le_not_ge (Node.compare p (s.contains ..) t.le) (fun u => t.not_ge (Node.higher u))

end
end Voronoi.Glint
