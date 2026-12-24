import Voronoi.Glint.Contrast

/-!
# Four colors for each long role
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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}
open Pointer Beacon

def narrow (f : Model S p) (e : Bool) (i : Finset S.label) :=
  Tight (site f e i) (S.L (f.R.z i)) (S.d i) (f.height i)

def reading (s : Scene f) (e : Bool) (i : Finset S.label) :=
  Steering.coord s.signed.frame (Voronoi.Watch.perp (S.L (f.R.z i)) (point f e i))

def color (s : Scene f) (e : Bool) (i : Finset S.label) : Bool × Bool :=
  (decide (narrow f e i),decide (0 ≤ reading s e i))

theorem same (l : color s e i = color s e j) : narrow f e i ↔ narrow f e j := by
  have t := congrArg Prod.fst l
  simpa only [color,decide_eq_decide] using t

theorem signs (l : color s e i = color s e j) :
    ∃ ε : ℝ, |ε| = 1 ∧ 0 ≤ ε * reading s e i ∧ 0 ≤ ε * reading s e j := by
  have t : 0 ≤ reading s e i ↔ 0 ≤ reading s e j := by
    simpa only [color,decide_eq_decide] using congrArg Prod.snd l
  by_cases r : 0 ≤ reading s e i
  · exact ⟨1,by norm_num,by simpa only [one_mul] using r,by simpa only [one_mul] using t.mp r⟩
  have m := mt t.mpr r
  exact ⟨-1,by norm_num,by simpa only [neg_one_mul,neg_nonneg] using le_of_not_ge r,
    by simpa only [neg_one_mul,neg_nonneg] using le_of_not_ge m⟩

end
end Voronoi.Glint
