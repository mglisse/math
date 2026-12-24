import Voronoi.Encounter.Pair

/-!
# Two one-sided tests give a band comparison
-/

namespace Voronoi.Encounter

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
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
open Scalar
variable {q : Finset S.label → ℤ}
open Voyage

theorem Return.same (a : Return s e i j k) (p : |ε| = 1)
    (u : Short f e i j ε) (v : Short f e j k ε) :
    Guard.band S i = Guard.band S j := by
  by_contra h
  have x := a.calm.away h (Or.inl rfl)
  rw [dist_comm,congrArg (S.Q j) a.calm.left] at x
  change _ ≤ 10*dist (point f e j) (point f e i) at x
  have l : ε * shift f e i k ≥ -(dist (point f e k) (point f e i)) := by
    have d := neg_abs_le (ε*shift f e i k)
    rwa [abs_mul,p,one_mul,length a.role] at d
  rw [add a.calm.left] at l
  have w := length a.calm.left
  unfold Short at u v
  rcases Steering.multiply p (shift f e i j) with t|t <;>
    linarith only [x,l,w,u,v,t,a.near,S.positive_d _ a.calm.mem,S.positive_d _ a.calm.later]

theorem middle_short (c : Clock s I .middle b ε K₀ n) (mi : i ∈ I) (mj : j ∈ I)
    (a : f.R.atEnd e i = f.R.atEnd e j) (l : stamp f .middle b i ≤ stamp f .middle b j)
    (r : S.d i + dist (point f e j) (point f e i) ≤ S.r j * width f .middle i) :
    Short f e i j (orient ε e) := by
  apply short (c.mem mi) (Voyage.middle_test c mi mj a l (hard:=False) (by simp))
    (Voyage.cheap c mi)
  apply r.trans
  rw [Pointer.distance]
  apply mul_le_mul_of_nonneg_left _ (S.positive_r _ (c.mem mj)).le
  apply le_trans _ (le_max_left ..)
  linarith only [room_mid (c.mem mi) (c.here _ mi),width_pos f (c.mem mi) .middle]

end
end Voronoi.Encounter
