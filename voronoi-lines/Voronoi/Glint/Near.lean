import Voronoi.Glint.Far

/-!
# At nearby positions a turn requires separated spatial scales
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

theorem nearby (mi : i ∈ S.M) (mj : j ∈ S.M)
    (l : color s false i = color s false j) (b : f.R.short i = f.R.short j)
    (a : Apart f i j) (r : S.r i ≤ S.r j)
    (w : dist (f.pos i) (f.pos j) ≤ 10*min (S.d i) (S.d j)) :
    10^16*S.r i < S.r j ∧ 10^20*f.t i ≤ f.height j := by
  have x := Dial.common b.symm false
  have u := role f mi false
  have v : f.R.atEnd false i ∈ j := x ▸ role f mj false
  have t := shadow s mi mj rfl x u v a
  have z := shadow s mj mi x rfl v u (swap a)
  have n := same l
  unfold narrow Pointer.site at n
  rw [x] at n
  obtain ⟨ε,k,q,g⟩ := signs l
  unfold reading Dial.point at g
  rw [x] at g
  have e : ‖S.Q i (f.R.atEnd false i)-S.Q j (f.R.atEnd false i)‖ ≤ 10*min (S.d i) (S.d j) := by
    change dist (S.Q i (f.R.atEnd false i)) (S.Q j (f.R.atEnd false j)) ≤ _ at w
    rw [x,dist_eq_norm] at w
    exact w
  have h := t.separate z n (by
      change ‖S.Q j _-S.Q i _‖ ≤ _
      rw [norm_sub_rev]
      exact e.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)))
    (e.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)))
    (Voronoi.Watch.at_safe mj v _) (Voronoi.Watch.at_safe mi u _) k q g r
  refine ⟨h.1,le_of_mul_le_mul_right ?_ (f.ph mi)⟩
  rw [mul_assoc,Dial.identity f mi,mul_comm (f.height j)]
  exact h.2

end
end Voronoi.Glint
