import Voronoi.Batch.Groups

/-!
# A common bound for the three ranges
-/

namespace Voronoi.Batch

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
variable {h N L₀ K₀ B k : ℕ} {u v : ℕ → ℕ}
variable {r₁' : Finset S.label → s.Cell} {J₁ : Finset (Finset S.label)}
variable {name : Finset S.label → ℕ}

theorem division (x : Goal p .low h n k) (y : Goal p .middle h n m)
    (z : Goal p .stable h n N) : Refined p margin h n (k+(m+N)) := by
  intro S f s eq clean I K₀ b t
  rw [mul_add]
  rcases b.supply with ⟨r,q⟩|⟨r,q⟩
  · have l : Listed s I .low K₀ n := ⟨⟨b.sub,clean,b.band,t,r⟩,b.long,fun _ => q,
      fun e => (e rfl).elim⟩
    exact (x s eq _ _ l).trans (Nat.le_add_right ..)
  exact (large y z eq clean b t r q).trans (Nat.le_add_left ..)

theorem enough (x : Solves p .low depth₀) (y : Solves p .middle depth₀)
    (z : Solves p .stable depth₀) : Gate.Enough p depth₀ := by
  intro u a
  obtain ⟨_,r,f⟩ := x _ a
  obtain ⟨_,l,g⟩ := y _ a
  obtain ⟨_,t,h⟩ := z _ a
  obtain ⟨_,s,b⟩ := Soft.count_at (χ:=χ) depth₀ (by norm_num [margin] : 1 ≤ margin)
  exact ⟨_,((Agreement.Bound.const 3).mul s).add (r.add (l.add t)),
    fun j => cut (division (f j) (g j) (h j)) (by norm_num [margin]) b⟩

end
end Voronoi.Batch
