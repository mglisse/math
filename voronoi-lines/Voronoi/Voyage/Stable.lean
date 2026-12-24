import Voronoi.Voyage.Relative

/-!
# A signed bound at every mark reached by an accuracy suffix
-/

namespace Voronoi.Voyage

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {depth₀ : ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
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
open Pointer
variable {big : Bool} {N₁ R₁ : ℤ}
variable {β₁ : Type} {a₁ : Tape.Plan s I β₁} {x₀ y₀ z₀ : I} {hard : Prop}
variable {d₀ : Finset S.label → ℝ}

theorem stable (c : Batch.Data f I .stable n) (x : Setting f I .stable b ε)
    (mi : i ∈ I) (a : f.R.atEnd e i = f.R.atEnd e x₀.val) (y : Pairwise a₁)
    (lo : 10^16*Pointer.angle f i ≤ α) (hi : α ≤ 10^60*theta f i)
    (cost : allowance f i (slope f i α) + dist (point f e x₀.val) (point f e i) ≤
      S.r x₀.val * (2*α))
    (v : ∀ ⦃k⦄, Room a₁ e x₀ k → Large s α k.val ∧ delta f e i k.val ≤ 2*α)
    (t : hard → ∀ ⦃k⦄, Room a₁ e x₀ k → ∃ γ,
      Pointer.Strong f b e (c.mem mi) (slope f i α) γ ∧
        0 ≤ γ*Pointer.step f e b i k.val ∧ α ≤ 3 * delta f e i k.val)
    (u : Room a₁ e x₀ y₀) :
    Held f e i y₀.val (orient ε e) (allowance f i (slope f i α)) hard := by
  refine follow (K:=slope f i α) (d₀:=fun k => S.r k * (2*α)) c.mem (c.mem mi) u
    (fun _ _ l r h => y.paid c.mem h (v l).1 (v r).1) ?_ cost
  intro k r
  exact Pointer.accurate x c.mem mi (c.mem k.property) (a.trans (Room.common r))
    (c.here _ mi) lo hi (v r).2 (fun h => t h r)

theorem precise_start (mi : i ∈ S.M) (mj : j ∈ S.M)
    (l : Link s.net f.pos (point f e) i j (s.coarse j).radius) (v : Large s α j)
    (a : B ≤ (s.coarse j).radius) :
    B + dist (point f e j) (point f e i) ≤ S.r j * (2*α) := by
  apply init mi mj l a
  unfold Large at v
  linarith only [v,(s.coarse j).pos]

end
end Voronoi.Voyage
