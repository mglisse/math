import Voronoi.Leaps.Merge

/-!
# The separated path test for all three pairs on the shorter path
-/

namespace Voronoi.Leaps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open ShortPairs Midpoints
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {f : Frame R3} {s₁ : Bool} {w : Finset S.label → ℝ}
variable {b : Finset S.label → ℝ}
open TwoScales Precision
variable {W₀ : Chords.Table S n₀} {B₀ : Stations.Data S.label} {π : ℕ → ℕ}
variable {M₀ : ℕ}
open SpatialTree
variable {X₀ : Finset R3} {b₁ : SpatialTree.Levels X₀} {D₁ : ℕ}
variable {ι : Type} {h m₀ : ι → Finset S.label} {p q : ι → Node b₁} {v₀ : Node b₁ → ℕ}

variable {o : S.label → S.label → Bool} {mid : ι → Node b₁}
variable {g : Option Bool → ι → Finset S.label}

def total (V : Motion χ) (M₀ m n₀ : ℕ) (π : ℕ → ℕ) (z : ℕ) :=
  Leaps.fee (Fintype.card (Option Bool)) n₀ (cost V M₀ π z + longCost V M₀ m π z)

theorem slow_total (V : Motion χ) (M₀ m n₀ : ℕ) (p : Slow π) : Slow (total V M₀ m n₀ π) :=
  ((slow V M₀ p).add (slow_long V M₀ m p)).mul (Slow.const _)

/-- The short pair uses the lower half of the path, the two long pairs the upper half.
The pressure test itself has no lower bound on the short length or its direction gap. -/
theorem together (V : Motion χ) (short : Trails S a S.d f o (g none) m₀ mid q)
    (wide : ∀ i, LongTrails S a b m (g (some i)) m₀ p mid)
    (used : ∀ i, ∀ e ∈ two (m₀ i), ∃ c, e ∈ two (g c i))
    (board : Powers.Ready S (Tilted.start t) (Tilted.scale S) c ε η J a t B₀)
    (caps : Stations.Caps S f) (hm : 1 ≤ m) (test : Stations.AngleTest (χ:=χ) c M₀ π)
    (large : 10^30 ≤ R) (step : 20100 < ε/100000*R) (ord : Branches.Traversal v₀)
    (pack : Spatial.Packing (R3 × ℝ) (64*ratio 32 R+2) D₁)
    (sz : Anchors.amount 0 D₁ (size V M₀+1) ≤ n₀)
    (sz' : Anchors.amount 0 D₁ (longSize V M₀ m+1) ≤ n₀) :
    Branches.Steps m₀ p q v₀ (Fintype.card (Option Bool)*n₀+1)
      (total V M₀ m n₀ π (levels S.n)) := by
  let u := fun l : Option Bool => if l.isSome then p else mid
  let v := fun l : Option Bool => if l.isSome then mid else q
  refine merge (u:=u) (v:=v) ?_ ?_ used ?_
  · intro l i
    cases l with
    | none => exact ord.mono ((wide true).low i)
    | some l => exact le_rfl
  · intro l i
    cases l with
    | none => exact le_rfl
    | some l => exact ord.mono (short.low i)
  intro l E r hit gap price
  cases l with
  | none =>
    have t₀ := steps V short board caps test (by linarith only [large]) step ord pack sz
    exact (t₀ E r hit gap price).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  | some l =>
    have t₀ := longSteps V (wide l) board hm test large step ord pack sz'
    exact (t₀ E r hit gap price).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

end
end Voronoi.Leaps
