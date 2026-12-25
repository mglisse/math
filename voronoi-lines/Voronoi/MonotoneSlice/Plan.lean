import Voronoi.MonotoneSlice.Sparse
import Voronoi.LinearSlice.Scene

/-!
# The physical orders of contacts with parallel planes
-/

namespace Voronoi.MonotoneSlice

open scoped Classical
noncomputable section


open Finset Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count LinearSlice Reach

variable {α : Type} [Fintype α] [DecidableEq α] {b h n k q r : ℕ}
variable {A : α → Site R3} {G : α → α → Prop} {left : α → Prop} {V : Finset α} {s : α → Bool}

theorem physical (P : Plan A b h)
    (test : Checks P.scene G k)
    (cap : 2^h ≤ Towers.tower r) (big : MonotoneSlice.need k r ≤ b)
    (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (inc : ∀ ⦃x y⦄, G x y → ∀ t, P.x t x < P.x t y) :
    Sparse univ G q (MonotoneSlice.fee b k r) :=
  finish test P.straight cap big lr (fun _ _ g t => P.lt.mpr (inc g t))

theorem skew (P : Plan A b h) (sk : Skew A) (paths : Paths n)
    (cap : 2^h ≤ Towers.tower r) (big : MonotoneSlice.need (Plan.losses n) r ≤ b)
    (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (pass : ∀ ⦃x y⦄, G x y → P.Works V s x y)
    (inc : ∀ ⦃x y⦄, G x y → ∀ t, P.x t x < P.x t y) :
    Sparse univ G q (MonotoneSlice.fee b (Plan.losses n) r) := by
  have t : 0 < b := (show 0 < MonotoneSlice.need (Plan.losses n) r by unfold need; positivity).trans_le big
  exact physical P (P.checks ⟨0,t⟩ sk paths pass) cap big lr inc

end
end Voronoi.MonotoneSlice
