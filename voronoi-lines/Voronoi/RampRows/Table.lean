import Voronoi.RampRows.Labels

/-!
# Local annuli for all contacts of the long pair
-/

namespace Voronoi.RampRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression NodeRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label} {B : BranchRows.Selection n b k}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}

variable (g : BranchRows.Rows S.M s.coarse s.leaf (f.R.long e)
    (PairLists.Below s.coarse s.leaf) X V l E)
include g

theorem ring_at (B : BranchRows.Selection n b k) (pos : 2 ≤ K) (high : 4*K ≤ 16^k)
    (m₀ : z ∈ E) (i : Fin b) (a : Bool) :
    SpatialTree.Ring (center f X B z) (radius S X B i z) (radius S X B i z) 1
      (assigned (table S X l B) (Tilted.scale S) i z) (contact (table S X l B) i z a) := by
  let t := B.rows i
  have v := close g m₀ m₀ (a₀:=false) rfl B pos high i t B.core
  have near : dist (f.pos (X t z)) (f.pos (X B.core z)) ≤ S.d (X t z) :=
    (le_mul_of_one_le_left dist_nonneg (by linarith only [pos] : 1 ≤ K)).trans v
  have h := locate g m₀ t a
  have d := S.positive_d _ (g.mem t z m₀)
  let Y := S.Q (X t z) (Endpoint.side a (l z))
  change SpatialTree.Ring (f.pos (X B.core z)) (S.d (X t z)) (S.d (X t z)) 1
    (Tilted.scale S (X t z) (l z).1 (l z).2) Y
  rw [full g m₀ t]
  change dist Y (f.pos (X t z)) ≤ _ at h
  exact ⟨by rw [one_mul],by linarith only [d,(dist_nonneg : 0 ≤ dist Y (f.pos (X B.core z)))],
    by linarith only [d,h,near,dist_triangle Y (f.pos (X t z)) (f.pos (X B.core z))]⟩

theorem nodes (B : BranchRows.Selection n b k) (pos : 2 ≤ K) (high : 4*K ≤ 16^k) :
    NodeRows.Bound (table S X l B) V E 1 (Tilted.scale S) (center f X B) (radius S X B) 1 K := by
  refine ⟨⟨g.copies,fun z m => hit g m _,fun z m _ => hit g m _⟩,
    steps g B pos high,?_,fun _ m => base g B m false,fun _ m i a => ring_at g B pos high m i a⟩
  intro z m i
  change K*Tilted.scale S (X B.core z) (l z).1 (l z).2 ≤ 1*S.d (X (B.rows i) z)
  rw [full g m,one_mul]
  have h := B.first i
  exact diameter g m m (a₀:=false) rfl pos high (by omega)

end
end Voronoi.RampRows
