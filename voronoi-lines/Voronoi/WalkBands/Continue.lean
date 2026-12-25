import Voronoi.WalkBands.Blocks

/-!
# The density bound after grouping by a common displacement direction
-/

namespace Voronoi.WalkBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies SmallStars
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}

theorem graph (q : Ready T V E L K η)
    (test : SixEdges.Test R3 0 j₀ (10000+1) (2000*δ)) (many : Exposure.charge 0 j₀ d < n)
    (z : Setup K η δ) (v : Vertical T E B) (t : Tight T E (δ*B.D))
    (l : Along T E B δ) (c : Colors T E r s) : Compression.ThinAt V E 2 := by
  apply continuing
  apply SmallStars.few
  intro F sub m
  have sm : η ≤ 1 := by linarith only [z.small]
  obtain ⟨P,f,w,p⟩ := lists q z.good sm (Nat.zero_le _ |>.trans_lt many) sub m
  exact few (q.sub sub) w (ends w p m test many z (v.sub sub) (t.sub sub)
    (l.sub sub) fun _ i => c _ (sub i))

end
end Voronoi.WalkBands
