import Voronoi.StationWalks.Sparse
import Voronoi.LocalKeys.Tests

/-!
# The count when both contacts travel in the same direction
-/

namespace Voronoi.StationWalks

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}

open Tier

def need (d m h : ℕ) := span (PlaneCopies.count d m h) (PlaneCopies.distance h)
def bill (d m L h : ℕ) := (L+1)^2 * PlaneCopies.price d m h

theorem need_pos (d m h : ℕ) : 0 < need d m h := Nat.succ_pos _

theorem need_rate (μ : Basis) (d m : ℕ) : Rate μ 0 (need d m) :=
  ((count_rate μ d m).mul (((Rate.const 2).mul (distance_rate μ)).add (.const 2))).add (.const 1)

theorem bill_rate (μ : Basis) (d m L : ℕ) : Rate μ 1 (bill d m L) :=
  (Rate.const _).mul (price_rate μ d m)

theorem Signed.equal [Fintype Z] (p : Signed T V E L σ) (w : Travel.Cap S U)
    (same : σ true = σ false) (size : LocalKeys.Size Z h) (paths : LinearSlice.Paths m)
    (many : need d m h ≤ n) : ThinAt V E (bill d m L h) := by
  obtain ⟨t,a,_⟩ := p.order (b:=PlaneCopies.count d m h) (k:=PlaneCopies.distance h) w many
  exact slabs (p.toSeen.pick t) (axis_unit w.unit _) paths le_rfl size (a.same same)

end
end Voronoi.StationWalks
