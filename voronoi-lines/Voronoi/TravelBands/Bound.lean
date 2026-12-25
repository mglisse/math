import Voronoi.TravelBands.Test
import Voronoi.LocalTravel.Bound

/-!
# Combining the two directions of travel
-/

namespace Voronoi.TravelBands

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel ChordSpeed Synchrony OffsetWalks Opposed
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {F : S.label → S.label → Prop}
variable {U : R3} {b n m q h : ℕ} {T A : ℝ} {a : Bool} {σ : Bool → Bool}
variable {x y : S.label} {I J : Finset S.label} {e f : Edges F}
variable {i j : Fin n} {R : Ribbon.Rows S F n}
variable {B : ℕ} {k : Edges F} {V : Motion χ} {s : Fin b → Fin n}
variable {L H : Fin b → ℝ}

def need (V : Motion χ) (m h : ℕ) := V.need + 4 + LocalTravel.need χ m h

def cost (V : Motion χ) (B m h : ℕ) :=
  fee V B V.need h + LocalTravel.cost χ m h

theorem travel (V : Motion χ) (pack : Spatial.Packing (R3 × ℝ) 201000000 B) (paths : LinearSlice.Paths m)
    {r r' : Fin (S.k+2)}
    (p : Travel.Thin S T) (u : Cap S U) (roles : RoleGraph S F r r')
    (rows : SetUp S σ F R (fun t e => S.d (R t e)))
    (close : ∀ ⦃i j⦄, i < j → ∀ e f, Pace S T (R i e) (R j f))
    (jump : ∀ ⦃i j⦄, i < j → ∀ e f, 10000000000000000*S.r (R i e) ≤ S.r (R j f))
    (many : need V m (levels S.n) ≤ n) :
    Sparse univ F q (cost V B m (levels S.n)) := by
  unfold need at many
  by_cases a : σ false = σ true
  · exact (LocalTravel.parallel rows u a roles paths ((Nat.le_add_left ..).trans many)).grow
      (Nat.le_add_left ..)
  have z : Board S T U σ F R := ⟨p,u,a,rows,close,jump⟩
  exact (sparse V pack z ((Nat.le_add_right ..).trans many)).grow (Nat.le_add_right ..)

end
end Voronoi.TravelBands
