import Voronoi.LocalTravel.Forward
import Voronoi.Towers.Height

/-!
# A common-direction bound at the sample budget
-/

namespace Voronoi.LocalTravel

open Finset Exponent Exponent.Count Nearest Travel Synchrony OffsetOrder OffsetWalks LocalPlanes
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {F : S.label → S.label → Prop} {U V N X : R3} {b n m k l h J q : ℕ}
variable {i j : Fin n} {a a' : Bool} {E : Finset (S.label × S.label)}
variable {e f g : S.label × S.label} {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ} {w : Fin b → Fin n}

open Towers Budget

def rounds (h : ℕ) := logStar h + 3
def count (χ : Option ℕ) (m h : ℕ) :=
  SlidePrice.need (rounds h) (SlicePlans.loss (χ.getD 0) m)
def need (χ : Option ℕ) (m h : ℕ) := stride (hops (11*rounds h+1)) (count χ m h)
def cost (χ : Option ℕ) (m h : ℕ) := LocalPlanes.fee (count χ m h) (rounds h)

theorem enough (s : (Fintype.card S.label)^4 ≤ 2^h) :
    logStar (Fintype.card S.label)+2 ≤ rounds h := by
  have v := height_mono ((Nat.le_self_pow (by decide : 4 ≠ 0) _).trans s)
  unfold rounds
  have e := height_exp h
  omega

theorem forward (p : SetUp S σ F R D) (dir : Cap S U) (same : σ false = σ true)
    (u : RoleGraph S F r r') (paths : LinearSlice.Paths m)
    (s : (Fintype.card S.label)^4 ≤ 2^h) (v : need χ m h ≤ n) :
    Sparse univ F q (cost χ m h) :=
  sparse (b:=count χ m h) p dir same u paths le_rfl v (enough s)

theorem parallel (p : SetUp S σ F R D) (dir : Cap S U) (same : σ false = σ true)
    (u : RoleGraph S F r r') (paths : LinearSlice.Paths m)
    (v : need χ m (levels S.n) ≤ n) :
    Sparse univ F q (cost χ m (levels S.n)) :=
  forward p dir same u paths (levels_large S.n).le v

end
end Voronoi.LocalTravel
