import Voronoi.LocalTravel.Gaps

/-!
# Common direction supplies local parallel slabs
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

theorem patch (p : SetUp S σ F R D) (h : Cap S U) (same : σ false = σ true)
    (u : RoleGraph S F r r') (v : stride (hops k) b ≤ n) :
    Patch S F b k := by
  obtain ⟨w,w₀⟩ := spaced v
  refine ⟨aim (σ false) U,unit _ h.unit,?_⟩
  intro N v₀ z
  refine ⟨mark R w,r,r',u.sub (fun _ _ l => mem_edges.mp l),
    fun _ m => swap u m,fun _ m => hit p m,?_⟩
  exact fun _ _ _ _ m _ x _ y => projected p h same v₀ z w₀ m x y

theorem sparse (p : SetUp S σ F R D) (h : Cap S U) (same : σ false = σ true)
    (u : RoleGraph S F r r') (paths : LinearSlice.Paths m)
    (many : SlidePrice.need J (SlicePlans.loss (χ.getD 0) m) ≤ b)
    (v : stride (hops (11*J+1)) b ≤ n)
    (cap : Towers.logStar (Fintype.card S.label)+2 ≤ J) :
    Sparse univ F q (LocalPlanes.fee b J) :=
  LocalPlanes.sparse (patch p h same u v) paths many cap

end
end Voronoi.LocalTravel
