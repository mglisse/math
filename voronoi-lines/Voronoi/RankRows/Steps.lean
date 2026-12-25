import Voronoi.RankRows.Prefix

/-!
# Taking the last rank in each block
-/

namespace Voronoi.RankRows

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {U Z β : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {E W : Finset Z} {x y u v z : Z} {a : Bool} {V : Bool → Z → β}
variable {n m b h D j₀ k₀ : ℕ} {i j : Fin n} {l t : Fin (b+1)}
variable {K H G : ℝ} {w : Node f → ℕ} {O : Z → U} {X : Fin n → Z → Node f}

def index (cap : Strips.steps D b ≤ n) (l : Fin (b+1)) : Fin n :=
  Strips.index (n:=b+1) (h:=4*D+1) cap l (Fin.last (4*D))

theorem enough (cap : Strips.steps D b ≤ n) (l : Fin (b+1)) :
    4*D ≤ (index cap l).val :=
  Nat.le_add_left _ _

theorem gap (cap : Strips.steps D b ≤ n) (h : l < t) :
    (index cap l).val+4*D < (index cap t).val := by
  change l.val*(4*D+1)+4*D+4*D < t.val*(4*D+1)+4*D
  have v := Nat.mul_le_mul_right (4*D+1) (show l.val+1 ≤ t.val from h)
  rw [Nat.succ_mul] at v
  omega

def heights (X : Fin n → Z → Node f) (z : Z) (i : Fin n) := (X i z).height

def pick (X : Fin n → Z → Node f) (cap : Strips.steps D b ≤ n) (l : Fin (b+1)) (z : Z) :=
  Tuple.sort (heights X z) (index cap l)

def radius (X : Fin n → Z → Node f) (cap : Strips.steps D b ≤ n) (l : Fin (b+1)) (z : Z) :=
  (X (pick X cap l z) z).radius

end
end Voronoi.RankRows
