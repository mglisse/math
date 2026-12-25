import Voronoi.RankRows.Cross

/-!
# Finding a small common ancestor from just one column
-/

namespace Voronoi.RankRows

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {U Z β : Type} [MetricSpace U] {S : Finset U} {f : Levels S}
variable {E W : Finset Z} {x y u v z : Z} {a : Bool} {V : Bool → Z → β}
variable {n m b h D j₀ k₀ : ℕ} {i j : Fin n} {l t : Fin (b+1)}
variable {K H G : ℝ} {w : Node f → ℕ} {O : Z → U} {X : Fin n → Z → Node f}

namespace Columns
variable (c : Columns X V E w O H)
include c
variable (p : Setup U D H K)
include p
variable (cap : Strips.steps D b ≤ n)
include cap

theorem inside (u : x ∈ E) (v : y ∈ E) (g : V a x = V a y) (l : Fin (b+1)) :
    ∃ i : Fin n, ∃ P : Node f, P.radius ≤ radius X cap l x ∧ P < X i x ∧ P < X i y := by
  let T := early (heights X x) (index cap l)
  have size : 4*D < T.card := by
    unfold T
    rw [card_early]
    exact Nat.lt_succ_of_le (enough cap l)
  let t := heights X x (pick X cap l x)
  have small : ∀ i ∈ T, ∃ u, dist (two X x y i u).center (O x) ≤ H*(two X x y i u).radius ∧
      (two X x y i u).radius ≤ K*f.scale t := by
    intro i m
    exact ⟨false,c.near i x u,(f.strict.monotone (low (heights X x) m)).trans
      (le_mul_of_one_le_left (f.pos t).le p.grow)⟩
  obtain ⟨i,_,P,h,z⟩ := Strips.inside c.order (c.ordered u v g) p.near p.grow p.pack small size
  exact ⟨i,P,f.strict.monotone h,z false,z true⟩

end Columns

end
end Voronoi.RankRows
