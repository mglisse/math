import Voronoi.Tandem.Plan

/-!
# Using the real position and width of each group
-/

namespace Voronoi.Tandem

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Ribbon Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j : Finset S.label}
variable {E F : Type} {T : R3 → E} {u : Finset S.label → E}
variable {w : Finset S.label → ℝ} {a b m n C L : ℕ} {R K J : ℝ} {f g x y : ℕ → ℕ}
variable {V : ℕ → Motion χ} {Q : Sample R3 χ → Prop}

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MetricSpace F] [Nonempty F]

def steps (V : Motion χ) (a : ℕ) := 2*(V.need+a)+1
def charge (V : Motion χ) (a : ℕ) (f : ℕ → ℕ) (h : ℕ) :=
  density (2^(steps V a)*(V.price V.need h + f h))

theorem centers (V : Motion χ) (p : Plan S T w F a b m R J f L)
    {z : Finset S.label → R3} {u : Finset S.label → Finset S.label} (t : Places S T w z u) :
    Draw ((E × ℝ) × F) (b+1+steps V a) (max (gap R) J)
      (max (charge V a f (levels S.n)) L) m S := by
  letI : DecidableEq (E × ℝ) := Classical.typeDecidableEq _
  have s : Overlay.Test S.M (reprPt T w z u) (steps V a) (gap R) (charge V a f (levels S.n)) :=
    Overlay.test S.rank_size fun _ h A =>
      t.tally h p.task (lt_add_one _) V (Nat.lt_succ_self _) A
  refine combine s (large _) ?_
  intro i h
  obtain ⟨l,r⟩ := t.leaf h
  exact p.leaf _ (filter_subset _ _) (z (u i)) l r

end
end Voronoi.Tandem
