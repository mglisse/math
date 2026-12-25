import Voronoi.AngleRules.Read
import Voronoi.OffsetTests.Statement

/-!
# The count with frames chosen locally
-/

namespace Voronoi.AngleRules

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularScale OffsetRules
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {a b c d i j h l y z x : α} {F G : α → α → Prop}
variable {W : Finset (α × α)} {L : α → Site E} {f : Frame E}
variable {ε K θ : ℝ} {H X w : α → α → ℝ}

open Towers OffsetWalks

def Supplied (L : α → Site E) (W : Finset (α × α)) :=
  ∃ F f ε K θ H X, Trial W F f L ε K θ H X

def Sufficient (L : α → Site E) (S : Finset (α × α)) (h : ℕ) :=
  ∀ e ∈ S, ∀ W ⊆ near S e (h+2), W.card ≤ 30 → Supplied L W

variable {S : Finset (α × α)} {n r : ℕ}

theorem tested (s : Sufficient L S n) : OffsetTests.Tested (offset L) S n := by
  intro e m T u h
  obtain ⟨_,_,_,_,_,_,_,q⟩ := s _ m _ u h
  exact ⟨q.rules⟩

theorem thin [Fintype α] (size : 2*Fintype.card α ≤ tower r)
    (s : Sufficient L S (11*r+1)) :
    Log.Cut.Overlap.Thin Prod.fst Prod.snd S (OffsetTests.expense r) :=
  OffsetTests.density size (tested s)

theorem graph [Fintype α] {side : α → Prop} (bip : ∀ e ∈ S, side e.1 ∧ ¬side e.2)
    (s : Sufficient L S (11*(logStar (Fintype.card α)+2)+1)) :
    S.card ≤ 2^((logStar (Fintype.card α)+3)*916+3) * Fintype.card α :=
  OffsetTests.graph bip (tested s)

end
end Voronoi.AngleRules
