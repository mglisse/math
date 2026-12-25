import Voronoi.CompassRows.Advance

/-!
# The local graph test on a common branch
-/

namespace Voronoi.CompassRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Duo Compression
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
variable {I : Finset (Finset S.label)} {D : ℕ}
variable {A R₀ : Finset S.label → Finset S.label → Prop}

namespace Window

variable (g : Window s I u A R₀ X V l E)
include g

theorem graph (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ)
    (t : DuoRows.Scale p H R k) (B : BranchRows.Selection n (2*b+1) k) : ThinAt V E J := by
  apply DuoRows.Rows.graph (s:=s) (l:=l) (O:=center s u X B) (T:=sizeAt s u X B)
    (Y:=fun i => X (B.rows i.castSucc)) _ cfg pc
  exact ⟨g.rows.copies,fun _ m _ => g.rows.label _ _ m,
    fun _ _ m _ a eq i => g.locate B t m a eq i.castSucc,
    fun _ m i => g.tiny B t m i.castSucc,
    fun _ _ m _ a eq _ _ lt => g.gap B t m a eq (Fin.castSucc_lt_castSucc_iff.mpr lt),
    fun _ _ m _ a eq _ _ lt => g.advance B t m a eq lt⟩

end Window

theorem test (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ)
    (t : DuoRows.Scale p H R k) (o : Branches.Traversal w) (a : Compass.Test (s:=s) I u A)
    (b₀ : Link s I u A R₀ w) :
    RunLists.Test I (w ∘ u) f.R.short R₀ h (BranchRows.span (2*b+1) k) J := by
  obtain ⟨B⟩ := BranchRows.sample (k:=k) (Nat.succ_pos (2*b))
  intro Z β _ V l E X _ g
  exact (window o a b₀ g).graph cfg pc t B

end
end Voronoi.CompassRows
