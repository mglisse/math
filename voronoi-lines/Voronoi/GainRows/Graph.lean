import Voronoi.GainRows.Path

/-!
# The graph bound when each column stays on one side of its threshold
-/

namespace Voronoi.GainRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets Dial Mast Compression
open scoped Classical
noncomputable section

variable {d n m b h L J k q j F N : ℕ} {S : Sample R3 (some d)}
variable {C K G H R c ε η δ : ℝ} {a a' : ℕ → ℕ} {e : Bool} {i i' : Finset S.label}
variable {p : Plot.Parameters (some d)} {f : Plot.Model S p} {s : Plot.Scene f}
variable {w w' : s.Cell → ℕ} {u v r : Finset S.label → s.Cell} {D₁ : Finset S.label → ℝ}
variable {Z β : Type} {E W : Finset Z} {x y z : Z} {a₀ : Bool}
variable {V : Bool → Z → β} {l : Z → S.label × S.label}
variable {X : Fin n → Z → Finset S.label}
variable {i₀ i₁ i₂ : Fin n} {j₀ j₁ : Fin b}
variable {I : Finset (Finset S.label)} {D : ℕ} {O : Z → R3} {T : Z → ℝ}
variable {name : Finset S.label → ℕ}

def Tagged (S : Sample R3 (some d)) (X : Fin n → Z → Finset S.label) (T : Z → ℝ) (x : Z) :=
  (∀ i, S.d (X i x) ≤ T x) ∨ ∀ i, T x ≤ S.d (X i x)

namespace Rows

variable (g : Rows s I name X V l E O T R)
include g

theorem gap (t : DuoRows.Scale p H R k) (m : x ∈ E) (a : y ∈ E) (eq : V e x = V e y)
    (l₀ : i₀.val+10002 ≤ i₁.val) (tag : Tagged S X T x) :
    Duo.Gap f (T x) (X i₀ x) (X i₁ y) := by
  let k₀ : Fin n := ⟨i₀.val+10001,by omega⟩
  have v₀ : k₀ < i₁ := Fin.lt_def.mpr (by unfold k₀; dsimp; omega)
  exact (g.path t m).cross (r₀:=i₀) (r₁:=k₀) tag le_rfl (g.member a _)
    (g.grow _ _ m _ a eq _ _ v₀).le

theorem uniform (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ)
    (t : DuoRows.Scale p H R k) (cap : 10002*(2*b) ≤ n) (tag : ∀ x ∈ E, Tagged S X T x) :
    ThinAt V E J := by
  apply DuoRows.Rows.graph (s:=s) (l:=l) (O:=O) (T:=T) (Y:=fun i => X (Gain.pick cap i)) _ cfg pc
  refine ⟨g.copies,fun _ m i => g.edge _ _ m,fun _ _ m _ a eq i => g.locate t m a eq _,
    ?_,fun _ _ m _ a eq _ _ lt => g.gap t m a eq (Gain.skip cap lt) (tag _ m),?_⟩
  · intro x m i
    exact (mul_le_mul_of_nonneg_right t.high (g.pos x).le).trans
      ((g.low false _ m _ m rfl _).trans (s.travel (g.member m _)).2)
  intro e x m y a eq i j lt
  exact g.advance t m a eq (Fin.lt_def.mpr (by have := Gain.skip cap lt; omega))

end Rows

end
end Voronoi.GainRows
