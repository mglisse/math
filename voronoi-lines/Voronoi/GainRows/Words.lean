import Voronoi.GainRows.Graph

/-!
# Freezing the diameter tests at the column thresholds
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

def need (b : ℕ) := 10002*(2*b)
def length (b : ℕ) := Fintype.card Bool * need b + 1
def charge (b J : ℕ) := J*Fintype.card (Fin (length b) → Bool)

theorem graph (cfg : StationRows.Setup d b J H G δ) (pc : p.c ≤ δ)
    (t : DuoRows.Scale p H R k) {Y : Fin (length b) → Z → Finset S.label}
    (g : Rows s I name Y V l E O T R) : ThinAt V E (charge b J) := by
  let code (x : Z) (i : Fin (length b)) := decide (S.d (Y i x) ≤ T x)
  apply ThinCodes.finite code
  rintro W a ⟨z,m⟩ same
  obtain ⟨c₀,r₀,h₀⟩ := Exponent.Count.repeated (m:=need b) (code z) (Nat.lt_succ_self _)
  apply (g.sub a r₀).uniform cfg pc t (Nat.le_succ (need b))
  intro x u₀
  have v₀ (i) : decide (S.d (Y (r₀ i) x) ≤ T x) = c₀ :=
    (congrFun (same x u₀ z m) (r₀ i)).trans (h₀ i)
  cases c₀
  · exact Or.inr fun i => le_of_not_ge (of_decide_eq_false (v₀ i))
  exact Or.inl fun i => of_decide_eq_true (v₀ i)

end
end Voronoi.GainRows
