import Voronoi.StationSlots.Fixed

/-!
# Allowing different choices of rows on different edges
-/

namespace Voronoi.StationSlots

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StationRows StationBands
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}
variable {s : Fin m → (Fin (k+1) ↪o Fin n)} {s₀ : Fin m → Z → Fin k}
variable {i' j' : Fin m} {q₁ q₂ : Fin k}

def selected (T : Table S Z n) (s : Fin m → (Fin (k+1) ↪o Fin n)) (s₀ : Fin m → Z → Fin k) :=
  EscapeRows.row T (after s) s₀

variable (q₀ : Window T V E L P₀ Y c ε η R H τ)
include q₀

theorem choose (sub : F ⊆ E) (h : EscapeRows.Windows s) (s₀ : Fin m → Z → Fin k) :
    Window (selected T s s₀) V F L P₀ Y c ε η R H τ := by
  refine ⟨⟨q₀.copies.sub sub,fun _ l => q₀.core _ (sub l),
    fun e l i => q₀.outer _ (sub l) (after s i (s₀ i e))⟩,
    q₀.board,q₀.size,fun e m i => q₀.sign _ (sub m) (after s i (s₀ i e)),
    fun e z w i j => q₀.pin (w.sub sub) (after s i (s₀ i e)) (after s j (s₀ j z)),
    fun e z w i => q₀.base (w.sub sub) (after s i (s₀ i z)),?_⟩
  intro a e m z u eq i j lt
  exact q₀.order _ _ (sub m) _ (sub u) eq _ _
    (h lt (s₀ i e).succ (s₀ j z).succ)

theorem reaching (m : e ∈ E) (i) :
    len T i e ≤ P₀.diam (T.X i e) := by
  have x := q₀.outer _ m i
  exact ((S.s.mark _ x.mem).spread _ x.right _ x.left).trans (q₀.board.base _ x.mem)

theorem time (m : e ∈ E) (i) :
    P₀.diam (T.X i e) ≤ P₀.time (T.X i e) := by
  have x := q₀.outer _ m i
  exact (q₀.board.first _ x.mem).trans (q₀.board.last _ x.mem)

end
end Voronoi.StationSlots
