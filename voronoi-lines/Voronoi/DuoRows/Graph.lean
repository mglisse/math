import Voronoi.DuoRows.Table
import Voronoi.StationRows.Test

/-!
# Sparse graphs from local turning and separation
-/

namespace Voronoi.DuoRows

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths SpatialTree Tier Plot Tickets CoreTable PlaneCopies Compression Dial Duo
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
variable {O : Z → R3} {T : Z → ℝ}
variable {Y : Fin (2*n) → Z → Finset S.label}
open Strides (step between)

namespace Rows

variable (b₀ : Rows s V l E Y O T H)
include b₀

theorem run (cfg : StationRows.Setup d n J H G δ) (pc : p.c ≤ δ) (t : Fin n) :
    let A := selected S l Y t
    TurnStars.Run A V E 1 f.t (StationStars.read A (axis s false)) (1/1000) G δ := by
  refine ⟨⟨b₀.copies,fun _ m => b₀.hit m (step t),fun _ m i => b₀.hit m (step i)⟩,
    by norm_num,fun _ m => wide f m,fun _ m => b₀.start m (step t),?_,?_,?_,?_,?_⟩
  · intro x m i j
    have r₀ := b₀.hit m (step i)
    have r₁ := b₀.hit m (step j)
    exact (f.group.cap _ r₀.mem _ r₀.left _ r₁.mem _ r₁.left).trans pc
  · intro x m
    have r₀ := b₀.hit m (step t)
    exact (f.group.dir _ r₀.mem _ r₀.right _ r₀.mem _ r₀.left).trans pc
  · intro e x m y n₀ eq i j o
    have v₀ := b₀.close m n₀ eq (step i) (step t) o
    have d₀ : 0 ≤ H := by linarith only [cfg.big]
    have u₀ := mul_le_mul_of_nonneg_right cfg.margin
      (dist_nonneg (x:=S.Q (Y (step i) x) (l x).1) (y:=S.Q (Y (step t) y) (Endpoint.side o (l y))))
    apply le_trans _ (b₀.tiny _ m (step j))
    change G*dist (S.Q (Y (step i) x) (l x).1) (S.Q (Y (step t) y) (Endpoint.side o (l y))) ≤ _
    linarith only [u₀,mul_le_mul_of_nonneg_left v₀ d₀]
  · intro e x m y n₀ eq i j lt
    rw [b₀.agree m lt e]
    exact StationStars.move_step (b₀.move m n₀ eq lt) (b₀.self m (step i)).mem
  intro x m i j lt
  exact Or.inr fun _ _ n₀ eq k o => b₀.clear pc m lt n₀ eq t k o

theorem graph (cfg : StationRows.Setup d n J H G δ) (pc : p.c ≤ δ) : ThinAt V E J := by
  simpa only [Nat.mul_one] using cfg.test (b₀.run cfg pc ⟨0,cfg.rows⟩) le_rfl

end Rows

end
end Voronoi.DuoRows
