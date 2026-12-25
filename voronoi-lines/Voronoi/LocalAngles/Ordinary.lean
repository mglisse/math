import Voronoi.LocalAngles.Cost
import Voronoi.ContactOrder.Weak

/-!
# The ordinary nearest-line case uses the same comparisons
-/

namespace Voronoi.LocalAngles

open Finset Exponent Exponent.Count Nearest Synchrony Exposure Sectors WalkSteps Log.Cut.Overlap ColumnChoices Towers
open scoped Classical
noncomputable section

variable {c ε η J s : ℝ} {d k l m n q r : ℕ} {S : Sample R3 (some d)}
variable {G : S.label → S.label → Prop} {w : Finset S.label → ℝ} {Y : Layout S}
variable {X : LocalSteps S c ε η J s w G n} {L : S.label → Site R3}
variable {E W F B : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r' b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

variable {S : Sample R3} {G : S.label → S.label → Prop} {w : Finset S.label → ℝ}

def record (X : LocalSteps S c ε η J s w G n) :
    LocalSteps (ContactOrder.recorded S) c ε η J s w G n where
  setup := X.setup
  dir := X.dir
  cap := X.cap
  size := X.size
  row := X.row
  which := X.which
  V := X.V
  unit := X.unit
  pin := by
    intro i e
    have h := X.pin i e
    exact ⟨⟨h.hit.mem,h.hit.left,h.hit.right,h.hit.ne⟩,h.first,h.near,h.off,h.small⟩
  order := X.order
  same := X.same

def Test (χ : Option ℕ) (c : ℝ) (A : ℕ) :=
  ∀ (S : Sample R3 χ) ⦃ε η J s : ℝ⦄ ⦃w : Finset S.label → ℝ⦄
      ⦃G : S.label → S.label → Prop⦄ ⦃r n : ℕ⦄,
    LocalSteps S c ε η J s w G n → 2*Fintype.card S.label ≤ tower r → A*(r+1) ≤ n →
      ∀ q, Sparse univ G q (A*2^((r+1)*916))

theorem ordinary {A : ℕ} (h : Test (some 0) c A) : Test none c A :=
  fun S _ _ _ _ _ _ _ _ X m n => h (ContactOrder.recorded S) (record X) m n

end
end Voronoi.LocalAngles
