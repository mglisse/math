import Voronoi.LocalAngles.Ordinary

/-!
# The local angular bound, linear length and single exponential density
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

theorem local_angles : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c, 0 < c → c ≤ c₀ →
    ∀ χ, ∃ A : ℕ, 0 < A ∧ Test χ c A := by
  obtain ⟨c₀,pc₀,h⟩ := LocalFrames.ready
  refine ⟨c₀,pc₀,?_⟩
  intro c pc cap
  have some_case (d : ℕ) : ∃ A : ℕ, 0 < A ∧ Test (some d) c A := by
    obtain ⟨k,w⟩ := h c pc cap d
    refine ⟨C k,pos k,?_⟩
    intro S ε η J s w' G r n X many size q
    obtain ⟨Y,a⟩ := w S
    exact measured X q a many size
  intro χ
  cases χ with
  | none =>
    obtain ⟨A,p,t⟩ := some_case 0
    exact ⟨A,p,ordinary t⟩
  | some d => exact some_case d

variable {χ : Option ℕ} {S : Sample R3 χ} {G : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {A : ℕ}

theorem Test.cover (a : Test χ c A) (X : LocalSteps S c ε η J s w G n)
    (size : A*(logStar (Fintype.card S.label)+3) ≤ n) (q : ℕ) :
    Sparse univ G q (A*2^((logStar (Fintype.card S.label)+3)*916)) :=
  a S X (OffsetWalks.sufficient _) size q

end
end Voronoi.LocalAngles
