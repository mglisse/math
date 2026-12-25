import Voronoi.LocalTrials.Subsets
import Voronoi.TapeRows.Plan
import Voronoi.Rail.Shift

/-!
# A sufficient weighted estimate after passing to every third round
-/

namespace Voronoi.LocalTrials

open Finset Endpoint Timeline LocalForks
open scoped Classical
noncomputable section

variable {ι α β γ δ : Type} {E V : Finset (δ × δ)} {A B C D : δ × δ}
variable {h n m r L : ℕ} {u : ι → ℕ} {o : Suffix.Role} {f : Suffix.Board ι α β γ}
variable {name : δ × δ → β} {v : δ → α} {q : δ → ι} {x : Fin h → δ × δ → ι}

variable {χ : Option ℕ} {S : Exponent.Nearest.Sample Exponent.R3 χ} {p : Plot.Parameters χ}
variable {g : Plot.Model S p} {s : Plot.Scene g} {I : Finset (Finset S.label)}
variable {a : Tape.Plan s I β}

def Trials (a : Tape.Plan s I β) (o : Suffix.Role) (E : Finset (δ × δ)) (L : ℕ)
    (name : δ × δ → β) (v : δ → S.label) (q : δ → I) (x : Fin n → δ × δ → I) :=
  ∀ V ⊆ E, Patch V → Rail.Trial a o V L name v q x

theorem test {C D : ℕ} (l : 3*n ≤ h) (g₀ : C ≤ D)
    (t : ∀ ⦃δ : Type⦄ [Fintype δ] (E : Finset (δ × δ)) (name : δ × δ → β)
      (v : δ → S.label) (q : δ → I) (x : Fin n → δ × δ → I),
      Trials a o E Joint.copies name v q x → Cheap E C) :
    TapeRows.Test a o h D := by
  intro δ _ E name v q x t₀
  have b := t E name v q (x ∘ pick l) (fun _ y p => on_patch t₀ l y p)
  exact fun w => (b w).trans (Nat.mul_le_mul_right _ g₀)

end
end Voronoi.LocalTrials
