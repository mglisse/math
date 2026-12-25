import Voronoi.LocalAngles.Letters

/-!
# A fixed word of signs gives the hypotheses for the column selection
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

def bits (X : LocalSteps S c ε η J s w G n) (L : S.label → Site R3) (a : Letter)
    (t : Fin m → Fin n) (x y : S.label) := G x y ∧ ∀ i, key X L (t i) (x,y) = a

variable {a : Letter} {t₀ : Fin (2*k+1) → Fin n}

theorem fixed (low : ∀ ⦃x y⦄, G x y → ‖(Y.1 x).p‖ ≤ ‖(Y.1 y).p‖)
    (sub : ∀ e ∈ E, bits X Y.1 a t₀ e.1 e.2) :
    Fixed X (directed Y.1 a.1) t₀ E := by
  have eq (i) (e) (m : e ∈ E) : key X Y.1 (t₀ i) e = a := (sub e m).2 i
  refine ⟨fun i e m => first (eq i e m),?_,?_⟩
  · intro e m
    simp only [AngleRules.offset,Sectors.station]
    exact low (sub e m).1
  by_cases u : a.2.2 = true
  · exact .inl (fun e m => (third (eq 0 e m)).mpr u)
  refine .inr ⟨fun e m => lt_of_not_ge (fun z => u ((third (eq 0 e m)).mp z)),?_⟩
  exact fun i e m f h z => (second (eq i f h)).mpr ((second (eq i e m)).mp z)

theorem thin (ready : LocalFrames.Ready Y c (k+1)) (roles : RoleGraph S G r' b)
    (low : ∀ ⦃x y⦄, G x y → ‖(Y.1 x).p‖ ≤ ‖(Y.1 y).p‖)
    (many : 2*Fintype.card S.label ≤ tower r)
    (sub : ∀ e ∈ E, bits X Y.1 a t₀ e.1 e.2)
    (space : Spaced t₀ (span (11*r+1))) :
    Thin Prod.fst Prod.snd E (ColumnChoices.cost k r) :=
  ColumnChoices.density ready roles many (fun e m => (sub e m).1) (fixed low sub) space

end
end Voronoi.LocalAngles
