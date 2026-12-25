import Voronoi.WalkSteps.Restrict

/-!
# Getting a local geometric test from a walk
-/

namespace Voronoi.WalkSteps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {c ε η J s : ℝ} {w : Finset S.label → ℝ}
variable {F G : S.label → S.label → Prop} {n m k l : ℕ}
variable {i j : Fin n} {U W E : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {d₀ : LocalSteps S c ε η J s w F n}

open Exposure Sectors
variable {d : ℕ} {S : Sample R3 (some d)} {F : S.label → S.label → Prop}
variable {w : Finset S.label → ℝ} {Y : Layout S} {X : LocalSteps S c ε η J s w F n}
variable {E W T U : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {r b : Fin (S.k+2)} {o : Bool} {t : Fin m → Fin n}

theorem test (a : LocalFrames.Ready Y c m) (roles : RoleGraph S F r b)
    (sub : ∀ e ∈ E, F e.1 e.2)
    (walk : ∀ e ∈ U, ∀ f ∈ U, OffsetWalks.Steps E e l f)
    (few : U.card ≤ 61) (ne : U.Nonempty) (p : Spaced t l)
    (data : LocalFrames.Measures S (views X t U) W (directed Y.1 o)) :
    AngleRules.Supplied (directed Y.1 o) W := by
  obtain ⟨step,v,eq⟩ := local_order X sub walk p
  have size := labels_le S U
  have rr : RoleGraph S (graph U) r b :=
    roles.sub (fun x y m => sub (x,y) (walk _ m _ m).last)
  obtain ⟨e,h⟩ := ne
  rw [← eq] at data
  exact a step v (by omega) rr ⟨e,h⟩ data

theorem around (u : U ⊆ OffsetWalks.near E e l) :
    ∀ x ∈ U, ∀ y ∈ U, OffsetWalks.Steps E x (l+l) y :=
  fun _ m _ n => OffsetWalks.spread (u m) (u n)

end
end Voronoi.WalkSteps
