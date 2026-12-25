import Voronoi.LocalWindows.Samples

/-!
# The local test on copies of the event lists
-/

namespace Voronoi.LocalWindows

open Finset Timeline RankWords Endpoint
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [LinearOrder ι]
variable {A : γ → Finset ι} {E : Finset γ} {f : γ → α × α} {P : α → Finset ι}
variable {p q s : Finset ι} {t v : ι}
variable {i j k L b D N M C : ℕ} {z w : Word k} {Q : ℕ → Finset (Word k)}
variable {r u : Fin (k+1) → ι} {x : Fin L → ι}
variable {U : α → Finset (Word k)} {Z : Type} [Fintype Z]
variable {e : Z → γ} {X : Fin b → Z → ι} {V : Bool → Z → β}

def Cost (U : α → Finset (Word k)) (P : α → Finset ι) (C : ℕ) :=
  ∀ a, (U a).card ≤ 4*C*(P a).card

def Paid (f : γ → α × α) (A : γ → Finset ι) (P : α → Finset ι) (E : Finset γ) :=
  ∀ y ∈ E, Separated (A y) (P (f y).1) ∧ Separated (A y) (P (f y).2)

def Ordered (X : Fin b → Z → ι) (V : Bool → Z → β) :=
  ∀ a i j, i < j → ∀ u v, V a u = V a v → X i u < X j v

/-- Different copies of a label need not compare any times. At a given
copy, a name may appear only once. An occurrence in a given row
identifies its edge when its name is known. -/
def Test (f : γ → α × α) (A : γ → Finset ι) (E : Finset γ) (b D : ℕ) :=
  ∀ (Z β : Type) [Fintype Z] (e : Z → γ) (V : Bool → Z → β) (X : Fin b → Z → ι),
    (∀ z, e z ∈ E) → (∀ i z, X i z ∈ A (e z)) →
    (∀ a u v, V a u = V a v → side a (f (e u)) = side a (f (e v))) →
    (∀ a u v, V a u = V a v → e u = e v → u = v) →
    (∀ i, Function.Injective (fun z => (e z,X i z))) →
    Ordered X V → Fintype.card Z ≤ D * ((univ.image (V false)).card + (univ.image (V true)).card)

def Access (U : α → Finset (Word k)) (P : α → Finset ι) (f : γ → α × α)
    (e : γ) (x : Fin L → ι) :=
  ∃ (y : Fin (k+1) → Fin L) (w : Bool → Word k), ∀ a,
    w a ∈ U (side a (f e)) ∧ Cuts (P (side a (f e))) (w a) (x ∘ y)

end
end Voronoi.LocalWindows
