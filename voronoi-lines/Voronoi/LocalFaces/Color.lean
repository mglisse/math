import Voronoi.LocalFaces.Read
import Voronoi.Vane.Contacts

/-!
# Selecting common secants and an additional finite label
-/

namespace Voronoi.LocalFaces

open Finset Exponent Exponent.Nearest Departure Arena Timeline
open scoped Classical
noncomputable section

variable {f : Frame R3} {α β : ℝ} {X Y N T P Q : R3}
variable {ι : Type} {E V : Finset ι} {u v : ι → Site R3} {A B : ι}
variable {n m k : ℕ} {Y₀ : Fin n → ι → R3} {d : Fin n → ι → ℝ}
variable {i j : Fin n} {t : Fin m ↪o Fin n}

variable {F : Fin (n+1) → ι → R3} {g : Fin (n+1) → ι → ℝ}

variable {γ κ : Type} [Fintype γ] [Fintype κ] {E₀ : Finset (γ × γ)}
variable {Y₁ : Fin (n+1) → γ × γ → R3}

def steps (h m : ℕ) := count*h*m+1

def cost (C h n : ℕ) := C * (2*(count*h)^n)

theorem select (a : Fin (n+1) → γ × γ → κ)
    (w : steps (Fintype.card κ) m ≤ n)
    (test : ∀ V ⊆ E₀, ∀ t : Fin (m+1) ↪o Fin n, ∀ z,
      (∀ i, ∀ A ∈ V, a (indices t i) A = z) →
      (∀ A ∈ V, ∀ B ∈ V, ∀ i j, code Y₁ A (t i) = code Y₁ B (t j)) →
      Cheap V k) :
    Cheap E₀ (cost k (Fintype.card κ) n) := by
  let c (A : γ × γ) (i : Fin n) := (code Y₁ A i,a i.succ A)
  have size : Fintype.card (Fin count × κ) * m < n := by
    rw [Fintype.card_prod,Fintype.card_fin]
    exact w
  unfold cost
  rw [← Fintype.card_fin count,← Fintype.card_prod]
  refine ContactOrder.words c size ?_
  rintro V y ⟨A,p⟩ t same
  exact test V y t (a (indices t 0) A)
    (fun i B q => congrArg Prod.snd (same _ q _ p i 0))
    (fun _ q _ r i j => congrArg Prod.fst (same _ q _ r i j))

end
end Voronoi.LocalFaces
