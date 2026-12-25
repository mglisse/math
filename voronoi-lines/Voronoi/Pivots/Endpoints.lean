import Voronoi.Pivots.Stars

/-!
# An exception list for the terminal colors at either end
-/

namespace Voronoi.Pivots

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}

variable {t l u : ℕ} {R : α → ℕ} {v : α → β} {H : α → Finset ι}
open Repetition (row mid)

variable {L : Bool → α → α}

def Budget (F : Finset α) (H : α → Finset ι) (m : ℕ) :=
  ∀ x ∈ F, (H x).card ≤ m

def Steady (V : Bool → α → β) (F : Finset α) (W : Finset ι) (P : α → α → Prop)
    (D : ι → α → ℕ) (L : Bool → α → α) (H : α → Finset ι) :=
  ∀ ⦃j⦄, j ∈ W → ∀ ⦃x y a⦄, x ∈ F → y ∈ F → V a x = V a y →
    (x = y ∨ P x y) → j ∉ H x → j ∉ H y → D j (L (!a) x) ≤ D j (L (!a) y)

/-- Every edge can choose its own exceptional layers. After their removal
the terminal colors on every remaining star are in order. -/
theorem endpoints (p : Basis V E W D P k h M) (b : n ≤ h) (s : F ⊆ E)
    (d : Width V F t) (w : Paths V E F P n L) :
    ∃ H, Budget F H (2*(t*k)) ∧ Steady V F W P D L H := by
  refine ⟨_,fun _ m => exempt_size p b w t m,?_⟩
  intro j u x y a m r f q z l
  exact ordered_at p.agree d s m r f q u
    (fun h => z (included _ h)) (fun h => l (included _ h))

end
end Voronoi.Pivots
