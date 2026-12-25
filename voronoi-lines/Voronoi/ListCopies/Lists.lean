import Voronoi.ListCopies.Image

/-!
# Using the fixed list estimates on one local test
-/

namespace Voronoi.ListCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}

theorem lists (q : Ready T V E L K η) (p : 0 < η) (s : η ≤ 1) (many : 0 < n)
    (u : F ⊆ E) (m : Small V F) :
    ∃ (P : ListData S n K) (f : Z → Edge S), Model T V F P f ∧ Far P (F.image f) 6 η := by
  obtain ⟨A,z⟩ := q.lists _ u m
  have v := q.sub u
  obtain ⟨P,f,rfl,w⟩ := lift v.toValid m v.simple A
  refine ⟨P,f,w,w.valid v.toValid m z,many,p,s,z.gap,?_⟩
  intro b g i
  obtain ⟨e,h,rfl⟩ := mem_image.mp g
  rw [w.chord h]
  exact z.long _ h i

end
end Voronoi.ListCopies
