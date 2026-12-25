import Voronoi.ListCopies.Embedding

/-!
# Core points and travel in the tagged list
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

namespace Model
variable (w : Model T V F P f)
include w

theorem data (h : e ∈ F) (a) : P.data (f e) a = T.data e a := by
  rw [ListData.data,w.label,w.base _ h]
  rfl

theorem Q (h : e ∈ F) (a) : P.Q (f e) a = T.Q e a := by
  rw [ListData.Q,w.label,w.base _ h]
  rfl

theorem N (h : e ∈ F) (a) : P.N (f e) a = T.N e a := by
  rw [ListData.N,w.label,w.base _ h]
  rfl

theorem move (h : e ∈ F) (i a) : P.V (f e) i a = T.M e i a := by
  rw [ListData.V,w.label,w.base _ h,w.step _ h]
  rfl

theorem chord (h : e ∈ F) : P.D (f e) = T.D e := by
  rw [ListData.D,w.Q h,w.Q h,norm_sub_rev,← dist_eq_norm]
  rfl

theorem ray (h : e ∈ F) (i a) : P.ray (f e) i a = T.R e i a := by
  rw [ListData.ray,w.move h]
  rfl

theorem roles (c : Colors T F r s) : ContactOrder.roles (F.image f) := by
  intro a e m x g
  obtain ⟨e,h,rfl⟩ := mem_image.mp m
  obtain ⟨x,k,rfl⟩ := mem_image.mp g
  rw [w.label,w.label]
  cases a
  · exact (c _ h).1.trans (c _ k).1.symm
  exact (c _ h).2.trans (c _ k).2.symm

end Model

end
end Voronoi.ListCopies
