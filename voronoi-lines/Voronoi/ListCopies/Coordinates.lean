import Voronoi.ListCopies.Model
import Voronoi.ContactOrder.Band

/-!
# Transporting the finite direction and location codes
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

def details (T : Table S Z n) (e : Z) : Full := (T.data e false,T.data e true)

def axis (T : Table S Z n) (e : Z) (a : Bool) :=
  Frame.direction (T.Q e (!a)-T.Q e a)

def dir (T : Table S Z n) (B : Scale R3) (e : Z) (i : Fin n) :=
  Frame.direction (S.Y B (T.X i e)-S.Y B (T.C e))

namespace Model
variable (w : Model T V F P f)
include w

theorem details_eq (h : e ∈ F) : ContactOrder.details P (f e) = details T e := by
  rw [ContactOrder.details,w.data h,w.data h]
  rfl

theorem axis_eq (h : e ∈ F) (a) : P.chordDir (f e) a = axis T e a := by
  rw [ListData.chordDir,w.Q h,w.Q h]
  rfl

theorem dir_eq (h : e ∈ F) (B : Scale R3) (i) :
    Patch.dir P B (f e) i = dir T B e i := by
  rw [Patch.dir,Patch.delta,w.step _ h,w.base _ h]
  rfl

theorem pair (h : e ∈ F) : projectedPairs (F.image f) (T.label e false) (T.label e true) := by
  rw [← w.label e false,← w.label e true]
  exact mem_image.mpr ⟨_,mem_image_of_mem _ h,rfl⟩

end Model

end
end Voronoi.ListCopies
