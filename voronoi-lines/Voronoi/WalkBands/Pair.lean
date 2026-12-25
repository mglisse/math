import Voronoi.WalkBands.Tight

/-!
# Bounded diameter of the data at each vertex
-/

namespace Voronoi.WalkBands

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies SmallStars
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {B : Scale R3} {j₀ : ℕ} {u₀ : ℝ} {M : Finset (Edge S)}

theorem locations (q : Ready T V E L K η) (p : 0 < η) (s : η ≤ 1) (many : 0 < n)
    (b : ThinCodes.band E T.D c) :
    ThinCodes.incident V E (ListCopies.details T) (40*c) := by
  intro a x h y g t
  let U : Finset Z := {x,y}
  have sub : U ⊆ E := sub_pair h g
  obtain ⟨P,f,w,v⟩ := lists q p s many sub (small_pair t)
  have size : Banded P (U.image f) c := by
    intro e m
    obtain ⟨e,z,rfl⟩ := mem_image.mp m
    rw [w.chord z]
    exact b _ (sub z)
  have m : x ∈ U := by simp [U]
  have r : y ∈ U := by simp [U]
  rw [← w.details_eq m,← w.details_eq r]
  exact v.local_data size a _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ r)
    ((w.same _ _ m _ r).mpr t)

theorem one (q : Ready T V E L K η) (p : 0 < η) (s : η ≤ 1) (many : 0 < n)
    (m : x ∈ E) :
    T.D x ≤ 4 ∧ ‖T.N x false‖ = 1 ∧ ‖T.N x true-T.N x false‖ ≤ T.D x := by
  obtain ⟨P,f,w,v⟩ := lists q p s many (sub_pair m m) (small_pair (a:=false) rfl)
  have h : x ∈ ({x,x} : Finset Z) := mem_insert_self _ _
  have g := mem_image_of_mem f h
  rw [← w.chord h,← w.N h,← w.N h]
  exact ⟨v.chord g,v.unit g false,v.across g true⟩

end
end Voronoi.WalkBands
