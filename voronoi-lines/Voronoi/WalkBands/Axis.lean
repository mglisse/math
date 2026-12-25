import Voronoi.WalkBands.Scale

/-!
# Uniform estimates in the chosen coordinates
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

theorem Vertical.sub (v : Vertical T E B) (d : F ⊆ E) : Vertical T F B :=
  ⟨fun _ h => v.1 _ (d h),fun _ h => v.2 _ (d h)⟩

theorem Tight.sub (w : Tight T E c) (d : F ⊆ E) : Tight T F c :=
  fun _ h _ g => w _ (d h) _ (d g)

theorem Along.sub (w : Along T E B δ) (d : F ⊆ E) : Along T F B δ :=
  fun _ h _ g => w _ (d h) _ (d g)

theorem narrow (w : Model T V F P f) (p : Far P (F.image f) 6 η)
    (v : Vertical T F B) : Narrow P (F.image f) 6 η B := by
  refine ⟨p,?_,?_,?_⟩
  · intro j m
    obtain ⟨e,h,rfl⟩ := mem_image.mp m
    rw [w.chord h]
    exact (v.1 _ h).1
  · intro j m
    obtain ⟨e,h,rfl⟩ := mem_image.mp m
    rw [w.chord h]
    exact (v.1 _ h).2
  intro j m a
  obtain ⟨e,h,rfl⟩ := mem_image.mp m
  rw [w.N h]
  exact v.2 _ h a

end
end Voronoi.WalkBands
