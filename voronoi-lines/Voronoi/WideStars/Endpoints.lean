import Voronoi.WideStars.Increase

/-!
# Paying for distinct partner labels at a common vertex
-/

namespace Voronoi.WideStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies LocalLists Endpoint ContactOrder ListCopies Compression SmallStars ThinCodes
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n}
variable {F W : Finset Z} {t : Fin b ↪o Fin n} {δ τ σ R : ℝ} {a₁ a₂ : Bool}
variable {P : ListData S n K} {f : Z → Edge S}
variable {M M₀ θ : ℝ} {g : ℕ} {u₀ : R3 → Fin g} {w₀ : Alphabet g}

theorem few (p : Limits η M M₀) (w : Model T V F P f) (q : Far P (F.image f) 6 η)
    (u : Both P f V F T.D M M₀ θ) (z : Ready T V F L K η) (a : Bool) :
    Few V F a (Close T.D θ) (Large T.D M₀) := by
  intro U sub t c y
  rcases U.eq_empty_or_nonempty with h|⟨e,h⟩
  · simp [h]
  have g : ContactOrder.few P (F.image f) M θ := (u _ _ (sub h) (y _ h)).2
  have sm : ((U.image f).image fun b => site b (!a)).card ≤ 2 := by
    refine g a _ (image_mono _ sub) ?_ ?_ ?_
    · intro X l Y k
      obtain ⟨x,i,rfl⟩ := mem_image.mp l
      obtain ⟨y,j,rfl⟩ := mem_image.mp k
      exact (w.same _ _ (sub i) _ (sub j)).mpr (t _ i _ j)
    · intro X l Y k
      obtain ⟨x,i,rfl⟩ := mem_image.mp l
      obtain ⟨y,j,rfl⟩ := mem_image.mp k
      rw [w.chord (sub i),w.chord (sub j)]
      exact c _ i _ j
    intro X l
    obtain ⟨x,i,rfl⟩ := mem_image.mp l
    exact bigger p w q (sub i) (y _ i)
  rw [image_image] at sm
  refine le_trans (card_image_of_injOn ?_).symm.le sm
  intro x i y j h
  change site (f x) (!a) = site (f y) (!a) at h
  rw [w.label,w.label] at h
  exact partner z.copies z.simple (sub i) (sub j) (t _ i _ j) h

end
end Voronoi.WideStars
