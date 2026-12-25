import Voronoi.ChartCodes.Constants
import Voronoi.ContactOrder.Both

/-!
# Direction codes on the untagged table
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

def letter (T : Table S Z n) (u : R3 → Fin g) (e : Z) (i : Fin n) : Alphabet g :=
  (fun a => u (ListCopies.axis T e a),fun a => u (T.R e i a))

def Same (T : Table S Z n) (E : Finset Z) (u : R3 → Fin g) (w : Alphabet g) :=
  ∀ e ∈ E, ∀ i, letter T u e i = w

theorem Same.sub (p : Same T E u₀ w₀) (s : F ⊆ E) : Same T F u₀ w₀ :=
  fun _ m => p _ (s m)

theorem coded (w : Model T V F P f) (p : Far P (F.image f) 6 η)
    (t : ChartCodes.Fine u₀ η) (v : Same T F u₀ w₀) : Coded P (F.image f) 6 η := by
  refine ⟨p,?_,?_⟩
  · intro a X l Y k
    obtain ⟨x,h,rfl⟩ := mem_image.mp l
    obtain ⟨y,m,rfl⟩ := mem_image.mp k
    refine (t _ _ (p.unit_chord (mem_image_of_mem f h) a).le
      (p.unit_chord (mem_image_of_mem f m) a).le ?_).le
    rw [w.axis_eq h,w.axis_eq m]
    let i : Fin n := ⟨0,p.many⟩
    exact congrFun (congrArg Prod.fst ((v _ h i).trans (v _ m i).symm)) a
  intro a X l Y k i j
  obtain ⟨x,h,rfl⟩ := mem_image.mp l
  obtain ⟨y,m,rfl⟩ := mem_image.mp k
  refine (t _ _ (p.unit_ray (mem_image_of_mem f h) i a).le
    (p.unit_ray (mem_image_of_mem f m) j a).le ?_).le
  rw [w.ray h,w.ray m]
  exact congrFun (congrArg Prod.snd ((v _ h i).trans (v _ m j).symm)) a

end
end Voronoi.WideStars
