import Voronoi.LocalLists.Uniform
import Voronoi.ContactOrder.Checks

/-!
# Tagging the vertices of a six-edge test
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

/-- Only names of vertices are needed in the geometric test.
A singleton time set suffices to encode each copy. -/
theorem tags (q : Valid T V F L K) (m : Small V F) :
    ∃ f : Z → Edge S, (∀ e a, site (f e) a = T.label e a) ∧
      ∀ a, ∀ e ∈ F, ∀ x ∈ F, side a (f e) = side a (f x) ↔ V a e = V a x := by
  obtain ⟨e,h⟩ := m.used
  have size (a : Bool) : (F.image (V a)).card ≤ S.n^4 :=
    card_image_le.trans (m.size.trans
      ((by decide : 6 ≤ 2^4).trans (Nat.pow_le_pow_left (two_labels q h) _)))
  let c (a : Bool) (x : Z) := GraphCopies.number (F.image (V a)) (size a) (V a x)
  let t (a : Bool) (x : Z) : Vertex S := (T.label x a,{c a x})
  let f (z : Z) := (t false z,t true z)
  have at_side (a : Bool) (x : Z) : side a (f x) = t a x := by cases a <;> rfl
  refine ⟨f,fun _ a => by rw [site,at_side],?_⟩
  intro a x i y j
  rw [at_side,at_side]
  constructor
  · intro l
    have d : ({c a x} : Finset (Time S)) = {c a y} := congrArg Prod.snd l
    exact number_inj (size a) (mem_image_of_mem _ i) (mem_image_of_mem _ j)
      (singleton_inj.mp d)
  intro v
  exact Prod.ext (q.copies.fixed a i j v) (by simp only [t,c,v])

end
end Voronoi.ListCopies
