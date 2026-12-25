import Voronoi.WideStars.Codes

/-!
# Choosing a longer continuation inside a test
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

/-- The factor for calling a continuation long is big enough for
both the direction comparison and the six-edge exclusion. -/
structure Limits (η M M₀ : ℝ) : Prop where
  good : 0 < η
  small : η ≤ 1
  large : M ≤ M₀
  ratio : 1 ≤ η*M₀

theorem bigger (p : Limits η M M₀) (w : Model T V F P f) (q : Far P (F.image f) 6 η)
    (m : e ∈ F) (l : More V F a (Large T.D M₀) e) :
    grows P (F.image f) M a (f e) := by
  obtain ⟨x,h,t,r⟩ := l
  refine ⟨_,mem_image_of_mem f h,(w.same _ _ m _ h).mpr t,?_⟩
  have b := mul_le_mul_of_nonneg_right p.large (q.positive (mem_image_of_mem f m)).le
  apply b.trans
  rw [w.chord m,w.chord h]
  exact r

theorem crossing (p : Limits η M M₀) (w : Model T V F P f) (q : Coded P (F.image f) 6 η)
    (m : e ∈ F) (l : More V F a (Large T.D M₀) e) :
    transverse P (F.image f) η a := by
  obtain ⟨x,h,t,r⟩ := l
  refine q.crossing (mem_image_of_mem f h) (mem_image_of_mem f m)
    ((w.same _ _ h _ m).mpr t.symm) ?_
  have z := q.positive (mem_image_of_mem f m)
  rw [w.chord m] at z
  rw [w.chord m,w.chord h]
  exact (le_mul_of_one_le_left z.le p.ratio).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left r p.good.le))

end
end Voronoi.WideStars
