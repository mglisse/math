import Voronoi.WalkBands.Inflate

/-!
# Following chart centers along a short walk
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

theorem walk_centers (w : Model T V F P f) (p : Narrow P (F.image f) 6 η B)
    (t : Walk V F x k y) :
    B.D * ‖S.Y B (P.base (f y))-S.Y B (P.base (f x))‖ ≤ k * (40 * P.A.core) := by
  induction t with
  | start m => simp
  | @next n y z a t e h ih =>
    have v := p.close_centers (mem_image_of_mem f t.last) (mem_image_of_mem f h)
      ((w.same _ _ t.last _ h).mpr e)
    have z₀ := mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub
      (S.Y B (P.base (f z))) (S.Y B (P.base (f y))) (S.Y B (P.base (f x)))) B.pos.le
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [v,z₀,ih]

theorem centers (w : Model T V F P f) (p : Narrow P (F.image f) 6 η B) (m : Small V F)
    (x) (h' : x ∈ F.image f) (y) (g' : y ∈ F.image f) :
    ‖S.Y B ((inflate P).base y)-S.Y B ((inflate P).base x)‖ ≤ 40*(inflate P).A.core/B.D := by
  obtain ⟨x,h,rfl⟩ := mem_image.mp h'
  obtain ⟨y,g,rfl⟩ := mem_image.mp g'
  rw [le_div_iff₀ B.pos,mul_comm]
  change B.D * ‖S.Y B (P.base (f y))-S.Y B (P.base (f x))‖ ≤ 40*(4*P.A.core)
  have l := walk_centers w p (m.near _ h _ g)
  norm_num only [Nat.cast_ofNat] at l
  linarith only [l]

end
end Voronoi.WalkBands
