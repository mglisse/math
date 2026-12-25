import Voronoi.PoleRows.Radius

/-!
# The local offsets are bounded and the chosen marks are high
-/

namespace Voronoi.PoleRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys Travel TurnKeys KeyNet PoleShift GraphCopies
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q B : R3} {σ : Bool → Bool}
variable {p : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}
variable {γ ξ : ℝ}

variable (d₀ : Region S M p) (s : Setup d M γ ξ R K b) (w : Gaps S.M p T V E L K)
include d₀ w

theorem size (m : y ∈ E) (low : Narrow S M p T y j) :
    ‖center S p T y j‖ + 1 ≤ bound M := by
  have a := w.next m j
  have l : (T.l y).1 ∈ T.X j y := ((seen w.toMarked).outer _ m j).left
  have q := S.positive_r _ a
  have v := turn a (d₀.net.near _ a _ l)
  have f : S.r (T.X j y)*dist (p (T.X j y)) (p (T.C y)) ≤ 2*M := turn a low
  have h := mul_le_mul_of_nonneg_left
    (dist_triangle (normal S (T.X j y) (T.l y).1) (p (T.X j y)) (p (T.C y))) q.le
  let X := S.Q (T.X j y) (T.l y).1
  have c := norm_le_norm_sub_add (center S p T y j) X
  rw [← dist_eq_norm,center,error a] at c
  unfold center bound
  linarith only [c,v,h,f,d₀.box _ a _ l,d₀.positive]

include s in
theorem high (steps : Walk V E x 4 y) (gap : 4 < j.val)
    (low : Narrow S M p T y j) : PoleShift.Close S (T.X j y) (anchor S T x) (bound M) := by
  have m := w.next steps.last j
  have u := d₀.big
  refine ⟨unit w steps.root,m,by linarith only [u],
    by linarith only [u,d₀.tall _ m],d₀.diam _ m,fun l a => ?_,?_⟩
  · linarith only [d₀.box _ m _ a,u]
  have v := pole d₀ s w steps gap low
  rw [← PoleShift.change m,dist_comm,dist_eq_norm] at v
  have e := size d₀ w steps.last low
  unfold center at e
  linarith only [s.tiny,e,v,norm_le_norm_sub_add
    (offset S (T.X j y) (anchor S T x)) (offset S (T.X j y) (p (T.C y)))]

end
end Voronoi.PoleRows
