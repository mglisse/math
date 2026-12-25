import Voronoi.TurnStars.Scale

/-!
# The pole controls the projection to the second line
-/

namespace Voronoi.TurnStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps StarAnnuli
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {s : Fin n → Z → ℝ}
variable {g : ℝ} {f : Fin b → Fin n} {k' : Fin n}

theorem station_bound (p : S.Hit I r r') (X : R3) :
    dist (S.Q I r') ((S.L r').foot X) ≤ dist (S.Q I r) ((S.L r').foot X) +
      S.r I*|inner ℝ (S.L r').u (normal S I r)| := by
  let v := S.L r'
  have e : dist (v.foot (S.X I)) (v.foot X) =
      |inner ℝ v.u (S.X I-v.foot X)| := by
    change dist (v.atStation (v.station (S.X I))) (v.atStation (v.station X)) =
      |inner ℝ v.u (S.X I-v.atStation (v.station X))|
    rw [inner_sub_right,show inner ℝ v.u (v.atStation (v.station X)) = v.station X from
      v.station_at _,dist_eq_norm,Site.atStation,Site.atStation,
      add_sub_add_left_eq_sub,← sub_smul,norm_smul,v.unit,mul_one,Real.norm_eq_abs]
    rfl
  change dist (v.foot (S.X I)) (v.foot X) ≤ _
  rw [e,center p.mem r,add_sub_right_comm,inner_add_right,real_inner_smul_right]
  apply le_trans (abs_add_le ..)
  rw [abs_mul,abs_of_pos (S.positive_r _ p.mem),dist_eq_norm]
  have z := abs_real_inner_le_norm v.u (S.Q I r-v.foot X)
  rw [v.unit,one_mul] at z
  exact add_le_add z le_rfl

namespace Run

variable (p : Run T V E L w s g G δ)
include p

theorem dot (h : Sizes g G K A δ) (m : e ∈ E)
    (r : Ranges s V E e K l k' f) (i) :
    |inner ℝ (S.L (T.l e).2).u (normalAt T (f i) e)| ≤ 2*(δ*change T e (f i) l) := by
  have a := p.outer _ m l
  let x := (T.l e).1
  let y := (T.l e).2
  have q : ‖normalAt T l e-normal S (T.X l e) y‖ ≤ δ*change T e (f i) l := by
    apply le_of_mul_le_mul_left _ (p.rad m l)
    change S.r (T.X l e)*‖normal S (T.X l e) x-normal S (T.X l e) y‖ ≤ _
    rw [Breadth.same_station a.mem,← dist_eq_norm]
    exact ((S.s.mark _ a.mem).spread _ a.right _ a.left).trans
      ((p.high _ a.mem).trans (p.pole_width h m r i))
  have b := abs_real_inner_le_norm (S.L y).u (normalAt T l e-normal S (T.X l e) y)
  rw [inner_sub_right,normal_orth,sub_zero,(S.L y).unit,one_mul] at b
  have v := (abs_real_inner_le_norm ((S.L y).u-(S.L x).u)
    (normalAt T (f i) e-normalAt T l e)).trans
      (mul_le_mul_of_nonneg_right (p.align _ m) (norm_nonneg _))
  have ort (i) : inner ℝ (S.L x).u (normalAt T i e) = 0 := normal_orth ..
  rw [inner_sub_left,inner_sub_right,inner_sub_right,ort,ort,sub_zero,sub_zero] at v
  have u := abs_sub_abs_le_abs_sub (inner ℝ (S.L y).u (normalAt T (f i) e))
    (inner ℝ (S.L y).u (normalAt T l e))
  change |inner ℝ (S.L y).u (normalAt T (f i) e)| ≤ _
  unfold change at *
  linarith only [v,u,b.trans q]

theorem chord (h : Sizes g G K A δ) (m : e ∈ E)
    (r : Ranges s V E e K l k' f) (i) :
    dist (contact T (f i) e true) (contact T (f i) e false) ≤ 4*error T δ e (f i) l := by
  have n := station_bound (p.outer _ m (f i)) (S.X (T.C e))
  change dist (contact T (f i) e true) (T.Q e true) ≤
    dist (contact T (f i) e false) (T.Q e true) +
    radius T (f i) e * |inner ℝ (S.L (T.l e).2).u (normalAt T (f i) e)| at n
  have v := p.bound h m m (a:=false) rfl r i (f i) true
  apply (dist_triangle_right _ _ (T.Q e true)).trans
  unfold error at *
  linarith only [v,n,mul_le_mul_of_nonneg_left (p.dot h m r i) (p.rad m (f i)).le]

end Run

end
end Voronoi.TurnStars
