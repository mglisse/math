import Voronoi.TurnStars.Poles

/-!
# An error scale valid for all the initial pairs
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

def error (T : Table S Z n) (δ : ℝ) (e : Z) (i j : Fin n) :=
  radius T i e * (δ*change T e i j)

namespace Run

variable (p : Run T V E L w s g G δ)
include p

theorem error_pos (h : Sizes g G K A δ) (m : e ∈ E)
    (r : Ranges s V E e K l k' f) (i) : 0 < error T δ e (f i) l :=
  mul_pos (p.rad m _) (mul_pos h.pos (p.positive m r i))

theorem bound (h : Sizes g G K A δ) (m : e ∈ E)
    (u : z ∈ E) (eq : V a e = V a z)
    (r : Ranges s V E e K l k' f) (i) (j : Fin n) (o : Bool) :
    dist (contact T j e false) (T.Q z o) ≤ error T δ e (f i) l := by
  by_cases b : l < f i → radius T l e ≤ 2*radius T (f i) e
  · obtain ⟨k,y⟩ := p.usable h m r i b
    exact le_of_mul_le_mul_left ((p.near _ _ m _ u eq j k o).trans y)
      (by linarith only [h.high] : 0 < G)
  obtain ⟨lt,ng⟩ := Classical.not_imp.mp b
  have v := (p.clear _ m _ _ lt).resolve_left ng a z u eq j o
  rw [norm_sub_rev] at v
  exact v

theorem own (h : Sizes g G K A δ) (m : e ∈ E)
    (r : Ranges s V E e K l k' f) (i) :
    dist (contact T (f i) e false) (contact T l e false) ≤ 3*error T δ e (f i) l := by
  have t := (dist_triangle_right _ _ _).trans (add_le_add
    (p.bound h m m (a:=false) rfl r i (f i) false) (p.bound h m m (a:=false) rfl r i l false))
  linarith only [t,p.error_pos h m r i]

theorem inward (h : Sizes g G K A δ) (m : e ∈ E)
    (u : z ∈ E) (eq : V a e = V a z)
    (r : Ranges s V E e K l k' f) (i) :
    dist (contact T (f i) e false) (shift T z) ≤ 3*error T δ e (f i) l := by
  let P := contact T (f i) e false
  have a : dist (shift T z) (T.Q z false) = dist (T.Q z false) (T.Q z true) :=
    ShiftAngles.shift_dist (p.core _ u)
  have left := p.bound h m u eq r i (f i) false
  have right := p.bound h m u eq r i (f i) true
  apply (dist_triangle_right P (shift T z) (T.Q z false)).trans
  rw [a]
  unfold P
  linarith only [left,right,dist_triangle_left (T.Q z false) (T.Q z true) (contact T (f i) e false)]

end Run

end
end Voronoi.TurnStars
