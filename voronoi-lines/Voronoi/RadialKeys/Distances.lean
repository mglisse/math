import Voronoi.RadialKeys.Bounds

/-!
# Detecting a large spatial displacement
-/

namespace Voronoi.RadialKeys

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

def Far (w : Finset S.label → ℝ) (p : Finset S.label → R3 × ℝ)
    (T : Rows S.label Z n) (e : Z) (i : Fin n) :=
  100*w (T.X i e) ≤ T.rad p e i

variable (key : Keys S w η B p) (g : 1 ≤ G) (s : 1000*B*G ≤ K)
    (r : Gaps S.M p T V E L K)
include key g s r

omit g s in
theorem upper (l : e ∈ E) (i : Fin n) (m : l' ∈ T.X i e) :
    ‖S.Q (T.X i e) l'-anchor p T e‖ ≤ 2*w (T.X i e) + T.rad p e i := by
  rw [← dist_eq_norm]
  exact (dist_triangle _ (p (T.X i e)).1 _).trans
    (add_le_add (key.near _ (r.next l i) _ m) (first (p (T.X i e)) (p (T.C e))))

theorem lower (l : e ∈ E) (hi : 0 < i.val) (v : Far w p T e i) (m : l' ∈ T.X i e) :
    T.rad p e i ≤ 2*‖S.Q (T.X i e) l'-anchor p T e‖ := by
  have a := initial key g s r l hi
  have pc := (S.positive_d _ (r.mem l)).trans_le (key.high _ (r.mem l))
  have b := mul_le_mul_of_nonneg_right g pc.le
  have c := r.pos _ l i
  have d := r.next l i
  unfold Far at v
  rw [← dist_eq_norm]
  have z : T.rad p e i ≤ max (dist (p (T.X i e)).1 (anchor p T e))
      (dist (p (T.X i e)).2 (p (T.C e)).2) := by
    rw [Rows.rad,Prod.dist_eq]
    exact le_rfl
  rcases le_max_iff.mp z with j|j
  · have u := dist_triangle_left (p (T.X i e)).1 (anchor p T e) (S.Q (T.X i e) l')
    linarith only [c,v,j,u,key.near _ d _ m]
  have h := dist_triangle_right (p (T.X i e)).2 (p (T.C e)).2 0
  linarith only [v,a,b,c,j,h,key.height _ d,key.height _ (r.mem l)]

end
end Voronoi.RadialKeys
