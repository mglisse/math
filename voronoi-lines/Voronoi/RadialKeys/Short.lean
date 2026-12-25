import Voronoi.RadialKeys.Distances

/-!
# Short displacements lead to an increasing series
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

variable (key : Keys S w η B p) (g : 1 ≤ G) (s : 1000*B*G ≤ K)
    (r : Gaps S.M p T V E L K)
include key g s r

theorem short (u : ∀ e ∈ E, ∀ i, 1000*G*w (T.C e) ≤ T.rad p e i)
    (v : ∀ e ∈ E, ∀ i, ¬ Far w p T e i) :
    Series (table S T) V E L w (anchor p T) G := by
  have a (e) (m : e ∈ E) (i) : T.rad p e i ≤ 100*w (T.X i e) :=
    le_of_not_ge (v _ m i)
  have pg := zero_le_one.trans g
  refine ⟨seen r.toMarked,key.high,?_,?_,?_,?_⟩
  · intro e l i x m
    have d := key.near _ (r.mem l) _ m
    rw [dist_eq_norm] at d
    change G*‖S.Q (T.C e) x-(p (T.C e)).1‖ ≤ w (T.X i e)
    linarith only [mul_le_mul_of_nonneg_left d pg,u _ l i,a _ l i,r.pos _ l i]
  · intro e l i x m
    simp only [table]
    linarith only [upper key r l i m,a _ l i,r.pos _ l i]
  · intro b e l z m eq i
    simp only [table]
    linarith only [anchors key g s r l m eq i,a _ l i,r.pos _ l i]
  intro b e l z m eq i j lt
  simp only [table]
  linarith only [prior key g s r l m eq lt,a _ m j,r.pos _ m j]

end
end Voronoi.RadialKeys
