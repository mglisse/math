import Voronoi.RadialKeys.Round

/-!
# What the position records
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

structure Keys (S : Sample R3 (some d)) (w : Finset S.label → ℝ)
    (η B : ℝ) (p : Finset S.label → R3 × ℝ) : Prop where
  large : 1 ≤ B
  high : ∀ i ∈ S.M, S.d i ≤ w i
  near : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) (p i).1 ≤ 2*w i
  height : ∀ i ∈ S.M, dist (p i).2 0 ≤ 2*w i
  gap : ∀ i ∈ S.M, ∀ j ∈ S.M, 0 < dist (p i) (p j) → w i ≤ B*dist (p i) (p j)
  same : ∀ i ∈ S.M, ∀ j ∈ S.M, p i = p j → w i ≤ 2*w j
  witness : ∀ i ∈ S.M, ∀ j ∈ S.M, p i = p j →
    ∃ x ∈ i, ∃ y ∈ j, ‖S.Q j y-S.Q i x‖ ≤ η*w i

theorem height_bound {x y : ℝ} (p : 0 < x) (q : dist x y ≤ η*x/1000) (b : η ≤ 1) :
    dist y 0 ≤ 2*x := by
  have z := dist_triangle_left y 0 x
  rw [Real.dist_0_eq_abs x,abs_of_pos p] at z
  linarith only [z,q,mul_le_of_le_one_left p.le b,p]

theorem keys (h : ∀ i ∈ S.M, S.d i ≤ w i) (a : 0 < η) (b : η ≤ 1) :
    ∃ p, Keys S w η (4000/η) p := by
  obtain ⟨f,u⟩ := S.choose_role 0
  have hp (i) (m : i ∈ S.M) := (S.positive_d _ m).trans_le (h _ m)
  obtain ⟨p,r⟩ := round f hp a b
  have v (i) (m : i ∈ S.M) : dist (S.Q i (f i)) (p i).1 ≤ η*w i/1000 :=
    (first (position S f w i) (p i)).trans (r.near _ m)
  have s (i) (m : i ∈ S.M) (j) (l : j ∈ S.M) (e : p i = p j) : w i ≤ 2*w j := by
    refine le_of_mul_le_mul_left ?_ a
    linarith only [r.same _ m _ l e]
  refine ⟨p,(le_div_iff₀ a).mpr (by linarith only [b]),h,?_,?_,?_,s,?_⟩
  · intro i m x l
    have d := (S.s.mark _ m).spread _ l _ (u _ m).1
    refine (dist_triangle _ (S.Q i (f i)) _).trans ?_
    change dist (S.Q i x) (S.Q i (f i)) ≤ S.d i at d
    linarith only [d,h _ m,v _ m,mul_le_of_le_one_left (hp _ m).le b,hp _ m]
  · intro i m
    have j : dist (w i) (p i).2 ≤ η*w i/1000 := (second (position S f w i) (p i)).trans (r.near _ m)
    exact height_bound (hp _ m) j b
  · intro i m j l g
    rw [div_mul_eq_mul_div,le_div_iff₀' a]
    exact r.gap _ m _ l g
  intro i m j l e
  refine ⟨f i,(u _ m).1,f j,(u _ l).1,?_⟩
  have z := dist_triangle_right (S.Q j (f j)) (S.Q i (f i)) (p j).1
  have y := v i m
  rw [e] at y
  rw [← dist_eq_norm]
  linarith only [z,v _ l,y,mul_le_mul_of_nonneg_left (s _ l _ m e.symm) a.le,mul_pos a (hp _ m)]

end
end Voronoi.RadialKeys
