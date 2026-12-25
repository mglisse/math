import Voronoi.TurnStars.Data

/-!
# Angular distances in the selected order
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

def change (T : Table S Z n) (e : Z) (i j : Fin n) :=
  ‖normalAt T i e-normalAt T j e‖

namespace Run

variable (p : Run T V E L w s g G δ)
include p

theorem read (m : e ∈ E) (i j) :
    g*change T e i j ≤ gap s e i j ∧ gap s e i j ≤ change T e i j := by
  unfold change gap
  rw [Real.dist_eq]
  rcases lt_trichotomy i j with l|rfl|l
  · have a := p.step false _ m _ m rfl _ _ l
    rw [abs_of_pos (sub_pos.mpr (p.falling false _ m _ m rfl _ _ l))]
    exact ⟨a.lo,a.hi⟩
  · simp
  have a := p.step false _ m _ m rfl _ _ l
  rw [abs_sub_comm,norm_sub_rev,abs_of_pos (sub_pos.mpr (p.falling false _ m _ m rfl _ _ l))]
  exact ⟨a.lo,a.hi⟩

theorem positive (m : e ∈ E) (r : Ranges s V E e K l k' f) (i) :
    0 < change T e (f i) l := (r.pos i).trans_le (p.read m _ _).2

theorem later (h : Sizes g G K A δ) (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (r : Ranges s V E e K l k' f) {i j} (lt : i < j) :
    A*change T e (f i) l ≤ change T z (f j) l := by
  refine (mul_le_mul_of_nonneg_right h.low (p.positive m r i).le).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (p.read m _ _).1 (zero_le_one.trans h.large)).trans
    ((r.later z (member u eq) i j lt).trans (p.read u _ _).2)

theorem spread (h : Sizes g G K A δ) (m : e ∈ E) (u : z ∈ E) (eq : V a e = V a z)
    (r : Ranges s V E e K l k' f) (i) :
    K*g*‖normalAt T l z-normalAt T k' e‖ ≤ change T e (f i) l := by
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left
    (p.step a z u e m eq.symm _ _ r.diff).lo (zero_le_one.trans h.large)).trans
    ((r.small z (member u eq) i).trans (p.read m _ _).2)

end Run

end
end Voronoi.TurnStars
