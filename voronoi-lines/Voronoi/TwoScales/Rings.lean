import Voronoi.SpatialTree.Rings
import Voronoi.ShortPairs.Test
import Voronoi.Chords.Plan

/-!
# A graph test when different edges use different spatial scales
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

def ratio (C R : ℝ) := 1000000*C*R

theorem ratio_big (h : 1 ≤ C) (r : 1 ≤ R) : 2 ≤ ratio C R := by
  unfold ratio
  linarith only [one_le_mul_of_one_le_of_one_le h r]

/-- At each step the length d is an upper bound for the chord. -/
structure Seen (S : Sample R3 χ) (O : R3) (c b C d : ℝ) (i : Finset S.label)
    (x y : S.label) : Prop where
  hit : S.Hit i x y
  chord : ShortPairs.length S i x y ≤ d
  ring : ∀ z, z = x ∨ z = y → SpatialTree.Ring O c b C d (S.Q i z)

def Small (S : Sample R3 χ) (O : R3) (d : ℝ) (i : Finset S.label) (x : S.label) :=
  100*dist (S.Q i x) O ≤ d

def head (e : Bool) (x y : S.label) := if e then x else y

theorem here (e : Bool) (x y : S.label) : head e x y = x ∨ head e x y = y := by
  cases e <;> simp [head]

namespace Seen

variable (p : Seen S O c B C d i x y)
include p

theorem pos : 0 < d := (ShortPairs.length_pos p.hit).trans_le p.chord

theorem fits : d ≤ C*B := (p.ring x (.inl rfl)).size

theorem low (h : Small S O d i (head e x y)) : c ≤ 4*d := by
  unfold Small at h
  linarith only [h,(p.ring _ (here e x y)).lo,p.pos]

theorem near (h : Small S O d i (head e x y)) (z) (l : z = x ∨ z = y) :
    dist (S.Q i z) O ≤ 2*d := by
  have v : dist (S.Q i z) (S.Q i (head e x y)) ≤ d := by
    rcases here e x y with q|q <;> rw [q] <;> rcases l with rfl|rfl
    · simpa only [dist_self] using p.pos.le
    · rw [dist_eq_norm]; exact p.chord
    · rw [dist_comm,dist_eq_norm]; exact p.chord
    simpa only [dist_self] using p.pos.le
  unfold Small at h
  linarith only [dist_triangle (S.Q i z) (S.Q i (head e x y)) O,v,h,p.pos]

theorem band (h : 1 ≤ C) (b : 0 ≤ B)
    (both : ∀ z, z = x ∨ z = y → ¬Small S O d i z) :
    LiftedSlice.Band (S.inUnits O one_pos) i x y (c/400) (4*C*B) := by
  intro z l
  rw [Set.mem_Icc,Sample.shift]
  have no := both z l
  unfold Small at no
  constructor
  · linarith only [no,(p.ring z l).lo,p.pos]
  linarith only [(p.ring z l).hi,p.fits,mul_le_mul_of_nonneg_right h b]

end Seen

structure Pinned (S : Sample R3 χ) (O : R3) (F : S.label → S.label → Prop)
    (L₀ : Finset S.label → S.label → S.label → ℝ) (W₀ : Chords.Table S n)
    (R : ℝ) (e : Bool) : Prop where
  hit : ∀ ⦃x y⦄, F x y → ∀ t, S.Hit (W₀ t x y) x y
  small : ∀ ⦃x y⦄, F x y → ∀ t, Small S O (L₀ (W₀ t x y) x y) (W₀ t x y) (head e x y)
  near : ∀ ⦃x y⦄, F x y → ∀ t z, z = x ∨ z = y → dist (S.Q (W₀ t x y) z) O ≤ 2*L₀ (W₀ t x y) x y
  grow : ∀ ⦃x y u v⦄, F x y → F u v → ∀ ⦃t s⦄, t < s →
    R*L₀ (W₀ t x y) x y ≤ L₀ (W₀ s u v) u v

end
end Voronoi.TwoScales
