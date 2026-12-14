import Voronoi.Exponent.PairHits
import Mathlib.Combinatorics.Pigeonhole

/-!
# Coding the two station signs in the lifted test

At each step retain both signs in the code of an edge. A long common
subsequence then has a fixed sign on each of the two roles. At a proposed
model all other roles can be omitted from the component and drawing tests.
-/

namespace Voronoi.Exponent.LiftedSlice

open Finset Nearest Count
open scoped Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E} {q N b : ℕ} {a z : Fin b → ℝ}
variable {c d : Fin (S.k+2)} {x y : S.label} {T : Finset (Fin b)}
variable {r : Fin b → Bool × Bool} {v : Bool × Bool}
variable {F : S.label → S.label → Prop}

/-- Four sign choices. For each, the last occurrences cost at most N - 1
steps per ordered pair, plus the single common last step. -/
def length (q N : ℕ) := 4*((9*q+6)*(9*q+6)*(N-1)+1)+1
def cost (b : ℕ) := 16*4^b

variable {χ : Option ℕ}

def Band (S : Sample E χ) (i : Finset S.label) (x y : S.label) (a z : ℝ) :=
  ∀ k, k = x ∨ k = y → ‖S.Q i k‖ ∈ Set.Icc a z

def Moves (S : Sample E χ) (a z : Fin b → ℝ) (x y : S.label) :=
  ∀ t, ∃ i, S.Hit i x y ∧ Band S i x y (a t) (z t)

def Signed (S : Sample E χ) (a z : Fin b → ℝ) (c d : Fin (S.k+2))
    (r : Fin b → Bool × Bool) (x y : S.label) :=
  S.color x = c ∧ S.color y = d ∧
  ∀ t, ∃ i, S.Hit i x y ∧ Band S i x y (a t) (z t) ∧
    side (r t).1 ((S.L x).station (S.X i)) ∧ side (r t).2 ((S.L y).station (S.X i))

theorem move_signs {S : Sample E χ} {x y : S.label} (s : Moves S a z x y) :
    ∃ r, Signed S a z (S.color x) (S.color y) r x y := by
  choose i m h using s
  choose ε e using fun t => side_exists ((S.L x).station (S.X (i t)))
  choose δ g using fun t => side_exists ((S.L y).station (S.X (i t)))
  exact ⟨fun t => (ε t,δ t),rfl,rfl,fun t => ⟨i t,m t,h t,e t,g t⟩⟩

def signs (S : Sample E χ) (c : Fin (S.k+2)) (v : Bool × Bool) (x : S.label) :=
  if S.color x = c then v.1 else v.2

theorem Signed.win {V : Finset S.label} (g : Signed S a z c d r x y)
    (ne : c ≠ d) (roles : ∀ i ∈ V, S.color i = c ∨ S.color i = d)
    (hx : x ∈ V) (hy : y ∈ V) (t : Fin b) (match' : r t = v) (low : 0 ≤ a t) :
    ∃ X, Win S.L V (signs S c v) x y X ∧ ∀ k, k = x ∨ k = y →
      ‖(S.L k).foot X‖^2 ∈ Set.Icc (a t ^ 2) (z t ^ 2) := by
  obtain ⟨i,m,h,e,f⟩ := g.2.2 t
  rw [match'] at e f
  refine ⟨S.X i,⟨hx,hy,m.ne,m.tie,?_,?_,?_⟩,?_⟩
  · intro j hj l p
    have rj := roles j hj
    rw [← g.1,← g.2.1] at rj
    exact m.strict rj l p
  · rwa [signs,if_pos g.1]
  · rwa [signs,if_neg (show S.color y ≠ c by rw [g.2.1]; exact ne.symm)]
  · intro k hk
    exact ⟨pow_le_pow_left₀ low (h k hk).1 _,pow_le_pow_left₀ (norm_nonneg _) (h k hk).2 _⟩

theorem signed_steps {V : Finset S.label} (ne : c ≠ d)
    (roles : ∀ i ∈ V, S.color i = c ∨ S.color i = d)
    (pos : ∀ t, 0 ≤ a t) (gaps : ∀ ⦃t u⦄, t < u → z t < a u) (up : ∀ t, a t ≤ z t)
    (same : ∀ t ∈ T, r t = v) :
    ∃ W, Steps (either (Signed S a z c d r)) S.L V (signs S c v) T
      (fun t => a t^2) (fun t => z t^2) W := by
  have pick (t) (ht : t ∈ T) (x) (hx : x ∈ V) (y) (hy : y ∈ V)
      (g : either (Signed S a z c d r) x y) :
      ∃ X, Win S.L V (signs S c v) x y X ∧ ∀ k, k = x ∨ k = y →
        ‖(S.L k).foot X‖^2 ∈ Set.Icc (a t ^ 2) (z t ^ 2) := by
    rcases g with g|g
    · exact g.win ne roles hx hy t (same t ht) (pos t)
    · obtain ⟨X,w,bound⟩ := g.win ne roles hy hx t (same t ht) (pos t)
      exact ⟨X,w.symm,fun k h => bound k h.symm⟩
  choose! W w l using pick
  refine ⟨W,⟨?_,fun i hi j hj g t ht => w t ht i hi j hj g,
    fun i hi j hj g t ht => l t ht i hi j hj g⟩⟩
  intro t _ u _ lt
  exact pow_lt_pow_left₀ (gaps lt) ((pos t).trans (up t)) (by decide)

theorem signed_sparse (f : Frame E) (components : Uniform E q N) (ne : c ≠ d)
    (many : length q N ≤ b) (pos : ∀ t, 0 ≤ a t) (up : ∀ t, a t ≤ z t)
    (gaps : ∀ ⦃t u⦄, t < u → z t < a u)
    (r : Fin b → Bool × Bool) :
    Sparse univ (Signed S a z c d r) q 1 := by
  have distinct (x) : ¬ Signed S a z c d r x x := fun g => ne (g.1.symm.trans g.2.1)
  refine Sparse.base distinct (Plane.GraphImage.excluded (either_simple distinct) ?_)
  intro V _ small
  let W := V.filter fun i => S.color i = c ∨ S.color i = d
  have sub : W.card ≤ 9*q+6 := (card_filter_le _ _).trans small
  have size : Fintype.card (Bool × Bool) *
      ((9*q+6)*(9*q+6)*(N-1)+1) < Fintype.card (Fin b) := by
    rw [Fintype.card_fin,show Fintype.card (Bool × Bool) = 4 by decide]
    exact many
  obtain ⟨v,hv⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card r size
  let T := univ.filter fun t => r t = v
  obtain ⟨_,p⟩ := signed_steps (S:=S) ne (V:=W) (fun _ h => (mem_filter.mp h).2)
    pos gaps up (r:=r) (v:=v) (T:=T) (fun _ ht => (mem_filter.mp ht).2)
  have card : W.card*W.card*(N-1)+1 < T.card :=
    lt_of_le_of_lt
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul sub sub)) 1) hv
  obtain ⟨draw⟩ := p.plane f S.skew (components.2 S.L S.skew W sub _) card
  apply draw.extend
  intro i hi j hj g
  rcases g with g|g
  · exact ⟨mem_filter.mpr ⟨hi,.inl g.1⟩,mem_filter.mpr ⟨hj,.inr g.2.1⟩⟩
  · exact ⟨mem_filter.mpr ⟨hi,.inr g.2.1⟩,mem_filter.mpr ⟨hj,.inl g.1⟩⟩

theorem covers_moves (f : Frame E) (components : Uniform E q N)
    (many : length q N ≤ b) (pos : ∀ t, 0 ≤ a t) (up : ∀ t, a t ≤ z t)
    (gaps : ∀ ⦃t u⦄, t < u → z t < a u)
    (w : ∀ ⦃x y⦄, F x y → Moves S a z x y) :
    Sparse univ F q (cost b) := by
  have pb : 0 < b := (Nat.succ_pos _).trans_le many
  have diff ⦃x y⦄ (g : F x y) : S.color x ≠ S.color y := by
    obtain ⟨_,e,_⟩ := w g ⟨0,pb⟩
    exact e.ne_color
  refine Sample.by_roles diff ?_
  intro c d ne
  have card : Fintype.card (Fin b → Bool × Bool) ≤ 4^b := by
    simp
  have cover (x y) (g : S.RolesAt c d F x y) : ∃ r, Signed S a z c d r x y := by
    rw [← g.1,← g.2.1]
    exact move_signs (w g.2.2)
  simpa only [mul_one] using Sparse.finite (Signed S a z c d) card cover
    (signed_sparse f components ne many pos up gaps)

/-- Interface used by the geometric reductions. The two arguments
of cost are the number of ordered bands and the binary depth of the sample.
The test can be applied to arbitrary subsets of the indicated pairs. -/
structure MovingTest (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (q : ℕ) (rate : ℝ := 1)
    (χ : Option ℕ := none) where
  need : ℕ
  price : ℕ → ℕ → ℕ
  cover : ∀ {S : Sample E χ} {F : S.label → S.label → Prop} {b : ℕ} {a z : Fin b → ℝ},
    need ≤ b → (∀ t, 0 ≤ a t) → (∀ t, a t ≤ z t) →
    (∀ ⦃t u⦄, t < u → rate*z t < a u) → (∀ ⦃x y⦄, F x y → Moves S a z x y) →
    Sparse univ F q (price b (Budget.levels S.n))

/-- The component test has constant cost for fixed q and number of bands. -/
def moving (f : Frame E) (components : Uniform E q N) : MovingTest E q :=
  ⟨length q N,fun b _ => cost b,fun {_ _ _ _ _} many pos up gaps =>
    covers_moves f components many pos up (fun _ _ lt => (one_mul _).symm.trans_lt (gaps lt))⟩

end Voronoi.Exponent.LiftedSlice
