import Voronoi.Tilted.Change

/-!
# Four comparisons at a shared pair
-/

namespace Voronoi.Tilted

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open ShortPairs Powers
variable {b : Finset S.label → ℕ}

abbrev Kind := Bool × Bool

def kind (S : Sample R3 χ) (ρ : ℝ) (i : Finset S.label) (x y : S.label) : Kind :=
  if ShortAt S i x y then (false,false)
  else if Low S ρ i then (true,decide (End S i x))
  else (false,true)

theorem indices (g : 1 ≤ ceiling n*A) (d : 1 ≤ ceiling n*B)
    (w : ceiling m*A*B ≤ 10^50) : m ≤ n+21 := by
  have v := one_le_mul_of_one_le_of_one_le g d
  apply inc.le_iff_le.mp
  calc
    _ ≤ 10^50*ceiling (n+1) := by
      rw [twice]
      linarith only [mul_le_mul_of_nonneg_left v (Powers.pos m).le,
        mul_le_mul_of_nonneg_right w (sq_nonneg (ceiling n))]
    _ = 10^25*(10^25*ceiling (n+1)) := by ring
    _ ≤ 10^25*ceiling (n+1+10) :=
      mul_le_mul_of_nonneg_left (Powers.large _).le (by norm_num)
    _ ≤ ceiling (n+21) := (Powers.large _).le

namespace Located
variable (p : Data S a t) (r : Range S a m b)
variable (l : Located S t O ρ i) (q : Located S t O ρ j)
include p r l q

theorem small_cell (h : Low S ρ i) (e : S.Hit i x y) (f : S.Hit j x y)
    (g : S.d i ≤ 2*length S i x y) (d : S.d j ≤ 2*length S j x y)
    (u : End S i x) (v : End S j x) :
    b j ≤ b i+m+21 := by
  obtain ⟨z,k,w⟩ := u
  have gap := r.gap k w
  rw [p.slope k] at gap
  apply indices gap (r.lower l.mem)
  linarith only [mul_le_mul_of_nonneg_left (l.fine p q h e f g d k w v)
    (Powers.pos (b j)).le,r.upper q.mem]

theorem meeting (e : S.Hit i x y) (f : S.Hit j x y)
    (same : kind S ρ i x y = kind S ρ j x y) :
    b j ≤ b i+m+21 := by
  by_cases w : ShortAt S i x y
  · apply indices (B:=1) (r.gap e w) (by simpa using one_le_ceiling (b i+m))
    linarith only [r.upper q.mem,
      mul_le_mul_of_nonneg_left (both p.toMeasurements f.mem f.left f.right)
        (Powers.pos (b j)).le]
  have g : S.d i ≤ 2*length S i x y := le_of_not_gt w
  by_cases h : Low S ρ j
  case neg =>
    apply indices (r.lower l.mem) (r.lower l.mem)
    rw [mul_assoc,← sq]
    exact l.coarse p q r e f g h
  unfold kind at same
  rw [if_neg w,if_pos h] at same
  split at same
  next v =>
    split at same
    · simp at same
    next k =>
      have d : S.d j ≤ 2*length S j x y := le_of_not_gt k
      by_cases a₀ : End S i x
      · have a₁ : End S j x := by simpa [a₀] using same
        exact l.small_cell p r q v e f g d a₀ a₁
      have a₁ : ¬End S j x := by simpa [a₀] using same
      rw [length_comm] at d g
      exact l.small_cell p r q v e.symm f.symm g d ((ends p e).resolve_left a₀)
        ((ends p f).resolve_left a₁)
  split at same <;> simp at same

end Located

end
end Voronoi.Tilted
