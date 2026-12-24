import Voronoi.Recursive.Finite

/-!
# A bounded number of rank thresholds
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {u j₀ : ℕ}

open Agreement

open Repetition (bits bits_large)

/-- One logarithmic step. A tag at or above this rank is sufficiently
rare to pay for a full list of u entries raised to power k. -/
def lower (k u : ℕ) := bits u * k

theorem sufficient (k u : ℕ) : u^k ≤ 2^lower k u := by
  rw [lower,pow_mul]
  exact Nat.pow_le_pow_left (bits_large u).le k

def cuts (k : ℕ) : ℕ → ℕ → Finset ℕ
  | 0, u => {u}
  | r+1, u => insert u (cuts k r (lower k u))

def ceiling (k : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, u, _ => u
  | r+1, u, i => if lower k u ≤ i then u else ceiling k r (lower k u) i

def bill (k : ℕ) : ℕ → ℕ → ℕ
  | 0, u => u^k
  | r+1, u => bill k r (lower k u) + 1

theorem few (k r u : ℕ) : (cuts k r u).card ≤ r+1 := by
  induction r generalizing u with
  | zero => simp [cuts]
  | succ r ih =>
    rw [cuts]
    exact (card_insert_le ..).trans (Nat.add_le_add_right (ih _) 1)

theorem listed (k r u i : ℕ) : ceiling k r u i ∈ cuts k r u := by
  induction r generalizing u with
  | zero => simp [cuts,ceiling]
  | succ r ih =>
    rw [cuts,ceiling]
    split
    · exact mem_insert_self ..
    · exact mem_insert_of_mem (ih _)

theorem bill_bound (k r : ℕ) : Bound r (bill k r) := by
  induction r with
  | zero => exact Bound.var.pow k
  | succ r ih =>
    have p : Bound 1 (lower k) := Bound.var.log.mul (Bound.const k)
    simpa only [Nat.add_comm 1] using (ih.comp p).add (Bound.const 1)

variable [Fintype α] [Fintype ι] [Nonempty ι]

def reduced (g : Grid p) (P : α → Finset ι) (f : ℕ → ℕ) (c : Tag α ι) :=
  g.light P (f (tier c.2)) c

theorem reduced_valid (g : Grid p) (P : α → Finset ι) (f : ℕ → ℕ) :
    Valid (reduced g P f) g.levels := fun c => g.light_valid P _ c

omit [LinearOrder ι] [Nonempty ι] in
theorem all_ranks (size : Fintype.card ι ≤ 2^h) (s : Finset ι) : tier s < h+1 := by
  have x := Nat.log_mono_right (b := 2) ((card_le_univ s).trans size)
  rw [Nat.log_pow (by decide : 1 < 2)] at x
  exact Nat.lt_succ_of_le x

end
end Voronoi.Recursive
