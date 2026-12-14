import Voronoi.Repetition.Bills

/-!
# Short lists from halving the event count
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

/-- The threshold at which we can afford all possible cuts. -/
def threshold (b h : ℕ) := 2^(bits h*b)

theorem threshold_pos (b h : ℕ) : 0 < threshold b h := by unfold threshold; positivity

theorem threshold_covers (b h : ℕ) : h^b ≤ threshold b h := by
  rw [threshold,pow_mul]
  exact Nat.pow_le_pow_left (bits_large _).le _

/-- Count at most 2B events initially. In the absence of a B-fold
branching, at least one of the two steps halves this truncated count. -/
def load (T U : Finset ι) (B : ℕ) (v : List Bool) := min (pop T U v) (B*2)

def Light (T U : Finset ι) (B : ℕ) (v : List Bool) (a : Bool) :=
  load T U B (a :: v) * 2 ≤ load T U B v

theorem one_light (g : ¬Fork T U B v) : ∃ a : Bool, Light T U B v a := by
  rw [fork_iff] at g
  have x := pop_add T U v
  by_cases a : pop T U (false :: v) ≤ pop T U (true :: v)
  · exact ⟨false,by unfold Light load; omega⟩
  · exact ⟨true,by unfold Light load; omega⟩

/-- The steps where this particular path takes a light child. -/
def lights (T U : Finset ι) (B : ℕ) : List Bool → Finset ℕ
  | [] => ∅
  | a :: v => if Light T U B v a then insert v.length (lights T U B v) else lights T U B v

theorem lights_sub (T U : Finset ι) (B : ℕ) (v : List Bool) (a : Bool) :
    lights T U B v ⊆ lights T U B (a :: v) := by
  rw [lights]
  split
  · exact subset_insert ..
  · exact Subset.rfl

theorem lights_next (p : Light T U B v a) : v.length ∈ lights T U B (a :: v) := by
  rw [lights,if_pos p]
  exact mem_insert_self ..

theorem light_bound (T U : Finset ι) (B : ℕ) (v : List Bool) :
    load T U B v * 2^(lights T U B v).card ≤ B*2 := by
  induction v with
  | nil => simp [load,lights]
  | cons a v ih =>
    rw [lights]
    split_ifs with p
    · calc
        _ ≤ load T U B (a :: v) * 2^((lights T U B v).card+1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (card_insert_le ..))
        _ = load T U B (a :: v) * 2 * 2^(lights T U B v).card := by
          rw [pow_succ]; ring
        _ ≤ _ := (Nat.mul_le_mul_right _ p).trans ih
    · exact le_trans (Nat.mul_le_mul_right _
        (min_le_min_right _ (pop_mono T U (List.suffix_cons a v)))) ih

theorem light_count (b h : ℕ) (p : 0 < pop T U v) :
    (lights T U (threshold b h) v).card ≤ bits h*b+1 := by
  have a : 0 < load T U (threshold b h) v :=
    lt_min p (Nat.mul_pos (threshold_pos ..) (by decide))
  have g := (Nat.le_mul_of_pos_left _ a).trans (light_bound T U (threshold b h) v)
  rw [threshold,← pow_succ] at g
  exact le_of_not_gt fun q => (Nat.pow_lt_pow_right (by decide) q).not_ge g

/-- Before enlarging the lists by bisection. -/
def options (T U : Finset ι) (b h : ℕ) (v : List Bool) :=
  if Fork T U (threshold b h) v then range h else lights T U (threshold b h) v

def menu (T U : Finset ι) (b h : ℕ) (v : List Bool) :=
  if Fork T U 1 v then
    extendCuts h (options T U b h v) ∪ windows h v.length 1
  else ∅

end
end Voronoi.Repetition
