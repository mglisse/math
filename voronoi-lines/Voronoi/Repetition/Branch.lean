import Voronoi.Repetition.Rank
import Voronoi.Repetition.Menu

/-!
# Progress on unpaid two-sided splits
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

variable {V : Finset ι}

def marked (T S U : Finset ι) (b h : ℕ) (v : List Bool) :=
  history T S 2 v ∩ lights T U (threshold b h) v

def progress (T S U V : Finset ι) (b h : ℕ) (v : List Bool) :=
  rank b (history T S 2 v) (marked T S U b h v) (marked T S V b h v)

theorem marked_step (T S U : Finset ι) (b h : ℕ) (v : List Bool) (a : Bool) :
    marked T S U b h v ⊆ marked T S U b h (a :: v) :=
  inter_subset_inter (history_sub T S _ (List.suffix_cons ..)) (lights_sub ..)

theorem progress_step (T S U V : Finset ι) (b h : ℕ) (v : List Bool) (a : Bool) :
    progress T S U V b h v ≤ progress T S U V b h (a :: v) :=
  rank_mono _ (history_sub T S _ (List.suffix_cons ..)) (marked_step ..) (marked_step ..)

theorem choice_step (p : v.length ≤ h) (g : Fork T S 2 v) (b : ℕ) (U : Finset ι) :
    history T S 2 v ⊆ options T U b h v ∨ (marked T S U b h v ⊆ options T U b h v ∧
      ∃ a : Bool, v.length ∈ marked T S U b h (a :: v)) := by
  rw [options]
  split
  · exact .inl fun _ m => mem_range.mpr ((history_depth m).trans_le p)
  · next c =>
    obtain ⟨a,l⟩ := one_light c
    exact .inr ⟨inter_subset_right, a,mem_inter.mpr ⟨history_next g a,lights_next l⟩⟩

theorem progress_lt (p : v.length ≤ h) (g : Fork T S 2 v)
    (x : Fork T U 1 v) (y : Fork T V 1 v) (u : ¬Paid T S U V b h v) :
    ∃ a : Bool, progress T S U V b h v < progress T S U V b h (a :: v) :=
  rank_step (J:=fun a => history T S 2 (a :: v))
    (Xs:=fun a => marked T S U b h (a :: v)) (Ys:=fun a => marked T S V b h (a :: v))
    p (fun _ m => history_depth m) inter_subset_left inter_subset_left
    (fun a => history_sub T S 2 (List.suffix_cons a v)) (marked_step T S U b h v) (marked_step T S V b h v)
    (history_next g) (choice_step p g b U) (choice_step p g b V)
    (fun a => u (paid_options g x y a))

def cap (b h : ℕ) := (bits h + 1)^b

def room (T S : Finset ι) (b h : ℕ) (v : List Bool) :=
  cap b h - (stale b (history T S 2 v)).card

def left (T S U V : Finset ι) (b h : ℕ) (v : List Bool) :=
  5*b - progress T S U V b h v

theorem room_mono (T S : Finset ι) (b h : ℕ) (v : List Bool) (a : Bool) :
    room T S b h (a :: v) ≤ room T S b h v :=
  Nat.sub_le_sub_left (card_le_card (stale_early b T S 2 (List.suffix_cons ..))) _

theorem left_mono (T S U V : Finset ι) (b h : ℕ) (v : List Bool) (a : Bool) :
    left T S U V b h (a :: v) ≤ left T S U V b h v :=
  Nat.sub_le_sub_left (progress_step ..) _

/-- At every unpaid split with both sides continuing, the path-length
allowance drops on both steps, and the rank allowance drops on one. -/
theorem branch (p : v.length < h) (g : Fork T S 2 v)
    (x : Fork T U 1 v) (y : Fork T V 1 v) (u : ¬Paid T S U V b h v) :
    (∀ a, room T S b h (a :: v) < room T S b h v) ∧
    ∃ a, left T S U V b h (a :: v) < left T S U V b h v := by
  constructor
  · have f := lt_of_not_ge (fun z => u (paid_wide g x y p.le z))
    intro a
    have d := stale_next g a f
    have m : (stale b (history T S 2 (a :: v))).card ≤ cap b h :=
      stale_size _ fun _ r => (history_depth r).le.trans (by simpa using p)
    unfold room
    omega
  · obtain ⟨a,r⟩ := progress_lt p.le g x y u
    have m : progress T S U V b h (a :: v) ≤ 5*b := rank_bound ..
    exact ⟨a,by unfold left; omega⟩

end
end Voronoi.Repetition
