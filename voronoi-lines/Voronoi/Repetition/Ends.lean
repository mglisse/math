import Voronoi.Repetition.Forks

/-!
# Paths ending at a last pair of occurrences
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

/-- Cells containing two or more choices form a tree; these are its
leaves. The children of a leaf contain exactly one choice each. -/
def LastPair (T S : Finset ι) (v : List Bool) :=
  2 ≤ pop T S v ∧ ∀ a : Bool, pop T S (a :: v) < 2

def endsAt (T S : Finset ι) (h : ℕ) :=
  (tree h []).filter (LastPair T S)

theorem last_iff : LastPair T S v ↔ 2 ≤ pop T S v ∧
    pop T S (false :: v) < 2 ∧ pop T S (true :: v) < 2 :=
  ⟨fun g => ⟨g.1,g.2 _,g.2 _⟩,fun ⟨f,x,y⟩ => ⟨f,fun a => by cases a <;> assumption⟩⟩

theorem mem_end : v ∈ endsAt T S h ↔ v.length < h ∧ LastPair T S v := by
  simp [endsAt,mem_root]

theorem end_size (p : T.card ≤ 2^h) (v : List Bool) (u : v.length+n = h) :
    tally n v (LastPair T S) = tally n v (Fork T S 2) + (if 2 ≤ pop T S v then 1 else 0) := by
  induction n generalizing v with
  | zero =>
    have g := (card_le_card (inter_subset_left (s₁:=cell T v) (s₂:=S))).trans (cell_sizes p v)
    rw [show h - v.length = 0 by omega,pow_zero] at g
    simp [pop,show ¬2 ≤ (cell T v ∩ S).card by omega]
  | succ n ih =>
    rw [tally_add,tally_add (R:=Fork T S 2),ih _ (by simp; omega),ih _ (by simp; omega)]
    have g := pop_add T S v
    rw [last_iff,fork_iff]
    split_ifs <;> omega

theorem ends_bound (p : T.card ≤ 2^h) (S : Finset ι) :
    (endsAt T S h).card ≤ tally h [] (Fork T S 2) + 1 := by
  have g := end_size (S:=S) p [] (n:=h) (by simp)
  change tally h [] (LastPair T S) ≤ _
  rw [g]
  split <;> omega

def endings (T S : Finset ι) (h : ℕ) (v : List Bool) :=
  (endsAt T S h).filter (fun w => v <:+ w)

theorem end_nonempty (p : T.card ≤ 2^h) (l : v.length ≤ h) (m : 2 ≤ pop T S v) :
    (endings T S h v).Nonempty := by
  have g := end_size (S:=S) p v (n:=h-v.length) (by omega)
  rw [if_pos m,tally] at g
  obtain ⟨w,a⟩ := card_pos.mp (by rw [g]; omega :
    0 < ((tree (h-v.length) v).filter (LastPair T S)).card)
  obtain ⟨x,y⟩ := mem_filter.mp a
  obtain ⟨u,z⟩ := mem_tree.mp x
  exact ⟨w,mem_filter.mpr ⟨mem_end.mpr ⟨by omega,y⟩,u⟩⟩

/-- Assign each nontrivial cell to a single last pair below it. The
minimum ensures that the assignment persists along the path to the pair. -/
def owner (T S : Finset ι) (h : ℕ) (v : List Bool) :=
  if g : (endings T S h v).Nonempty then (endings T S h v).min' g else []

theorem owner_spec (p : T.card ≤ 2^h) (l : v.length ≤ h) (m : 2 ≤ pop T S v) :
    owner T S h v ∈ endsAt T S h ∧ v <:+ owner T S h v := by
  rw [owner,dif_pos (end_nonempty p l m)]
  exact mem_filter.mp (min'_mem ..)

theorem owner_path (m : z ∈ endsAt T S h) (e : owner T S h v = z) (p : v <:+ w)
    (q : w <:+ z) : owner T S h w = z := by
  have s : z ∈ endings T S h w := mem_filter.mpr ⟨m,q⟩
  have t : z ∈ endings T S h v := mem_filter.mpr ⟨m,p.trans q⟩
  rw [owner,dif_pos ⟨z,t⟩] at e
  rw [owner,dif_pos ⟨z,s⟩,min'_eq_iff]
  refine ⟨s,fun u r => ?_⟩
  obtain ⟨a,b⟩ := mem_filter.mp r
  exact (min'_eq_iff _ _ _ |>.mp e).2 u (mem_filter.mpr ⟨a,p.trans b⟩)

end
end Voronoi.Repetition
