import Voronoi.Repetition.Ends
import Voronoi.Repetition.History

/-!
# Separating the two kinds of one-sided split
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

def Peel (T S : Finset ι) (a : Bool) (v : List Bool) :=
  pop T S (a :: v) = 1 ∧ 2 ≤ pop T S ((!a) :: v)

theorem Peel.active (p : Peel T S a v) : 2 ≤ pop T S v :=
  p.2.trans (pop_mono T S (List.suffix_cons ..))

theorem Peel.split (p : Peel T S a v) : Fork T S 1 v := by
  obtain ⟨l,r⟩ := p
  cases a <;> simp only [Bool.not_false,Bool.not_true] at l r <;> rw [fork_iff] <;> omega

theorem Peel.not_last (p : Peel T S a v) (q : LastPair T S v) : False :=
  (q.2 (!a)).not_ge p.2

theorem split_types (T S : Finset ι) (v : List Bool) :
    (if Fork T S 1 v then 1 else 0) = (if Fork T S 2 v then 1 else 0) +
      (if LastPair T S v then 1 else 0) + (if Peel T S false v then 1 else 0) +
        (if Peel T S true v then 1 else 0) := by
  have g := pop_add T S v
  simp only [fork_iff,last_iff,Peel,Bool.not_false,Bool.not_true]
  split_ifs <;> omega

theorem split_count (T S : Finset ι) (h : ℕ) :
    tally h [] (Fork T S 1) = tally h [] (Fork T S 2) + (endsAt T S h).card +
      tally h [] (Peel T S false) + tally h [] (Peel T S true) := by
  change _ = _ + tally h [] (LastPair T S) + _ + _
  simp only [tally_sum,split_types T S,sum_add_distrib]

/-- Depths of the peels to one side assigned to a particular last pair. -/
def path (T S : Finset ι) (h : ℕ) (a : Bool) (z : List Bool) :=
  (range z.length).filter (fun i => Peel T S a (up z i) ∧ owner T S h (up z i) = z)

theorem mem_path : i ∈ path T S h a z ↔
    i < z.length ∧ Peel T S a (up z i) ∧ owner T S h (up z i) = z := by
  simp [path]

theorem path_owner (m : z ∈ endsAt T S h) (s : i ∈ path T S h a z)
    (u : i ≤ j) (l : j ≤ z.length) :
    owner T S h (up z j) = z :=
  owner_path m (mem_path.mp s).2.2 (up_mono u l) (up_le ..)

theorem paths_cover (p : T.card ≤ 2^h) (S : Finset ι) (a : Bool) :
    tally h [] (Peel T S a) ≤ ∑ z ∈ endsAt T S h, (path T S h a z).card := by
  rw [← card_sigma]
  let f := fun v : List Bool => (⟨owner T S h v, v.length⟩ : Σ _ : List Bool, ℕ)
  apply card_le_card_of_injOn f
  · intro v m
    obtain ⟨r,g⟩ := mem_filter.mp m
    obtain ⟨u,l⟩ := owner_spec p (mem_root.mp r).le g.active
    change (⟨owner T S h v, v.length⟩ : Σ _ : List Bool, ℕ) ∈ _
    refine mem_sigma.mpr ⟨u,mem_path.mpr ⟨?_,?_⟩⟩
    · exact l.length_le.lt_of_ne fun e => g.not_last ((l.eq_of_length e).symm ▸ (mem_end.mp u).2)
    · rw [up_eq l]
      exact ⟨g,rfl⟩
  · intro v m w n e
    obtain ⟨r,g⟩ := mem_filter.mp m
    obtain ⟨s,t⟩ := mem_filter.mp n
    have q := (owner_spec p (mem_root.mp r).le g.active).2
    have l := (owner_spec p (mem_root.mp s).le t.active).2
    have x : owner T S h v = owner T S h w := congrArg Sigma.fst e
    have y : v.length = w.length := congrArg (fun t => t.2) e
    rw [x] at q
    exact (suffix_chain q l y.le).eq_of_length y

end
end Voronoi.Repetition
