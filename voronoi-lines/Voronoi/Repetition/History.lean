import Voronoi.Repetition.Forks
import Voronoi.Repetition.Pass

/-!
# Remembering the earlier splits on one branch
-/

namespace Voronoi.Repetition

open Finset Timeline
open scoped Classical
noncomputable section

variable {α β ι : Type} [Fintype α] [LinearOrder ι]
variable {A : α × α → Finset ι} {E F : Finset (α × α)} {P : α → Finset ι}
variable {T S U : Finset ι} {v w z : List Bool} {a c : Bool}
variable {b d h i j k l m n p q r s t D B X Y : ℕ}

/-- Earlier depths where the two children contained at least k choices. -/
def history (T S : Finset ι) (k : ℕ) (v : List Bool) :=
  (range v.length).filter (fun t => Fork T S k (up v t))

theorem mem_history : i ∈ history T S k v ↔ i < v.length ∧ Fork T S k (up v i) := by
  simp [history]

theorem history_depth (m : i ∈ history T S k v) : i < v.length :=
  (mem_history.mp m).1

theorem history_coherent (p : v <:+ w) (r : i < v.length) :
    i ∈ history T S k w ↔ i ∈ history T S k v := by
  rw [mem_history,mem_history,up_coherent p r.le]
  simp [r,r.trans_le p.length_le]

theorem history_sub (T S : Finset ι) (k : ℕ) (p : v <:+ w) :
    history T S k v ⊆ history T S k w :=
  fun _ m => (history_coherent p (history_depth m)).mpr m

theorem history_less (T S : Finset ι) (v : List Bool) (p : i ≤ j) :
    history T S j v ⊆ history T S i v := by
  intro t m
  obtain ⟨l,g⟩ := mem_history.mp m
  exact mem_history.mpr ⟨l,g.less p⟩

theorem history_next (p : Fork T S k v) (a : Bool) : v.length ∈ history T S k (a :: v) :=
  mem_history.mpr ⟨by simp,by rw [up_eq (List.suffix_cons a v)]; exact p⟩

theorem stale_early (b : ℕ) (T S : Finset ι) (k : ℕ) (p : v <:+ w) :
    stale b (history T S k v) ⊆ stale b (history T S k w) := by
  intro t m
  obtain ⟨a,c⟩ := mem_filter.mp m
  refine mem_filter.mpr ⟨history_sub T S k p a,?_⟩
  have g : bands (history T S k w) t ⊆ bands (history T S k v) t := by
    intro i n
    obtain ⟨j,r,l,e⟩ := mem_bands.mp n
    exact mem_bands.mpr ⟨j,(history_coherent p (l.trans (history_depth a))).mp r,l,e⟩
  exact (card_le_card g).trans_lt c

theorem stale_next (p : Fork T S k v) (a : Bool)
    (r : (bands (history T S k v) v.length).card < b) :
    (stale b (history T S k v)).card < (stale b (history T S k (a :: v))).card := by
  apply card_lt_card
  refine (ssubset_iff_of_subset (stale_early b T S k (List.suffix_cons ..))).mpr ?_
  have g : bands (history T S k (a :: v)) v.length ⊆ bands (history T S k v) v.length := by
    intro i n
    obtain ⟨j,u,l,e⟩ := mem_bands.mp n
    exact mem_bands.mpr ⟨j,(history_coherent (List.suffix_cons a v) l).mp u,l,e⟩
  exact ⟨v.length,mem_filter.mpr ⟨history_next p a,(card_le_card g).trans_lt r⟩,
    fun m => (history_depth (mem_filter.mp m).1).false⟩

/-- A witness in a discarded sibling lies consistently before or after
every later witness. -/
def Outside (T : Finset ι) (v : List Bool) (t : ℕ) (x : ι) (a : Bool) :=
  x ∈ cell T (up v t) ∧ ∀ y ∈ cell T (up v (t+1)),
    (a = false → x < y) ∧ (a = true → y < x)

theorem sibling (m : t ∈ history T S 1 v) :
    ∃ a : Bool, ∃ x ∈ S, Outside T v t x a := by
  obtain ⟨l,g⟩ := mem_history.mp m
  obtain ⟨a,e⟩ := up_step l
  obtain ⟨x,u,s⟩ := pop_pos.mp (g (!a))
  refine ⟨!a,x,u,cell_sub T (List.suffix_cons ..) s,?_⟩
  rw [e]
  intro y r
  cases a
  · exact ⟨by simp,fun _ => cell_lt r s⟩
  · exact ⟨fun _ => cell_lt s r,by simp⟩

/-- Record the sides of the b discarded siblings. -/
def Side (T S : Finset ι) (v : List Bool) (u : Fin b → ℕ) (a : Fin b → Bool) :=
  ∀ j, ∃ t ∈ history T S 1 v, t ≤ u j ∧ (∀ i, i < j → u i < t) ∧
    ∃ x ∈ S, Outside T v t x (a j)

theorem sides {u : Fin b → ℕ} (p : Accept (history T S 1 v) u) :
    ∃ a, Side T S v u a := by
  have g : ∀ j, ∃ a, ∃ t ∈ history T S 1 v, t ≤ u j ∧ (∀ i, i < j → u i < t) ∧
      ∃ x ∈ S, Outside T v t x a := by
    intro j
    obtain ⟨t,m,x,y⟩ := p j
    obtain ⟨a,c⟩ := sibling m
    exact ⟨a,t,m,x,y,c⟩
  choose a c using g
  exact ⟨a,c⟩

end
end Voronoi.Repetition
