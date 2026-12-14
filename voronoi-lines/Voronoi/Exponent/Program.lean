import Voronoi.Exponent.StagePadding

/-!
# Graph classes and transitions through successive stages

Each program accepts an arbitrary set A(e) of still active marks for
each pair e. At depth h the tree passes every surviving occurrence to
the appropriate subtree. Earlier stops are listed in the graph classes
of this stage and are never required in the next stage.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {α ι ν μ κ κ' : Type*} [DecidableEq α]

structure Program (V : Finset α) (A : α × α → Finset ι) (p : Traces ι ν) (κ : Type*)
    (q h L B R b : ℕ) where
  route : ∀ e, Stage p (A e) h B R b
  G : (ℕ × ν) → κ → α → α → Prop
  available : (ℕ × ν) → α → Finset κ
  classes : Classes V G available q L
  listed : ∀ e, ∀ i ∈ A e, (route e).stop i < h →
    ∃ c, G (p.atDepth ((route e).stop i) i) c e.1 e.2

namespace Program

variable {V : Finset α} {A : α × α → Finset ι} {p : Traces ι ν}
variable {q h L B R b k c L' : ℕ} (r : Program V A p κ q h L B R b)

def Finished : Prop := ∀ e, ∀ i ∈ A e, (r.route e).stop i < h

variable [DecidableEq ν] {w : ν → Traces ι μ}

def rest (v : ν) (e : α × α) := (r.route e).reach v

variable (s : ∀ v, Program V (r.rest v) (w v) κ' q k L' B R c)

def tailAddress (w : ν → Traces ι μ) (h : ℕ) (u : ℕ × ν × Option μ) :=
  (u.1-h,u.2.2.getD (w u.2.1).root)

def graph (u : ℕ × ν × Option μ) : κ ⊕ κ' → α → α → Prop :=
  Sum.elim (r.G (u.1,u.2.1)) ((s u.2.1).G (tailAddress w h u))

def avail (u : ℕ × ν × Option μ) (x : α) : Finset (κ ⊕ κ') :=
  (r.available (u.1,u.2.1) x).disjSum ((s u.2.1).available (tailAddress w h u) x)

theorem class_bound : Classes V (r.graph s) (r.avail s) q (L+L') := by
  constructor
  · rintro u (a|a)
    · exact r.classes.graph _ a
    · exact (s u.2.1).classes.graph _ a
  · rintro u (a|a)
    · exact r.classes.excluded _ a
    · exact (s u.2.1).classes.excluded _ a
  · intro u x
    rw [avail,card_disjSum]
    exact Nat.add_le_add (r.classes.budget _ x) ((s u.2.1).classes.budget _ x)
  · rintro u (a|a) x y g
    · exact mem_disjSum.mpr (.inl ⟨a,r.classes.active (u.1,u.2.1) a x y g,rfl⟩)
    · exact mem_disjSum.mpr (.inr
        ⟨a,(s u.2.1).classes.active (tailAddress w h u) a x y g,rfl⟩)

def pair (e : α × α) : Stage (p.append w h) (A e) (h+k) B R (b+c) :=
  (r.route e).append (fun v => (s v).route e)

theorem first_stop {e : α × α} {i : ι} (early : (r.route e).stop i ≠ h) :
    (r.pair s e).stop i = (r.route e).stop i := if_neg early

theorem next_stop {e : α × α} {i : ι} (late : (r.route e).stop i = h) :
    (r.pair s e).stop i = h + ((s (p.node h i)).route e).stop i := if_pos late

def append : Program V A (p.append w h) (κ ⊕ κ') q (h+k) (L+L') B R (b+c) where
  route := r.pair s
  G := r.graph s
  available := r.avail s
  classes := r.class_bound s
  listed := by
    intro e i hi lt
    rcases ((r.route e).depth i hi).eq_or_lt with pass|stop
    · rw [r.next_stop s pass] at lt ⊢
      have reach : i ∈ r.rest (p.node h i) e :=
        (r.route e).mem_reach.mpr ⟨hi,pass,rfl⟩
      obtain ⟨a,g⟩ := (s (p.node h i)).listed e i reach (Nat.lt_of_add_lt_add_left lt)
      refine ⟨.inr a,?_⟩
      rw [Traces.atDepth,Traces.second_add]
      simp only [graph,Sum.elim_inr,tailAddress,Option.getD_some,Nat.add_sub_cancel_left]
      exact g
    · rw [r.first_stop s stop.ne]
      obtain ⟨a,g⟩ := r.listed e i hi stop
      refine ⟨.inl a,?_⟩
      simp only [graph,Traces.atDepth,Traces.first _ _ _ stop.le,Sum.elim_inl,Traces.atFirst]
      exact g

theorem finished_append (last : ∀ v, (s v).Finished) : (r.append s).Finished := by
  intro e i hi
  change (r.pair s e).stop i < _
  rcases ((r.route e).depth i hi).eq_or_lt with pass|stop
  · rw [r.next_stop s pass]
    exact Nat.add_lt_add_left (last _ _ _ ((r.route e).mem_reach.mpr ⟨hi,pass,rfl⟩)) _
  · rw [r.first_stop s stop.ne]
    omega

end Program
end Voronoi.Exponent.Count
