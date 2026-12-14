import Voronoi.Exponent.Rule

/-!
# Concatenating stages on a common tree

The first stage lasts h levels. A mark reaching its last level
uses the second tree specified by its address there. Every pair
is allowed to stop earlier, without changing any mark's path.
-/

namespace Voronoi.Exponent.Count

open Finset
open scoped Classical

variable {ι ν μ : Type*} {p : Traces ι ν} {h t d : ℕ}

namespace Traces

variable (p : Traces ι ν) (q : ν → Traces ι μ) (h : ℕ)

def link (t : ℕ) (i : ι) :=
  (p.node (min t h) i,
    if h ≤ t then some ((q (p.node h i)).node (t-h) i) else none)

def append : Traces ι (ν × Option μ) where
  node := p.link q h
  earlier := by
    intro i j t d le eq
    have e : p.node (min d h) i = p.node (min d h) j := congrArg Prod.fst eq
    refine Prod.ext (p.earlier (min_le_min_right h le) e) ?_
    by_cases b : h ≤ t
    · have a := b.trans le
      rw [min_eq_right a] at e
      have m := congrArg Prod.snd eq
      simp only [link,if_pos a,e,Option.some.injEq] at m
      simp only [link,if_pos b,e,Option.some.injEq]
      exact (q _).earlier (Nat.sub_le_sub_right le h) m
    · simp [link,b]
  root := (p.root,if h ≤ 0 then some (q p.root).root else none)
  start := by
    intro i
    cases h <;> simp [link,p.start,Traces.start]

def atFirst (q : ν → Traces ι μ) (h t : ℕ) (v : ν) :=
  (v,if h ≤ t then some (q v).root else none)

theorem first {t : ℕ} (le : t ≤ h) (i : ι) :
    (p.append q h).node t i = atFirst q h t (p.node t i) := by
  by_cases a : h ≤ t
  · have eq := le.antisymm a
    subst t
    simp [append,link,atFirst,Traces.start]
  · simp [append,link,atFirst,min_eq_left le,a]

theorem second {t : ℕ} (le : h ≤ t) (i : ι) :
    (p.append q h).node t i = (p.node h i,some ((q (p.node h i)).node (t-h) i)) := by
  simp [append,link,le]

theorem second_add (d : ℕ) (i : ι) :
    (p.append q h).node (h+d) i = (p.node h i,some ((q (p.node h i)).node d i)) := by
  rw [p.second q h (Nat.le_add_right h d),Nat.add_sub_cancel_left]

end Traces

variable {A : Finset ι} {B R b : ℕ}

/-- The stopping rule and cost of one pair on a given set A of
occurrences. A stop at exactly h means that it can continue. -/
structure Stage (p : Traces ι ν) (A : Finset ι) (h B R b : ℕ) where
  stop : ι → ℕ
  paid : ℕ → ι → Prop
  depth : ∀ i ∈ A, stop i ≤ h
  cost : ∀ i ∈ A, Step.remaining paid stop 0 i ≤ b
  next : Branches p A stop paid B R

namespace Stage

variable [DecidableEq ν] (s : Stage p A h B R b)

def reach (v : ν) := A.filter fun i => s.stop i = h ∧ p.node h i = v

theorem mem_reach {v : ν} {i : ι} :
    i ∈ s.reach v ↔ i ∈ A ∧ s.stop i = h ∧ p.node h i = v := mem_filter

variable {k c : ℕ} {q : ν → Traces ι μ}
variable (w : ∀ v, Stage (q v) (s.reach v) k B R c)

def combined (i : ι) :=
  if s.stop i = h then h + (w (p.node h i)).stop i else s.stop i

def payment (t : ℕ) (i : ι) :=
  if t < h then s.paid t i else (w (p.node h i)).paid (t-h) i

theorem length {i : ι} (hi : i ∈ A) : s.combined w i ≤ h+k := by
  unfold combined
  split
  · next e => exact Nat.add_le_add_left ((w _).depth i (s.mem_reach.mpr ⟨hi,e,rfl⟩)) _
  · exact (s.depth _ hi).trans (Nat.le_add_right h k)

theorem early {i : ι} (lt : t < h) (pass : t < s.combined w i) : t < s.stop i := by
  unfold combined at pass
  split at pass <;> omega

theorem late {i : ι} (hi : i ∈ A) (le : h ≤ t) (pass : t < s.combined w i) :
    s.stop i = h ∧ t-h < (w (p.node h i)).stop i := by
  have b := s.depth i hi
  unfold combined at pass
  split at pass <;> omega

end Stage
end Voronoi.Exponent.Count
