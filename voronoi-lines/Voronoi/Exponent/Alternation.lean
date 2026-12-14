import Voronoi.Exponent.LocalExclusion
import Voronoi.Exponent.Obstruction

/-!
# Interleaving edges of a bounded minor

This proof of the order test in §3.3 avoids topological planarity.
A chord divides a circular order into two arcs. A connected set
missing that chord cannot pass from one arc to the other without
one of its edges alternating with the chord. Consequently disjoint
connected sets behave like single chords between any chosen points
in each set. Two roots and three opposite representatives suffice.
-/

namespace Voronoi.Exponent.Layers

open Finset

variable {α : Type*} {p : α → ℝ} {G : α → α → Prop}
variable {V A B : Finset α} {a b c d x y : α}

/-- Two vertices are on the same side of the cut at x in the linear
order. Equivalently x is outside the open arc between a and b if the
three values are distinct. -/
def side (p : α → ℝ) (a b x : α) : Prop := p a < p x ↔ p b < p x

def compatible (p : α → ℝ) (a b c d : α) : Prop := side p a b c ↔ side p a b d

theorem flip {u v : ℝ} (h : u ≠ v) : v < u ↔ ¬ u < v :=
  ⟨fun h => h.asymm,fun z => lt_of_le_of_ne (le_of_not_gt z) h.symm⟩

theorem compatible.symm (h : compatible p a b c d) (ac : p a ≠ p c) (ad : p a ≠ p d)
    (bc : p b ≠ p c) (bd : p b ≠ p d) : compatible p c d a b := by
  unfold compatible side at *
  rw [flip ac,flip ad,flip bc,flip bd]
  tauto

theorem three_pairings (h : compatible p a b c d)
    (g : compatible p a c b d) (k : compatible p a d b c)
    (bc : p b ≠ p c) (bd : p b ≠ p d) (cd : p c ≠ p d) : False := by
  unfold compatible side at *
  rw [flip bc] at g
  rw [flip bd,flip cd] at k
  tauto

theorem arc_step (simple : Simple G) (order : NoAlternation G V p)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (ab : G a b) (cd : G c d)
    (ac : p a ≠ p c) (bc : p b ≠ p c) (ad : p a ≠ p d) (bd : p b ≠ p d)
    (old : side p a b c) : side p a b d := by
  constructor
  · intro lt
    by_contra fail
    by_cases ca : p a < p c
    · exact order _ ha _ hb _ hd _ hc ab (simple.1 cd) lt ((flip bd).2 fail) (old.mp ca)
    · exact order _ hc _ hd _ ha _ hb cd ab ((flip ac).2 ca) lt ((flip bd).2 fail)
  · intro lt
    by_contra fail
    by_cases cb : p b < p c
    · exact order _ hb _ ha _ hd _ hc (simple.1 ab) (simple.1 cd) lt
        ((flip ad).2 fail) (old.mpr cb)
    · exact order _ hc _ hd _ hb _ ha cd (simple.1 ab) ((flip bc).2 cb) lt
        ((flip ad).2 fail)

theorem chord (simple : Simple G) (order : NoAlternation G V p)
    (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V) (ab : G a b) (cd : G c d)
    (ac : p a ≠ p c) (bc : p b ≠ p c) (ad : p a ≠ p d) (bd : p b ≠ p d) :
    compatible p a b c d :=
  ⟨arc_step simple order ha hb hc hd ab cd ac bc ad bd,
    arc_step simple order ha hb hd hc ab (simple.1 cd) ad bd ac bc⟩

theorem across (root : Rooted G a A) (hb : b ∈ A)
    (chords : ∀ i ∈ A, ∀ j ∈ A, G i j → compatible p c d i j) :
    compatible p c d a b := by
  apply root.reach (compatible p c d a) Iff.rfl _ b hb
  intro i hi j hj g h
  exact Iff.trans h (chords i hi j hj g)

theorem disjoint_chords (simple : Simple G) (order : NoAlternation G V p)
    (inj : Set.InjOn p (V : Set α)) (subA : A ⊆ V) (subB : B ⊆ V) (disj : Disjoint A B)
    (ra : Rooted G a A) (hb : b ∈ A) (rc : Rooted G c B) (hd : d ∈ B) :
    compatible p a b c d := by
  have ne {i j : α} (hi : i ∈ A) (hj : j ∈ B) : p i ≠ p j := by
    intro eq
    have e := inj (subA hi) (subB hj) eq
    exact disjoint_left.mp disj hi (e.symm ▸ hj)
  apply across rc hd
  intro i hi j hj ij
  apply compatible.symm _ (ne ra.root hi).symm (ne hb hi).symm (ne ra.root hj).symm (ne hb hj).symm
  apply across ra hb
  intro x hx y hy xy
  exact chord simple order (subB hi) (subB hj) (subA hx) (subA hy) ij xy
    (ne hx hi).symm (ne hx hj).symm (ne hy hi).symm (ne hy hj).symm

end Voronoi.Exponent.Layers
