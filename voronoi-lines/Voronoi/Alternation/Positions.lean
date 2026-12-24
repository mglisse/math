import Voronoi.Fast

/-!
# An order argument for two paths from a common edge

At each endpoint role a, read the line in the direction in which
the interval changes when a is the new endpoint. Thus the same
argument will apply at both ends.
-/

namespace Voronoi.Alternation

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {c : α → ℕ} {v w : α → β} {p : α → ℝ} {B : Measure β h}
variable {U W : Finset ι} {N : ℕ}

open Exponent Exponent.Count

structure Positions (V : Bool → α → β) (S : Finset α) (c : α → ℕ) where
  z : Bool → α → ℝ
  endAt : Bool → α → ℝ
  reflect : ∀ a e, z (!a) e = -z a e
  inside : ∀ ⦃e⦄, e ∈ S → ∀ a, z a e < endAt a e
  same : ∀ ⦃a e f⦄, V a e = V a f → endAt a e = endAt a f
  distinct : ∀ ⦃e f⦄, e ∈ S → f ∈ S → ∀ a, e ≠ f → z a e ≠ z a f
  extend : ∀ ⦃a e f⦄, e ∈ S → f ∈ S → V (!a) e = V (!a) f →
    z a e < z a f → endAt a e ≤ z a f
  wider : ∀ ⦃a e f⦄, e ∈ S → f ∈ S → endAt a e < endAt a f →
    endAt (!a) e ≤ endAt (!a) f → c e < c f
  separate : ∀ ⦃a e f g x⦄, e ∈ S → f ∈ S → g ∈ S → x ∈ S →
    V (!a) e ≠ V (!a) f → V (!a) e = V (!a) g → V (!a) f = V (!a) x →
    z a f < z a e → z a e < z a x → endAt a g < z a x

namespace Positions

variable (d : Positions V S c)

def ahead (a : Bool) (e f : α) := d.z a e < d.z a f ∧
  d.endAt a e < d.endAt a f ∧ d.endAt (!a) e ≤ d.endAt (!a) f

theorem longer (m : e ∈ S) (n : f ∈ S) (eq : V (!a) e = V (!a) f)
    (lt : d.z a e < d.z a f) : c e < c f :=
  d.wider m n ((d.extend m n eq lt).trans_lt (d.inside n a)) (d.same eq).le

include d in
theorem different (m : e ∈ S) (n : f ∈ S) (eq : V a e = V a f) (ne : e ≠ f) : c e ≠ c f := by
  have v := d.distinct m n (!a) ne
  have k : V (!(!a)) e = V (!(!a)) f := by simpa using eq
  rcases v.lt_or_gt with l|l
  · exact (d.longer m n k l).ne
  · exact (d.longer n m k.symm l).ne.symm

theorem jump (l : Move V S (ascend c) a e f) : d.endAt a e ≤ d.z a f := by
  have y : c e < c f := l.bigger
  have ne := ne_of_apply_ne c y.ne
  rcases (d.distinct l.old l.new a ne).lt_or_gt with t|t
  · exact d.extend l.old l.new l.keep t
  exact (y.not_gt (d.longer l.new l.old l.keep.symm t)).elim

theorem follows (l : Move V S (ascend c) a e f) : d.ahead a e f :=
  ⟨(d.inside l.old a).trans_le (d.jump l),(d.jump l).trans_lt (d.inside l.new a),(d.same l.keep).le⟩

theorem advance (x : Move V S (ascend c) a e g) (y : Move V S (ascend c) a f z)
    (p : d.ahead (!a) e f) : d.ahead a g z := by
  obtain ⟨l,u,b⟩ := p
  rw [d.reflect,d.reflect,neg_lt_neg_iff] at l
  rw [Bool.not_not] at b
  have ne : V (!a) e ≠ V (!a) f := fun t => u.ne (d.same t)
  have last := d.separate x.old y.old x.new y.new ne x.keep y.keep l
    ((d.inside x.old a).trans_le (b.trans (d.jump y)))
  exact ⟨(d.inside x.new a).trans last,last.trans (d.inside y.new a),
    ((d.same x.keep).symm.trans_lt u).le.trans_eq (d.same y.keep)⟩

theorem progress : Progress V S (ascend c) d.ahead :=
  ⟨fun _ _ _ l => d.follows l,fun _ _ _ _ _ x y => d.advance x y⟩

include d in
theorem clear (cap : ∀ ⦃e⦄, e ∈ S → c e ≤ M) (h : ℕ) : Proper V S c h M :=
  d.progress.proper cap (fun _ _ _ m n => d.different m n)
    (fun _ _ _ m n t => d.wider m n t.2.1 t.2.2) h

end Positions

end
end Voronoi.Alternation
