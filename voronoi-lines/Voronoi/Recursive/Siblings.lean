import Voronoi.Recursive.Binary

/-!
# Discarded siblings lie outside the earlier windows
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

variable [Fintype ι]

def locate (t : ℕ) (i : ι) := cell t (index univ i)

theorem locate_mono (t : ℕ) : Monotone (locate (ι := ι) t) :=
  fun i j h => Nat.mul_le_mul_right _ (Nat.div_le_div_right
    ((index_strict univ).monotoneOn (mem_univ i) (mem_univ j) h))

theorem located : tree.joint e i j ≤ t ↔ locate t i = locate t j := by
  rw [tree.joint_le]
  exact ⟨fun h => congrArg Prod.fst h,fun h => Prod.ext h h⟩

theorem larger (h : locate s i = locate s j) (le : s ≤ t) :
    locate t i = locate t j := cells.mpr (Synchrony.same_block (cells.mp h) le)

/-- An occurrence which separates at a higher level is strictly to
one side of the entire lower cell. -/
theorem sibling (h : locate s i = locate s j) (out : tree.joint e i l = t)
    (lt : s < t) : (l < i → l < j) ∧ (¬l < i → j < l) := by
  have ne : locate s i ≠ locate s l :=
    fun r => lt.not_ge (out ▸ (located (e:=e)).mpr r)
  constructor
  · intro y
    refine lt_of_not_ge (fun z => ne (le_antisymm ?_ (locate_mono _ y.le)))
    exact h.le.trans (locate_mono _ z)
  · intro y
    refine lt_of_not_ge (fun z => ne (le_antisymm (locate_mono _ (le_of_not_gt y)) ?_))
    exact (locate_mono _ z).trans h.ge

variable [Nonempty ι]

def origin (d : ℕ) (z : Tag α ι) := locate d (ref z)

theorem coincide (m : tree.mark A z s) (h : s ≤ d) :
    origin d z.1 = origin d z.2 := by
  obtain ⟨_,i,_,_,_,w,_⟩ := m
  have q := tree.tracks w h
  exact (q false).symm.trans (q true)

theorem anchored (m : tree.mark A z s) (h : s ≤ d) (l : d ≤ t) :
    tree.track z t (ref z.1) := by
  have eq := coincide m h
  intro a
  cases a
  · rfl
  · exact larger eq l

def directed (b : Bool) (x y : ι) := if b then y < x else x < y

/-- All earlier choices lie to the same side of each new choice. The
direction may still depend on the edge. -/
theorem swings {w : Fin (b+1) → H → ℕ}
    (m : ∀ i z, tree.mark A z.val (w i z))
    (l : ∀ i j, i < j → ∀ e f, w i e < w j f)
    (bot : ∀ z, w 0 z ≤ d)
    (top : ∀ i : Fin b, ∀ z, d < w i.succ z)
    (o : ∀ z f : H, origin d z.val.1 = origin d f.val.1) :
    ∃ (y : Fin b → H → ι) (σ : H → Fin b → Bool),
      (∀ i z, y i z ∈ A (labels z.val)) ∧
      ∀ i j, i < j → ∀ e f, directed (σ f j) (y i e) (y j f) := by
  have pick (i : Fin b) (z : H) :=
    tree.discard (m i.succ z) (anchored (m 0 z) (bot z) (top i z).le)
  choose y hy u v using pick
  refine ⟨y,fun f j => decide (y j f < ref f.val.1),hy,?_⟩
  intro i j ij e f
  have h : locate (w i.succ e) (ref f.val.1) = locate (w i.succ e) (y i e) :=
    (larger (o f e) (top _ _).le).trans (located.mp (v i e).le)
  have cut := sibling h (v j f) (l _ _ (Nat.succ_lt_succ ij) e f)
  by_cases a : y j f < ref f.val.1
  · simpa [directed,a] using cut.1 a
  · simpa [directed,a] using cut.2 a

end
end Voronoi.Recursive
