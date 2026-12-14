import Voronoi.Reach.Median

/-!
# The rank argument with errors allowed on fixed pairs of edges
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

variable {X : Fin b → Scene α h} {o : Scene α h}

def layers (m k : ℕ) := 2*(2*need m k+1)+1

def price (m k l h : ℕ) := 1+2*(1+2*cost m k (need m k) l h)

theorem cheap (m k : ℕ) {f : ℕ → ℕ} (a : Slow f) :
    Slow (fun h => price m k (f h) h) := by
  have p := ((Slow.const 9).mul ((Slow.const 9).mul a)).add (slow (chunk m k+1))
  have b : Slow (fun h => cost m k (need m k) (f h) h) := (Slow.const _).mul p
  have d {g : ℕ → ℕ} (x : Slow g) : Slow (fun h => 1+2*g h) :=
    (Slow.const 1).add ((Slow.const 2).mul x)
  exact d (d b)

variable [Fintype α] [DecidableEq α]

/-- Orient the edges by the common order, apply the median argument
once on each side and then count by relative length. -/
theorem count (p : Checks X G k) (t : Through X G m l q)
    (straight : Straight X) (many : layers m k ≤ b)
    (lr : ∀ ⦃x y⦄, G x y → left x ∧ ¬left y)
    (inc : ∀ ⦃x y⦄, G x y → ∀ i, (X i).r x < (X i).r y) :
    Sparse univ G q (price m k l h) := by
  refine reference straight many lr ?_
  intro R f T sub hi
  refine Sparse.symm (F:=fun y x => T x y) ?_
  refine reference (straight.reindex f).rev le_rfl (left:=fun x => ¬left x)
    (fun _ _ g => ⟨(lr (sub g)).2,not_not.mpr (lr (sub g)).1⟩) ?_
  intro L j D a lo
  let d := j.trans f
  refine Sparse.symm (F:=fun x y => D y x) ?_
  refine selected (L:=L) (R:=R) (p.reindex d) (t.reindex d) le_rfl
    (fun _ _ g => lr (sub (a g))) ?_
  intro x y g
  have r := a g
  refine ⟨sub r,sub (lo g).1,(hi r).1,?_,fun i => inc (sub r) _,
    fun i => (hi r).2 (j i)⟩
  intro i
  exact ((X (d i)).rev_lt).mp ((lo g).2 i)

end
end Voronoi.Reach
