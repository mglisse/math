import Voronoi.Endpoint.Flags

/-!
# Combining constant chains and the selected transitions
-/

namespace Voronoi.Endpoint

open Finset
open scoped Classical
noncomputable section

variable {ν β : Type} [PartialOrder ν] {u v w z : ν} {d b k R W : ℕ}

namespace Plot

variable {F G H : Plot ν} {s : Finset ν}
variable {f : Bool → ν → ℕ} {a : Bool}

variable [IsWood ν] [Fintype ν]

omit [Fintype ν] in
theorem residual (ord : Ordered f) (q : G.Refines F) (e : G.nodes = F.nodes \ F.flags f k) :
    ∀ u ∈ G.nodes, F.count f u ≤ F.count f (G.top u) + (k+1) := by
  intro u m
  by_contra! p
  let i := F.count f (G.top u) + (k+1)
  obtain ⟨v,l,r,c,h⟩ := first_at (q.1 m) (show i ≤ F.count f u from p.le)
  have w : v ≤ G.top u := by
    rcases IsWood.compare l (G.up m) with a|a
    · exact a
    have ge := earlier ord (q.1 (self m)) a
      (r.trans_eq (F.segment (q.1 m) (G.up m) (q.2 _ m)).2.symm)
    unfold i at c
    omega
  have high : v ∈ F.flags f k := by
    have a := transition ord (q.1 m) l r (c.trans_lt p) h
    exact mem_flags.mpr ⟨(F.segment (q.1 m) l r).1,by unfold i at c; omega,h,a⟩
  have a := (G.segment m l w).1
  rw [e] at a
  exact (mem_sdiff.mp a).2 high

theorem single (br : Branching ν b) (ord : Ordered f) (q : G.Refines F)
    (fixed : G.Uniform (F.count f))
    (base : ∀ H : Plot ν, H.Refines G → ∀ a : Bool, H.Uniform (f a) → H.Cost R W) :
    G.Cost (joinCost b R R) W := by
  have h : G.Prefix (fun u => f false u = f false (G.top u)) := by
    intro u m p v l r
    rw [(G.segment m l r).2]
    exact le_antisymm (ord _ r) (p.symm.trans_le (ord _ l))
  apply peel br h (base _ (keep_sub h) false (fun _ m => (keep_mem.mp m).2))
  intro H w n
  apply base H w true
  intro u m
  have a := w.1 m
  have y := G.up a
  have t := w.2 _ m
  have same : f true u = f true (G.top u) := by
    by_contra x
    have both : Jump f u (G.top u) := by
      rintro (_|_)
      · exact lt_of_le_of_ne (ord _ y) (n _ m)
      · exact lt_of_le_of_ne (ord _ y) x
    exact (step (q.1 a) y (q.2 _ a) both).ne (fixed _ a).symm
  exact le_antisymm (ord _ (H.up m)) ((ord _ t).trans_eq same.symm)

/-- It suffices to bound the selected transitions and portions in
which the first or the second projection has a single fixed rank. -/
theorem combine (br : Branching ν b) (ord : Ordered f)
    (flags : (F.flags f k).card ≤ d*W)
    (base : ∀ G : Plot ν, G.Refines F → ∀ a : Bool, G.Uniform (f a) → G.Cost R W) :
    F.Cost (joinCost b d (series b (joinCost b R R) (k+1))) W := by
  obtain ⟨G,q,e,t⟩ := remove br F (F.flags f k)
  apply pay (flags.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))) _ e t
  apply stages br (F.count f) _ (residual ord q e)
  · intro H a u
    exact single br ord (a.trans q) u (fun V v => base _ ((v.trans a).trans q))
  exact fun _ m _ l r => earlier ord (q.1 m) l (r.trans (q.2 _ m))

end Plot

end
end Voronoi.Endpoint
