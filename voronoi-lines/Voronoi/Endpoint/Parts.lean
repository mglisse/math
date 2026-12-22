import Voronoi.Endpoint.Prune

/-!
# Charging a bounded number of successive classes in the forest
-/

namespace Voronoi.Endpoint

open Finset
open scoped Classical
noncomputable section

variable {ν β : Type} [PartialOrder ν] {u v w z : ν} {d b k R W : ℕ}

namespace Plot

variable {F G H : Plot ν} {s : Finset ν}

def joinCost (b R d : ℕ) := R + d*(1+R*b)

def series (b R : ℕ) : ℕ → ℕ
  | 0 => R
  | k+1 => joinCost b R (series b R k)

theorem pay (a : s.card ≤ R*(F.roots.card + W)) (c : G.Cost d W)
    (e : G.nodes = F.nodes \ s) (t : G.roots.card ≤ F.roots.card + s.card*b) :
    F.Cost (joinCost b R d) W := by
  have v : F.nodes.card ≤ s.card + G.nodes.card := by
    rw [e]
    exact (card_le_card (show F.nodes ⊆ s ∪ (F.nodes \ s) by
      intro i h
      by_cases m : i ∈ s
      · exact mem_union_left _ m
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,m⟩))).trans (card_union_le ..)
  apply v.trans
  rw [Cost] at c
  unfold joinCost
  calc
    _ ≤ R*(F.roots.card+W) + d*(F.roots.card+R*(F.roots.card+W)*b+W) :=
      Nat.add_le_add a (c.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
        (t.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ a) _)) _)))
    _ = _ := by ring

/-- Prefixes include the path all the way up to the current root. -/
def Prefix (F : Plot ν) (q : ν → Prop) :=
  ∀ u ∈ F.nodes, q u → ∀ v, u ≤ v → v ≤ F.top u → q v

def keep {q : ν → Prop} (h : F.Prefix q) : Plot ν where
  nodes := F.nodes.filter q
  top := F.top
  up := fun m => F.up (mem_filter.mp m).1
  segment := by
    intro u v m l r
    obtain ⟨a,p⟩ := mem_filter.mp m
    obtain ⟨b,e⟩ := F.segment a l r
    exact ⟨mem_filter.mpr ⟨b,h _ a p _ l r⟩,e⟩

theorem keep_mem {q : ν → Prop} {h : F.Prefix q} : u ∈ (keep h).nodes ↔ u ∈ F.nodes ∧ q u :=
  mem_filter

theorem keep_sub {q : ν → Prop} (h : F.Prefix q) : (keep h).Refines F :=
  ⟨filter_subset _ _,fun _ _ => le_rfl⟩

variable [IsWood ν] [Fintype ν]

theorem peel (br : Branching ν b) {q : ν → Prop} (h : F.Prefix q)
    (head : (keep h).Cost R W)
    (tail : ∀ G : Plot ν, G.Refines F → (∀ u ∈ G.nodes, ¬q u) → G.Cost d W) :
    F.Cost (joinCost b R d) W := by
  have sub : (keep h).roots ⊆ F.roots := image_mono F.top (filter_subset _ _)
  have a : (keep h).nodes.card ≤ R*(F.roots.card + W) :=
    head.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (card_le_card sub) _))
  obtain ⟨G,t,e,r⟩ := remove br F (keep h).nodes
  apply pay a (tail G t ?_) e r
  intro u m q
  rw [e] at m
  exact (mem_sdiff.mp m).2 (mem_filter.mpr ⟨(mem_sdiff.mp m).1,q⟩)

/-- The score is monotone along a path. Only its variation, which can
start from a different value in each portion, needs to be bounded. -/
theorem stages (br : Branching ν b) (f : ν → ℕ)
    (mono : ∀ u ∈ F.nodes, ∀ v, u ≤ v → v ≤ F.top u → f v ≤ f u)
    (span : ∀ u ∈ F.nodes, f u ≤ f (F.top u) + k)
    (base : ∀ G : Plot ν, G.Refines F → G.Uniform f → G.Cost R W) :
    F.Cost (series b R k) W := by
  induction k generalizing F with
  | zero =>
    exact base F F.refl fun u m => le_antisymm (span _ m) (mono u m _ (F.up m) le_rfl)
  | succ k ih =>
    have h : F.Prefix (fun u => f u = f (F.top u)) := by
      intro u m e v l r
      obtain ⟨a,t⟩ := F.segment m l r
      exact le_antisymm ((mono _ m v l r).trans_eq (e.trans (congrArg _ t.symm)))
        (mono _ a _ (F.up a) le_rfl)
    apply peel br h (base _ (keep_sub h) (fun _ m => (keep_mem.mp m).2))
    intro G q n
    apply ih (fun u m v l r => mono u (q.1 m) v l (r.trans (q.2 _ m))) _ (fun H a =>
      base H (a.trans q))
    intro u m
    have v := span _ (q.1 m)
    have z := q.1 (self m)
    have e := (F.segment (q.1 m) (G.up m) (q.2 u m)).2
    have x := n (G.top u) (self m)
    rw [e] at x
    have := mono _ z _ (F.up z) le_rfl
    rw [e] at this
    omega

end Plot

end
end Voronoi.Endpoint
