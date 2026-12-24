import Voronoi.Heavy.Forest
import Voronoi.Repetition.Bisection

/-!
# Two possible ways to group a whole spatial cell
-/

namespace Voronoi.Light

open Finset Heavy Repetition
open scoped Classical
noncomputable section

variable {γ ι α β : Type} [Fintype γ] [PartialOrder γ]
variable {p a w u v s : γ} {i j h k : ℕ} {A : Finset γ} {τ : Forest γ}

/-- The exit node at level k is the first ancestor of p (root first)
whose depth exceeds k. Depth is allowed to jump at an edge. -/
def Exit (p : γ) (k : ℕ) (s : γ) :=
  s ≤ p ∧ k < depth s ∧ ∀ z, z ≤ p → k < depth z → s ≤ z

theorem exit_exists (τ : Forest γ) (g : k < depth p) : ∃ s, Exit p k s := by
  let V := univ.filter (fun z => z ≤ p ∧ k < depth z)
  have ne : V.Nonempty := ⟨p,mem_filter.mpr ⟨mem_univ _,le_rfl,g⟩⟩
  obtain ⟨s,a,b⟩ := exists_minimal ne
  obtain ⟨l,m⟩ := (mem_filter.mp a).2
  exact ⟨s,l,m,fun t h e => (τ l h).elim id (b (mem_filter.mpr ⟨mem_univ _,h,e⟩))⟩

theorem Exit.below (q : Exit p k s) (l : p ≤ w) (τ : Forest γ) : Exit w k s := by
  refine ⟨q.1.trans l,q.2.1,fun t b e => ?_⟩
  rcases τ l b with f|f
  · exact q.1.trans f
  exact q.2.2 _ f e

def chooseExit (τ : Forest γ) (p : γ) (k : ℕ) :=
  if g : k < depth p then (exit_exists τ g).choose else p

theorem same_exit (q : Exit p k s) (τ : Forest γ) : chooseExit τ p k = s := by
  rw [chooseExit,dif_pos (lt_of_lt_of_le q.2.1 (depth_mono q.1))]
  have m := (exit_exists τ (lt_of_lt_of_le q.2.1 (depth_mono q.1))).choose_spec
  exact le_antisymm (m.2.2 _ q.1 q.2.1) (q.2.2 _ m.1 m.2.1)

/-- The path containing a has a last vertex. -/
theorem end_exists (τ : Forest γ) (a : γ) :
    ∃ p, ∀ v, τ.top v = τ.top a → v ≤ p := by
  have ne : (τ.path (τ.top a)).Nonempty :=
    ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  obtain ⟨p,m,b⟩ := exists_maximal ne
  refine ⟨p,fun v eq => ?_⟩
  have q : v ∈ τ.path (τ.top a) := mem_filter.mpr ⟨mem_univ _,eq⟩
  exact (τ.chain m q).elim (b q) id

def bottom (τ : Forest γ) (a : γ) := (end_exists τ a).choose

theorem same_bottom (τ : Forest γ) (eq : τ.top a = τ.top v) :
    bottom τ a = bottom τ v := by
  have h : (fun p => ∀ z, τ.top z = τ.top a → z ≤ p) =
      (fun p => ∀ z, τ.top z = τ.top v → z ≤ p) := by rw [eq]
  have agree : ∀ (P Q : γ → Prop), P = Q → ∀ (x : ∃ t, P t) (y : ∃ t, Q t),
      x.choose = y.choose := by
    rintro P _ rfl x y
    rfl
  exact agree _ _ h (end_exists τ a) (end_exists τ v)

/-- A list using just the short pair's given node a and position p. -/
def choices (τ : Forest γ) (h : ℕ) (a p : γ) : Finset (Bool × γ) :=
  insert (false,bottom τ a) ((cuts h (depth a)).image fun k => (true,chooseExit τ p k))

theorem choices_size (τ : Forest γ) (h : ℕ) (a p : γ) :
    (choices τ h a p).card ≤ bits h + 2 :=
  (card_insert_le ..).trans (Nat.add_le_add_right
    (card_image_le.trans (cuts_size ..)) 1)

/-- The given nodes are above a common cell. We can either find a point
below all of them, or a cell on the path between the two extremes. -/
def Useful (A : Finset γ) (w : γ) (r : Bool × γ) :=
  if r.1 then r.2 ≤ w ∧ (∃ u ∈ A, u ≤ r.2) ∧ (∃ v ∈ A, r.2 ≤ v)
  else ∀ a ∈ A, a ≤ r.2

theorem assignment (τ : Forest γ) (size : Fintype.card γ ≤ 2^h)
    (n : A.Nonempty) (up : ∀ a ∈ A, a ≤ w) :
    ∃ r, Useful A w r ∧ ∀ a ∈ A, ∀ p, w ≤ p → r ∈ choices τ h a p := by
  obtain ⟨u,i,l⟩ := exists_min_image A depth n
  obtain ⟨v,j,g⟩ := exists_max_image A depth n
  rcases (l _ j).eq_or_lt with e|e
  · have eq (a : γ) (m : a ∈ A) : τ.top a = τ.top u := by
      have q := le_antisymm ((g _ m).trans_eq e.symm) (l _ m)
      exact (τ (up _ m) (up _ i)).elim (fun z => τ.same z q)
        (fun z => (τ.same z q.symm).symm)
    refine ⟨(false,bottom τ u),fun a m => (end_exists τ u).choose_spec _ (eq a m),?_⟩
    intro a m p _
    rw [← same_bottom τ (eq a m)]
    exact mem_insert_self ..
  obtain ⟨k,b,r,x,y⟩ := bisect e (depth_high size v)
  rw [← r] at y
  obtain ⟨s,a⟩ := exit_exists τ y
  have z : u ≤ s := (τ (up _ i) (a.1.trans (up _ j))).resolve_right fun q =>
    a.2.1.not_ge ((depth_mono q).trans x)
  refine ⟨(true,s),⟨a.1.trans (up _ j),⟨_,i,z⟩,⟨_,j,a.1⟩⟩,?_⟩
  intro t m p wp
  have d : row k (depth t) = row k (depth u) :=
    le_antisymm ((Nat.div_le_div_right (g _ m)).trans_eq r.symm)
      (Nat.div_le_div_right (l _ m))
  apply mem_insert_of_mem
  refine mem_image.mpr ⟨mid k (row k (depth t)),?_,?_⟩
  · exact mem_insert_of_mem (mem_image_of_mem _ (mem_range.mpr b))
  rw [d,same_exit (a.below ((up _ j).trans wp) τ)]

end
end Voronoi.Light
