import Voronoi.Exponent.Bipartite

/-!
# Orders when a graph can also have a leaf

It is enough to order the small induced graphs of minimum degree
at least two. Reinsert a leaf immediately after its neighbor, or
an isolated vertex anywhere.
-/

namespace Voronoi.Exponent.Layers

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α] {G : α → α → Prop}
variable {V U : Finset α} {x y : α} {q : ℕ}

def Orderable (G : α → α → Prop) (V : Finset α) :=
  ∃ p : α → ℝ, Set.InjOn p (V : Set α) ∧ NoAlternation G V p

private noncomputable def stretch (a t : ℝ) := if a < t then t+2 else t

private theorem stretch_mono (a : ℝ) : StrictMono (stretch a) := by
  intro u v h
  unfold stretch
  split_ifs <;> linarith

private theorem outside (a t : ℝ) : stretch a t ≤ a ∨ a+1 < stretch a t := by
  unfold stretch
  split <;> [right; left] <;> linarith

theorem Orderable.attach (old : Orderable G (V.erase x)) (simple : Simple G)
    (only : ∀ b ∈ V, G x b → b = y) : Orderable G V := by
  obtain ⟨p,inj,h⟩ := old
  let a := p y
  let w := fun u => if u = x then a+1 else stretch a (p u)
  have wx : w x = a+1 := if_pos rfl
  have previous (i) (e : i ≠ x) : w i = stretch a (p i) := if_neg e
  have split (i) : w i ≤ a ∨ a+1 ≤ w i := by
    by_cases e : i = x
    · exact .inr (by rw [e,wx])
    rw [previous i e]
    exact (outside a (p i)).imp_right fun t => t.le
  have avoid (i) (e : i ≠ x) : w i ≠ w x := by
    rw [previous _ e,wx]
    rcases outside a (p i) with t|t
    · linarith
    · exact t.ne'
  have neighbor (u) (hu : u ∈ V) (xu : G x u) : w u = a := by
    have ne : u ≠ x := fun e => simple.2 x (e ▸ xu)
    rw [previous u ne,only _ hu xu]
    simp [stretch,a]
  have keep (i j k) (hi : i ∈ V) (hj : j ∈ V) (g : G i j)
      (ik : w i < w k) (kj : w k < w j) : i ≠ x ∧ j ≠ x := by
    constructor
    · rintro rfl
      linarith only [wx,neighbor _ hj g,ik,kj]
    · rintro rfl
      have t := neighbor _ hi (simple.1 g)
      rcases split k with z|z <;> linarith only [wx,t,ik,kj,z]
  refine ⟨w,?_,?_⟩
  · intro i hi j hj eq
    by_cases a₁ : i = x
    · subst i
      exact (by_contra fun ne => avoid j (Ne.symm ne) eq.symm)
    by_cases a₂ : j = x
    · exact (avoid i a₁ (eq.trans (congrArg w a₂))).elim
    rw [previous i a₁,previous j a₂] at eq
    exact inj (mem_erase.mpr ⟨a₁,hi⟩) (mem_erase.mpr ⟨a₂,hj⟩)
      ((stretch_mono a).injective eq)
  · intro i hi j hj k hk l hl g f ik kj jl
    obtain ⟨ni,nj⟩ := keep _ _ _ hi hj g ik kj
    obtain ⟨nk,nl⟩ := keep _ _ _ hk hl f kj jl
    rw [previous i ni,previous k nk,(stretch_mono a).lt_iff_lt] at ik
    rw [previous k nk,previous j nj,(stretch_mono a).lt_iff_lt] at kj
    rw [previous j nj,previous l nl,(stretch_mono a).lt_iff_lt] at jl
    exact h i (mem_erase.mpr ⟨ni,hi⟩) j (mem_erase.mpr ⟨nj,hj⟩)
      k (mem_erase.mpr ⟨nk,hk⟩) l (mem_erase.mpr ⟨nl,hl⟩) g f ik kj jl

theorem core_ordered_exclusion (simple : Simple G)
    (test : ∀ W ⊆ V, W.card ≤ 9*q+6 → Core G W 1 → Orderable G W) :
    ¬ Model G V q := by
  refine ordered_exclusion simple ?_
  intro W
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    intro hw small
    by_cases e : W = ∅
    · subst W
      exact ⟨fun _ => 0,by simp,fun _ h => (notMem_empty _ h).elim⟩
    by_cases all : ∀ x ∈ W, 1 < (W.filter (G x)).card
    · exact test W hw small ⟨nonempty_iff_ne_empty.mpr e,all⟩
    push Not at all
    obtain ⟨x,hx,tiny⟩ := all
    have old : Orderable G (W.erase x) := ih _ (erase_ssubset hx)
      ((erase_subset _ _).trans hw) ((card_le_card (erase_subset _ _)).trans small)
    by_cases used : ∃ y ∈ W, G x y
    · obtain ⟨y,hy,g⟩ := used
      exact old.attach simple (y:=y) fun b hb h =>
        card_le_one.mp tiny b (mem_filter.mpr ⟨hb,h⟩) y (mem_filter.mpr ⟨hy,g⟩)
    · exact old.attach simple (y:=x) fun b hb h => (used ⟨b,hb,h⟩).elim

end Voronoi.Exponent.Layers
