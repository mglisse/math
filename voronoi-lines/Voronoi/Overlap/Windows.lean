import Voronoi.Log.OrderData

/-!
# Reference intervals on a single layer
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

/-- Two bracketing cuts at a vertex. -/
structure Window where
  l : ℝ
  r : ℝ

def Window.rev (x : Window) : Window := ⟨-x.r,-x.l⟩

def Window.within (x y : Window) : Prop := y.l ≤ x.l ∧ x.r ≤ y.r

/-- Only cuts are ranked. The positions of the edges may be chosen
after the test set is known. -/
structure Measure (β : Type) (h : ℕ) where
  L : β → Window
  R : β → Window
  cuts : Finset ℝ
  rank : ℝ → ℕ
  bound : ∀ s ∈ cuts, rank s < 2^h
  strict : StrictMonoOn rank (cuts : Set ℝ)
  left : ∀ i, (L i).l ∈ cuts ∧ (L i).r ∈ cuts
  right : ∀ i, (R i).l ∈ cuts ∧ (R i).r ∈ cuts

def Measure.swap (m : Measure β h) : Measure β h :=
  ⟨m.R,m.L,m.cuts,m.rank,m.bound,m.strict,m.right,m.left⟩

def Measure.rev (m : Measure β h) : Measure β h where
  L i := (m.L i).rev
  R i := (m.R i).rev
  cuts := m.cuts.image (-·)
  rank x := 2^h - 1 - m.rank (-x)
  bound x _ := by
    have := Nat.two_pow_pos h
    omega
  strict := by
    intro x hx y hy d
    obtain ⟨x,xx,rfl⟩ := mem_image.mp hx
    obtain ⟨y,yy,rfl⟩ := mem_image.mp hy
    have t := m.strict yy xx (neg_lt_neg_iff.mp d)
    have u := m.bound x xx
    simp only [neg_neg]
    omega
  left i := ⟨mem_image_of_mem _ (m.left i).2,mem_image_of_mem _ (m.left i).1⟩
  right i := ⟨mem_image_of_mem _ (m.right i).2,mem_image_of_mem _ (m.right i).1⟩

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : Measure β h}

/-- All three intervals of a path are evaluated with the same ranks. -/
def Measure.lsize (m : Measure β h) (i : β) := m.rank (m.L i).r - m.rank (m.L i).l

def Measure.rsize (m : Measure β h) (i : β) := m.rank (m.R i).r - m.rank (m.R i).l

def Measure.gap (m : Measure β h) (i j : β) := m.rank (m.L i).r - m.rank (m.R j).l

theorem Measure.rank_lt {x y : ℝ} (a : x ∈ M.cuts) (b : y ∈ M.cuts) (s : x < y) :
    M.rank x < M.rank y :=
  M.strict a b s

theorem Measure.rank_le {x y : ℝ} (a : x ∈ M.cuts) (b : y ∈ M.cuts) (s : x ≤ y) :
    M.rank x ≤ M.rank y :=
  M.strict.monotoneOn a b s

/-- The chosen intervals contain the positions of their incidences.
The actual positions of reference edges still surround each interval. -/
structure Braced (v : α → β) (L : β → Window) (S T : Finset α) (z : α → ℝ) : Prop where
  nested : Nested v T z
  inside : ∀ e ∈ S, (L (v e)).l < z e ∧ z e < (L (v e)).r
  first : ∀ e ∈ S, ∃ a ∈ T, v a = v e ∧ z a ≤ (L (v e)).l
  last : ∀ e ∈ S, ∃ a ∈ T, v a = v e ∧ (L (v e)).r ≤ z a

variable {L : β → Window}

theorem Braced.rev (a : Braced v L S T z) :
    Braced v (fun i => (L i).rev) S T (fun i => -z i) where
  nested := by
    intro e f g j me mf mg mj ev fv ef fg gj
    exact (a.nested mj mg mf me fv.symm ev.symm
      (neg_lt_neg_iff.mp gj) (neg_lt_neg_iff.mp fg) (neg_lt_neg_iff.mp ef)).symm
  inside e he := ⟨neg_lt_neg (a.inside e he).2,neg_lt_neg (a.inside e he).1⟩
  first e he := by
    obtain ⟨u,hu,d,m⟩ := a.last e he
    exact ⟨u,hu,d,neg_le_neg m⟩
  last e he := by
    obtain ⟨u,hu,d,m⟩ := a.first e he
    exact ⟨u,hu,d,neg_le_neg m⟩

structure Fit (M : Measure β h) (v w : α → β) (S T : Finset α) (z : α → ℝ) : Prop where
  sub : S ⊆ T
  inj : Set.InjOn z (S : Set α)
  left : Braced v M.L S T z
  right : Braced w M.R S T z

theorem Fit.swap (a : Fit M v w S T z) : Fit M.swap w v S T z :=
  ⟨a.sub,a.inj,a.right,a.left⟩

theorem Fit.rev (a : Fit M v w S T z) : Fit M.rev v w S T (fun i => -z i) :=
  ⟨a.sub,fun _ m _ n eq => a.inj m n (neg_injective eq),a.left.rev,a.right.rev⟩

end
end Voronoi.Log.Cut.Overlap
