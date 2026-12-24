import Voronoi.Depths.Names

/-!
# Disjoint ranges of names with strictly increasing scale index
-/

namespace Voronoi.Depths

open Finset Branches
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ]
variable {A R V U : Finset γ} {j : γ → ℤ} {F n k : ℕ} {a b c d v w : γ}
variable {G H L : ℤ} {f g : γ → γ}
variable {E : Finset γ} {u : γ} {δ : Type} [LinearOrder δ] {p : γ → δ}
variable {i : γ → ℕ}

/-- The selected occurrences for one physical pair. -/
structure Schedule (A V : Finset γ) (j : γ → ℤ) (i : γ → ℕ) : Prop where
  snap : ∀ v ∈ V, (2:ℤ)^(i v) ∣ j v
  deep : ∀ v ∈ V, ∃ a ∈ A, Deep j (2^i v) v a
  same : ∀ v ∈ V, ∀ w ∈ V, i v = i w → j w < j v → j w + 16 * 2^i w ≤ j v
  diff : ∀ v ∈ V, ∀ w ∈ V, i v < i w → 16 * (2:ℤ)^i v ≤ 2^i w

def extra (A V : Finset γ) (j : γ → ℤ) (i : γ → ℕ) :=
  V.filter fun v => Double A j (2^i v) v

def address (A V : Finset γ) (j : γ → ℤ) (i : γ → ℕ) :=
  name A (extra A V j i)

theorem Schedule.bound (h : Schedule A V j i) (τ : Tree γ F) (z : StrictAnti j) :
    (extra A V j i).card ≤ 96 * A.card := by
  let T := extra A V j i
  let m := T.sup i + 1
  have sm : Set.MapsTo i (↑T : Set γ) ↑(range m) :=
    fun _ p => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=i) p))
  rw [card_eq_sum_card_fiberwise sm]
  refine two_depths τ z A (fun k => T.filter fun v => i v = k) m ?_ ?_
  · intro k _ v a
    obtain ⟨b,rfl⟩ := mem_filter.mp a
    exact (mem_filter.mp b).2
  · intro k _ v a
    obtain ⟨b,rfl⟩ := mem_filter.mp a
    exact h.snap v (mem_filter.mp b).1

theorem Schedule.present (h : Schedule A V j i) (m : v ∈ V) :
    (address A V j i v).Nonempty := by
  obtain ⟨a,u,w⟩ := h.deep v m
  exact ⟨(a,false),below.mpr ⟨u,w.1⟩⟩

theorem Schedule.size [Fintype γ] (h : Schedule A V j i) (τ : Tree γ F) (z : StrictAnti j) :
    (V.image (address A V j i)).card ≤ 194 * A.card := by
  have l := few (V:=V) τ (fun v m => h.present m)
  have := h.bound τ z
  exact l.trans (by omega)

theorem Schedule.run (h : Schedule A V j i) (τ : Tree γ F) (o : Traversal p)
    (m : v ∈ V) (n : u ∈ V) (l : p v ≤ p u) (r : p u ≤ p w)
    (e : address A V j i v = address A V j i w) :
    address A V j i u = address A V j i v :=
  between τ o e (h.present m) (h.present n) l r

/-- On one name the index increases strictly as the level increases.
The finer level still lies above every record used at the coarser one. -/
theorem Schedule.rise (h : Schedule A V j i) (z : StrictAnti j)
    (m : v ∈ V) (n : w ∈ V) (a : v < w)
    (e : address A V j i v = address A V j i w) :
    i w < i v ∧ j v - j w ≤ 103 * 2^i v := by
  obtain ⟨x,b,c,l,r⟩ := h.deep v m
  have B : (x,false) ∈ address A V j i v := below.mpr ⟨b,c⟩
  have d := (below.mp (e.subset B)).2
  have := z.antitone d
  refine ⟨?_,by omega⟩
  by_contra! p
  apply change a e
  refine mem_filter.mpr ⟨n,h.deep w n,x,b,d,?_⟩
  have := z a
  rcases p.eq_or_lt with q|q
  · have := h.same v m w n q (z a)
    rw [q] at l
    omega
  · have := h.diff v m w n q
    omega

end
end Voronoi.Depths
