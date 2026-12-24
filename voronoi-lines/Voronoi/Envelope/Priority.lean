import Voronoi.Envelope.Choice

/-!
# Choose the first label among equal germs
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}
variable {C : Sheet} {P Q : Obstacle} {L : α → Obstacle}

variable [LinearOrder α]

def First (L : α → Obstacle) (S : Finset α) (d t : ℝ) (a : α) :=
  a ∈ S ∧ ∀ b ∈ S, Same (L a) (L b) d t → a ≤ b

theorem first_exists (m : a ∈ S) (L : α → Obstacle) (d t : ℝ) :
    ∃ b, First L S d t b ∧ Same (L a) (L b) d t := by
  let U := S.filter fun b => Same (L a) (L b) d t
  have p : U.Nonempty := ⟨a,mem_filter.mpr ⟨m,Same.refl _ _ _⟩⟩
  obtain ⟨y,e⟩ := mem_filter.mp (U.min'_mem p)
  exact ⟨U.min' p,⟨y,fun c mc h => min'_le _ _ (mem_filter.mpr ⟨mc,e.trans h⟩)⟩,e⟩

/-- All other inequalities hold at the chosen endpoint. -/
def Selected (L : α → Obstacle) (S : Finset α) (d t : ℝ) (a : α) :=
  First L S d t a ∧ ∀ b ∈ S, (L a).ok (L b) d t

theorem chosen (f : First L S d t a) (p : (L a).endAt d t z)
    (w : ∀ b ∈ S, (L b).test t z ≤ 0) : Selected L S d t a :=
  ⟨f,fun b hb => ⟨z,p,w b hb⟩⟩

theorem AgreeOff.column {k : ℝ → α} (g : AgreeOff s)
    (h : ∀ t ∈ T, Selected L S d t (k t)) : Columns.Column (2*s) T S k := by
  refine ⟨fun t m => (h t m).1.1,?_⟩
  intro a u c v ne
  obtain ⟨D,l,p⟩ := g (L a) (L c) d
  obtain ⟨E,r,q⟩ := g (L c) (L a) d
  refine ⟨D ∪ E,(card_union_le _ _).trans (by omega),?_⟩
  intro i hi x j hj y
  have fi := h _ hi
  have fj := h _ hj
  rw [x] at fi
  rw [y] at fj
  by_contra! no
  have cut : ∀ z ∈ Set.uIcc i j, z ∉ D ∪ E := by
    intro z hz mz
    exact (no z mz hz.1).not_ge hz.2
  obtain ⟨m,n⟩ := match_interval p q cut (fi.2 c v) (fj.2 a u)
  exact ne (le_antisymm (fi.1.2 c v m) (fj.1.2 a u n.symm))

end
end Voronoi.Envelope
