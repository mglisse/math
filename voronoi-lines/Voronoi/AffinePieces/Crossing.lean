import Voronoi.AffinePieces.Stable

/-!
# A single affine comparison can change within at most one layer
-/

namespace Voronoi.AffinePieces

open Finset Slopes
open scoped Classical
noncomputable section

variable {α β γ ι δ : Type} {k n m l b h : ℕ} {W : Finset α}
variable {t : ι → α → ℝ} {f g : ι → α → ℕ}

variable [Fintype ι] [LinearOrder ι]

def Ordered (W : Finset α) (t : ι → α → ℝ) :=
  ∀ ⦃i j⦄, i < j → ∀ x ∈ W, ∀ y ∈ W, t i x < t j y

def Mixed (W : Finset α) (t : ι → α → ℝ) (p q : Form) (i : ι) :=
  (∃ x ∈ W, value p (t i x) < value q (t i x)) ∧
  (∃ y ∈ W, value q (t i y) ≤ value p (t i y))

omit [Fintype ι] in
theorem unique (s : Ordered W t) {i j : ι} {p q : Form} (l : i < j)
    (a : Mixed W t p q i) (b : Mixed W t p q j) : False := by
  obtain ⟨⟨x,m,u⟩,⟨y,n,v⟩⟩ := a
  obtain ⟨⟨z,h,r⟩,⟨w,d,o⟩⟩ := b
  unfold value at *
  rcases le_total p.1 q.1 with f|f
  · linarith only [u,o,mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr (s l x m w d).le)]
  linarith only [r,v,mul_nonneg (sub_nonneg.mpr f) (sub_nonneg.mpr (s l y n z h).le)]

theorem crossing (s : Ordered W t) (p q : Form) :
    ExceptFor 1 (fun i => ∀ x ∈ W, ∀ y ∈ W,
      value p (t i x) < value q (t i x) ↔ value p (t i y) < value q (t i y)) := by
  refine ⟨univ.filter (Mixed W t p q),card_le_one.mpr ?_,?_⟩
  · intro i a j b
    have u := (mem_filter.mp a).2
    have v := (mem_filter.mp b).2
    exact le_antisymm (le_of_not_gt fun l => unique s l v u) (le_of_not_gt fun l => unique s l u v)
  intro i m x a y b
  have nm : ¬Mixed W t p q i := fun z => m (mem_filter.mpr ⟨mem_univ _,z⟩)
  exact ⟨fun u => lt_of_not_ge fun v => nm ⟨⟨x,a,u⟩,y,b,v⟩,
    fun u => lt_of_not_ge fun v => nm ⟨⟨y,b,u⟩,x,a,v⟩⟩

end
end Voronoi.AffinePieces
