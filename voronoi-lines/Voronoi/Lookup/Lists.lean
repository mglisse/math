import Voronoi.Lookup.Start

/-!
# Reading an interval at one of two slots
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset ι} {A : β → Finset ι}

def early (f : Family u α β) (v : α) (j : ι) := (leaf f v j).min' (leaf_self f v j)
def late (f : Family u α β) (v : α) (j : ι) := (leaf f v j).max' (leaf_self f v j)

theorem early_in (f : Family u α β) (v : α) (j : ι) : early f v j ∈ leaf f v j :=
  min'_mem _ _

theorem late_in (f : Family u α β) (v : α) (j : ι) : late f v j ∈ leaf f v j :=
  max'_mem _ _

theorem early_le (x : f.Linked v j i) (d) : f.coord d v (early f v j) ≤ f.coord d v i := by
  have m := early_in f v j
  rcases x.1.eq_or_lt with l|l
  · have g : i ∈ leaf f v j :=
      mem_filter.mpr ⟨mem_univ _,l.symm,turn x l.symm⟩
    exact inside m g (min'_le _ _ g) d
  exact (before (into x m) ((mem_filter.mp m).2.1.trans_lt l) d).le

theorem late_le (x : f.Linked v j i) (l : u j < u i) (d) :
    f.coord d v (late f v j) < f.coord d v i :=
  before (into x (late_in ..)) ((mem_filter.mp (late_in ..)).2.1.trans_lt l) d

theorem touch (s : f.Linked v w i) (q : f.Linked v j i)
    (low : u w ≤ u j) (span : u w < u i) (d) :
    ∃ k, (k = early f v j ∨ k = late f v j) ∧ f.coord d v w ≤ f.coord d v k ∧
      f.coord d v k ≤ f.coord d v i := by
  rcases low.eq_or_lt with l|l
  · have g : w ∈ leaf f v j := mem_filter.mpr ⟨mem_univ _,l,shorten s q low⟩
    exact ⟨_,.inr rfl,inside g (late_in ..) (le_max' _ _ g) d,(late_le q
      (l.symm.trans_lt span) d).le⟩
  have m := early_in f v j
  have r : u w < u (early f v j) := l.trans_eq (mem_filter.mp m).2.1.symm
  exact ⟨_,.inl rfl,(before (shorten s (into q m) r.le) r d).le,early_le q d⟩

end
end Voronoi.Lookup
