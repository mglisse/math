import Voronoi.Schedules.Stable

/-!
# A finite list with keys and an arbitrary tie break
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F X : Type} {m i j t : ℕ} {p : Plan A F m}
variable {u v w : Copy A F} {z : A × F} {ξ η : Words A F}

variable {K : Type} [LinearOrder K] [Fintype X]


def stamped (f : X → K) (x : X) : K ×ₗ ℕ :=
  toLex (f x, (Fintype.equivFin X x).val)

def number (f : X → K) (x : X) : ℕ :=
  (univ.filter fun y => stamped f y < stamped f x).card

theorem numbered {f : X → K} {x y : X} (h : stamped f x < stamped f y) :
    number f x < number f y := by
  apply card_lt_card
  constructor
  · intro z m
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp m).2.trans h⟩
  · intro s
    have e := mem_filter.mp (s (mem_filter.mpr ⟨mem_univ _,h⟩))
    exact lt_irrefl _ e.2

theorem earlier {f : X → K} {x y : X} (h : f x < f y) : number f x < number f y :=
  numbered (by rw [stamped,stamped,Prod.Lex.toLex_lt_toLex]; exact Or.inl h)

theorem ordered {f : X → K} {x y : X} (h : number f x ≤ number f y) : f x ≤ f y :=
  le_of_not_gt fun t => not_lt_of_ge h (earlier t)

theorem number_inj (f : X → K) : Function.Injective (number f) := by
  intro x y g
  rcases lt_trichotomy (stamped f x) (stamped f y) with l|e|l
  · exact False.elim ((numbered l).ne g)
  · exact (Fintype.equivFin X).injective (Fin.ext
      (congrArg (fun w : K ×ₗ ℕ => (ofLex w).2) e))
  exact False.elim ((numbered l).ne g.symm)

def dates (n : ℕ) (f : X → ℕ → K) (x : X) (i : ℕ) :=
  if h : i < n then number (fun q : X × Fin n => f q.1 q.2) (x,⟨i,h⟩) else 0

theorem dates_lt {f : X → ℕ → K} {x y : X} (a : i < m) (b : j < m)
    (h : f x i < f y j) : dates m f x i < dates m f y j := by
  rw [dates,dates,dif_pos a,dif_pos b]
  exact earlier h

theorem dates_le {f : X → ℕ → K} {x y : X} (a : i < m) (b : j < m)
    (h : dates m f x i ≤ dates m f y j) : f x i ≤ f y j :=
  le_of_not_gt fun v => not_lt_of_ge h (dates_lt b a v)

theorem dates_inj {f : X → ℕ → K} {x y : X} (a : i < m) (b : j < m)
    (h : dates m f x i = dates m f y j) : x = y ∧ i = j := by
  rw [dates,dates,dif_pos a,dif_pos b] at h
  have t := number_inj _ h
  exact ⟨congrArg Prod.fst t,congrArg (fun q : X × Fin m => (q.2:ℕ)) t⟩

end
end Voronoi.Schedules
