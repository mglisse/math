import Voronoi.Schedules.Tree

/-!
# Reading letters in the order of the last visits
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F X : Type} {m i j t : ℕ} {p : Plan A F m}
variable {u v w : Copy A F} {z : A × F} {ξ η : Words A F}

variable [Fintype A]

def digit (p : Plan A F m) (ξ : Words A F) (s : ℕ) : ℕ :=
  if h : ∃ z, p.last z = s then ((Fintype.equivFin A (ξ h.choose)).val+1) else 1

theorem digit_at (p : Plan A F m) (ξ : Words A F) (z : A × F) :
    digit p ξ (p.last z) = (Fintype.equivFin A (ξ z)).val + 1 := by
  have a : ∃ y, p.last y = p.last z := ⟨z,rfl⟩
  rw [digit,dif_pos a,p.last_inj a.choose_spec]

theorem digit_pos (p : Plan A F m) (ξ : Words A F) (s : ℕ) : 0 < digit p ξ s := by
  unfold digit
  split <;> omega

theorem digit_small (p : Plan A F m) (ξ : Words A F) (s : ℕ) :
    digit p ξ s < Fintype.card A + 2 := by
  unfold digit
  split
  · have := (Fintype.equivFin A (ξ (Exists.choose (by assumption : ∃ z, p.last z = s)))).isLt
    omega
  · omega

theorem digits_same [AddCommGroup A] (a : mates p.lift u v)
    (b : t < p.last (base v)) : digit p (word v) t = digit p (word u) t := by
  by_cases q : ∃ z, p.last z = t
  · obtain ⟨z,rfl⟩ := q
    have d : z ≠ base v := by rintro rfl; exact lt_irrefl _ b
    rw [digit_at,digit_at,same_elsewhere a d]
  simp [digit,q]

abbrev Key := Lex (ℕ → ℕ)

/-- At the coordinate of the visit, 0 precedes all child branches and
the letter above the alphabet follows all of them. -/
def key (p : Plan A F m) (ξ : Words A F) (s b : ℕ) : Key :=
  toLex (fun t => if t = s then b else digit p ξ t)

theorem agree (a : key p ξ i 0 ≤ key p η j (Fintype.card A+2))
    (b : key p η j 0 ≤ key p ξ i (Fintype.card A+2)) (u : t < i) (v : t < j) :
    digit p ξ t = digit p η t := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    have d (r) (g : r < t) (y z : ℕ) :
        key p ξ i y r = key p η j z r := by
      have l := g.trans u
      have f := g.trans v
      simp only [key,Pi.toLex_apply,if_neg l.ne,if_neg f.ne,ih r g l f]
    rcases lt_trichotomy (digit p ξ t) (digit p η t) with h|h|h
    · exact False.elim ((not_lt_of_ge b) ⟨t,fun r l => d r l _ _,by
        simpa only [key,Pi.toLex_apply,if_neg u.ne,if_neg v.ne] using h⟩)
    · exact h
    · exact False.elim ((not_lt_of_ge a) ⟨t,fun r l => (d r l _ _).symm,by
        simpa only [key,Pi.toLex_apply,if_neg u.ne,if_neg v.ne] using h⟩)

end
end Voronoi.Schedules
