import Voronoi.Arbitrary.IncidentCount
import Voronoi.Incidence.Axis

/-!
# The local incidence estimate for the arbitrary-input transfer
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n G : ℕ}

namespace Cell

variable [Fintype α] [Nonempty α] {C : Cell L} {A : Finset (Cell L)}
variable (c : Allowance (Fintype.card α) d G) (lines : Distinct L)

include c lines in
theorem approaching (f : ∀ C ∈ A, x ∈ closure C.part) : A.card ≤ d^9*mult L x := by
  obtain ⟨t,Z,link⟩ := links c lines x
  have g : A.card ≤ 1 + (mult L x*2 + d^8*mult L x) := by
    refine split_count (fun C _ => Classical.em (x ∈ Cell.part C)) ?_ ?_
    · intro B _ h
      exact Finset.card_le_one.mpr fun _ m _ b => Cell.common (h _ m) (h _ b)
    intro B s h
    refine split_count (P:=fun C => C.labels.card = 1) (Q:=fun C => 2 ≤ C.labels.card)
      (fun C _ => by have := card_pos.mpr C.win.nonempty; omega) ?_ ?_
    · intro F u n
      apply singles_at (x:=x) (T:=winners L x)
      intro C m
      have q := f C (s (u m))
      obtain ⟨i,a⟩ := card_eq_one.mp (n C m)
      exact ⟨⟨i,(C.weak_at q).subset (exact_winners _ _) (by rw [a]; simp),a⟩,q⟩
    · intro F u r
      apply link.incident_count c (K:=winners L x)
      intro C m
      have q := f C (s (u m))
      exact ⟨r C m,(C.weak_at q).subset (exact_winners _ _),link.slice.meets C q (h C (u m)),
        fun _ hy _ => .inl (link.slice.sub hy)⟩
  have a : 3 + d^8 ≤ d^9 := by
    nlinarith only [show 1 ≤ d^8 from one_le_pow₀ c.pos,Nat.mul_le_mul_right (d^8) c.base]
  have e : 0 < mult L x := card_pos.mpr (exact_winners L x).nonempty
  exact g.trans (by nlinarith only [e,Nat.mul_le_mul_right (mult L x) a])

include c lines in
theorem pay_top : AtTop id A d := by
  intro T x Y _ top
  by_cases ne : Y.Nonempty
  · obtain ⟨C,m⟩ := ne
    have e : mult L x = T.card := by rw [mult,winners_eq (top C m).wins]
    rw [← e]
    exact approaching c lines (fun _ u => (top _ u).reached)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

end Cell

variable [Fintype α] [Nonempty α]

def LocalCost (L : α → Site R3) (d : ℕ) :=
  ∀ x, Listed L x → ∀ A : Finset (Cell L), (∀ C ∈ A, C.Charged x) →
    A.card ≤ d^10 * weight L x

theorem local_bound (L : α → Site R3) (c : Allowance (Fintype.card α) d G)
    (lines : Distinct L) : LocalCost L d := by
  intro x q A f
  obtain ⟨t,Z,link⟩ := links c lines x
  have g : A.card ≤ 1 + d^8*(5*weight L x) := by
    refine split_count (fun C _ => Classical.em (x ∈ Cell.part C)) ?_ ?_
    · intro B _ h
      exact Finset.card_le_one.mpr fun _ m _ b => Cell.common (h _ m) (h _ b)
    · intro B s h
      obtain ⟨K,p,u⟩ := link.scope q (A:=B) (fun C m => ⟨f C (s m),h C m⟩)
      exact (link.incident_count c u).trans (Nat.mul_le_mul_left _ p)
  have a : 1 + 5*d^8 ≤ d^10 := by
    nlinarith only [show 1 ≤ d^8 from one_le_pow₀ c.pos,Nat.mul_le_mul_right (d^8) c.base,
      Nat.pow_le_pow_right c.pos (by decide : 9 ≤ 10)]
  have b := Nat.mul_le_mul_right (weight L x) a
  exact g.trans (by nlinarith only [b,q.positive])


end Voronoi.Arbitrary
