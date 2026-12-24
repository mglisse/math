import Voronoi.Recursive.Iteration

/-!
# Recovering complete pairs, triples and quartets with the new budget
-/

namespace Voronoi.Recursive

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {P : α → Finset ι}
variable {k n C D t s r L d h b m R : ℕ} {x y : α} {i j l : ι}
variable {a : Bool} {e : α × α} {U : Finset (α × α)}
variable {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {E : Type} [MetricSpace E] {p : α → ι → E} {g : Grid p}
variable {K : ℝ} {M : Finset ℕ} {u j₀ : ℕ}

open Agreement

open Rounding

variable [Fintype α] [Fintype ι] [Nonempty ι]

theorem budget (r : ℕ) (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p B K)
    (p : 2 ≤ b) (test : g.Test B (D*2) b C) (size : g.levels.card ≤ 2^h)
    (card : Fintype.card ι ≤ 2^h) (sub : ∀ e, (B e).Nonempty → e ∈ U) :
    LocalBudget g.time B (factor D b (r+1) h h * U.card) (factor D b (r+1) h h * C) := by
  intro A P l a
  obtain ⟨Q,q,e⟩ := g.credit a
  have t : ∀ x, (A x).Nonempty → x ∈ U := fun x w => sub x (w.mono (l x))
  have v := occurrence_count k pack (cmp.sub l) q p (test.sub l) size card t (r+1)
  rw [e,mul_add,← mul_assoc] at v
  exact v

def cliqueCost (D b r C h : ℕ) :=
  let Z := factor D b (r+1) h h
  16*Z*(3*(2*((D*2*2)*(4*scale (Z*C))))+1)^2

/-- Assuming the linear graph test on split levels, the cost per
original pair involves only constants and iterated logarithms. -/
theorem count_marks (r : ℕ) (k0 : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p B K) (p : 2 ≤ b) (test : g.Test B (D*2) b C)
    (size : g.levels.card ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (B e).Nonempty → e ∈ U)
    (small : Small B) (k2 : k ≤ 2)
    (M : Finset (Finset α)) (full : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete B S t) :
    M.card ≤ U.card * cliqueCost D b r C h := by
  rcases M.eq_empty_or_nonempty with rfl|a
  · simp
  obtain ⟨S,m⟩ := a
  obtain ⟨sz,i,hit⟩ := full _ m
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have v : U.Nonempty := by
    rcases hit _ hx _ hy d with l|l <;> exact ⟨_,sub _ ⟨_,l⟩⟩
  let Z := factor D b (r+1) h h
  let R := 2*((D*2*2)*(4*scale (Z*C)))
  have pos : 0 < Z*U.card := Nat.mul_pos (Nat.add_pos_left one_pos _) (card_pos.mpr v)
  have w := cliques M (budget r k0 pack cmp p test size card sub)
    (g.tiny small) pos (g.board k0 pack cmp) full
  have low : (k+1)*R ≤ 3*R+1 :=
    (Nat.mul_le_mul_right _ (show k+1 ≤ 3 by omega)).trans (Nat.le_succ _)
  have high := (Nat.pow_le_pow_left low k).trans (Nat.pow_le_pow_right (by omega) k2)
  apply (w.trans (Nat.mul_le_mul_left _ high)).trans_eq
  change 16*(Z*U.card)*(3*R+1)^2 = U.card*(16*Z*(3*R+1)^2)
  ring

end
end Voronoi.Recursive
