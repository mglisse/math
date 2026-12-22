import Voronoi.Endpoint.Budget

/-!
# The counting theorem for different orders at the two ends of each pair
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Grid

variable (g : Grid p)

variable [Fintype α] [Fintype ι] {b h : ℕ}

omit [Fintype ι] in
theorem tiny (o : Small B) : SmallAt g.time B := by
  intro x t
  obtain ⟨i,rfl⟩ := (g.clock x).surjective t
  apply le_trans _ (o x i)
  apply card_le_card
  intro y m
  obtain ⟨j,l,e⟩ := mem_image.mp (mem_filter.mp m).2
  have v := (g.clock x).injective e
  exact mem_filter.mpr ⟨mem_univ _,v ▸ (mem_union.mp l)⟩

def cost (D b C h : ℕ) :=
  let Z := factor D b C h
  16*Z*(3*(2*((D*2*2)*(4*scale Z)))+1)^2

/-- Assuming the linear graph test on split levels, the cost per
original pair involves only constants and iterated logarithms. -/
theorem count_marks [Nonempty ι] (k0 : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p B K) (p : 2 ≤ b) (test : g.Test B (D*2) b C)
    (size : g.levels.card ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    {U : Finset (α × α)} (sub : ∀ e, (B e).Nonempty → e ∈ U)
    (small : Small B) (k2 : k ≤ 2)
    (M : Finset (Finset α)) (full : ∀ S ∈ M, S.card = k+2 ∧ ∃ t, Flow.Complete B S t) :
    M.card ≤ U.card * cost D b C h := by
  rcases M.eq_empty_or_nonempty with rfl|a
  · simp
  obtain ⟨S,m⟩ := a
  obtain ⟨sz,i,r⟩ := full _ m
  obtain ⟨x,hx,y,hy,d⟩ := one_lt_card.mp (show 1 < S.card by omega)
  have v : U.Nonempty := by
    rcases r _ hx _ hy d with l|l <;> exact ⟨_,sub _ ⟨_,l⟩⟩
  let Z := factor D b C h
  let R := 2*((D*2*2)*(4*scale Z))
  have pos : 0 < Z*U.card := Nat.mul_pos (Nat.add_pos_left one_pos _) (card_pos.mpr v)
  have w := cliques M (charges k0 pack cmp p test size card sub)
    (g.tiny small) pos (g.board k0 pack cmp) full
  have low : (k+1)*R ≤ 3*R+1 :=
    (Nat.mul_le_mul_right _ (show k+1 ≤ 3 by omega)).trans (Nat.le_succ _)
  have high := (Nat.pow_le_pow_left low k).trans (Nat.pow_le_pow_right (by omega) k2)
  apply (w.trans (Nat.mul_le_mul_left _ high)).trans_eq
  change 16*(Z*U.card)*(3*R+1)^2 = U.card*(16*Z*(3*R+1)^2)
  ring

end Grid

end
end Voronoi.Endpoint
