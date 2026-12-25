import Voronoi.LocalJumps.Count
import Voronoi.Tier.Endpoint

/-!
# Counting complete triples and quartets
-/

namespace Voronoi.LocalCosts

open Finset Towers Ledger Tier LocalGrid LocalJumps
open scoped Classical
noncomputable section


open Timeline Endpoint Rounding Log Exponent.Spatial Orders.Space Endpoint.Fork

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}
variable {f : Fork g A → Tag α ι × Tag α ι}
variable {U : Finset (α × α)} {q₀ j₀ : ℕ}

variable [Nonempty ι] [Fintype α] [Fintype ι]

omit [Fintype α] [Fintype ι] in
theorem subtest (a : Test g B L b C) (l : ∀ e, A e ⊆ B e) :
    Test g A L b C := by
  intro Z β _ e V X c m y o
  apply a Z β e V X c _ y o
  intro i z
  obtain ⟨p,j,w,k,y,s⟩ := m i z
  exact ⟨p,j,l _ w,k,l _ y,s⟩

theorem budget (r : ℕ) (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p B K)
    (p : 2 ≤ b) (test : Test g B (D*2) b C) (size : g.levels.card ≤ 2^h)
    (card : Fintype.card ι ≤ 2^h) (sub : ∀ e, (B e).Nonempty → e ∈ U) :
    LocalBudget g.time B (LocalJumps.factor D b (r+1) h h * U.card) (LocalJumps.factor D b (r+1) h h * C) := by
  intro A P l a
  obtain ⟨Q,q,e⟩ := g.credit a
  have t : ∀ x, (A x).Nonempty → x ∈ U := fun x w => sub x (w.mono (l x))
  have v := occurrence_count k pack (cmp.sub l) q p (subtest test l) size card t (r+1)
  rw [e,mul_add,← mul_assoc] at v
  exact v

def cliqueCost (D b r C h : ℕ) :=
  let Z := LocalJumps.factor D b (r+1) h h
  16*Z*(3*(2*((D*2*2)*(4*Rounding.scale (Z*C))))+1)^2

/-- Using ordered observations on each star of the split graph. -/
theorem count_marks (r : ℕ) (k0 : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p B K) (p : 2 ≤ b) (test : Test g B (D*2) b C)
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
  let Z := LocalJumps.factor D b (r+1) h h
  let R := 2*((D*2*2)*(4*Rounding.scale (Z*C)))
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
end Voronoi.LocalCosts
