import Voronoi.Rate.PowerCosts

/-!
# Explicit loss per pair in the support
-/

namespace Voronoi.Rate

open RealAlgebra Polynomial Finset Filter Set
open scoped Classical Topology

variable {I J R S : Type*} [CommRing R] [CommRing S]
variable {A B : Type 1} {W : Type} [TopologicalSpace W]
variable {n m k : ℕ} {a b c d t x y z : ℝ}


open Exponent Exponent.Nearest Exponent.Count
open scoped Classical

variable {q l b j : ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C η δ M R : ℝ} {D : ℕ → ℕ}

open Exponent.Budget

variable {α ν κ ι : Type} {h r : ℕ}

theorem account [DecidableEq α] [DecidableEq ν] (pq : 0 < q) (pc : 1 ≤ C)
    (hn : 1 ≤ n) (A : Account α ν κ ι n q r h 1 (tiny q r) C) :
    (A.Z:ℝ) * A.marks.card ≤ A.pairs.card * (charge (loss q) C h r * (n:ℝ)^loss q) := by
  obtain ⟨_,power⟩ := charge_bound h (loss_pos pq) (large q) (small q r) pc
  obtain ⟨px,nx,root⟩ := root_bounds hn pq
  have count := marks A.classes px (A.total.trans nx) A.pairs A.family A.k A.H A.B A.R h r
    A.marks A.branches.1 A.tree A.ancestors A.cover
  have nw : (1:ℝ) ≤ n := by exact_mod_cast hn
  have py : 1 ≤ (n:ℝ)^(1/(q:ℝ)) := Real.one_le_rpow nw (by positivity)
  have w : 1 ≤ C*(1+Real.log (n:ℝ))^1 :=
    one_le_mul_of_one_le_of_one_le pc
      (one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg nw)))
  obtain ⟨z,ord,anc,cls⟩ := A.logs
  have num := numeric_loss w py h r A.small z ord anc cls root A.branches.2
  have pay := mul_le_mul_of_nonneg_left (num.trans (power n hn))
    (Nat.cast_nonneg A.pairs.card)
  have stored := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr count)
    (Nat.cast_nonneg A.Z)
  push_cast at stored
  exact stored.trans (by convert pay using 1; ring)

theorem marks [LinearOrder α] [DecidableEq ν] (pq : 0 < q) (pc : 1 ≤ C)
    (hn : 1 ≤ n) (V : Finset α) (size : V.card ≤ n)
    (M M' : Finset (Finset α)) (sub : M ⊆ M')
    (T : Tree α ν) (k L B R Z : ℕ) (sk : k ≤ 2) (many : M'.card ≤ Z*M.card)
    (cost : Allowance n 1 h L R Z B (tiny q (r+1)) C) (p : Plan V M T κ k q L B R h r) :
    (M'.card:ℝ) ≤ (support M').card * (charge (loss q) C h (r+1) * (n:ℝ)^loss q) := by
  have a : (M'.card:ℝ) ≤ (Z:ℝ)*M.card := by exact_mod_cast many
  have b : ((support M).card:ℝ) ≤ (support M').card := by
    exact_mod_cast card_le_card (support_mono sub)
  have := (charge_bound h (loss_pos pq) (large q) (small q (r+1)) pc).1
  exact (a.trans (account pq pc hn (p.account size sk cost))).trans
    (mul_le_mul_of_nonneg_right b (by positivity))

def PerPair (q : ℕ) (C : ℝ) :=
  ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
  ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
  ∀ M : Finset (Finset α), Family L M k →
    (M.card:ℝ) ≤ (support M).card * (C*(Fintype.card α:ℝ)^loss q)

theorem support_rate : ∃ C : ℕ → ℝ, Magn C ∧ ∀ q, 0 < q → 0 < C q ∧ PerPair q (C q) := by
  obtain ⟨b,A,H,D,pb,e,_,t⟩ := all_samples
  refine ⟨_,cost_size pb e H D,?_⟩
  intro q pq
  let u := tiny q (b q+1)
  let h := H*(depth u+1)
  let a := 2^depth u*A q
  have pu : 0 < u := tiny_pos pq _
  obtain ⟨pc,le⟩ := explicit_allowance pu h a D
  refine ⟨(charge_bound h (loss_pos pq) (large q) (small q _) pc).1,?_⟩
  intro α _ _ n L sk k pk cap M f
  obtain ⟨U,sub,many,⟨s⟩⟩ := f.retain sk cap
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  obtain ⟨ν,κ,T,P,fin⟩ := t q u pu S trivial
  exact marks pq pc n univ card_univ.le U M sub T k _ _ _ _ cap many (le _ n)
    (P.toPlan fin fun S hs => ⟨subset_univ _,s.size S hs⟩)

end Voronoi.Rate
