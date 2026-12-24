import Voronoi.Loans.Forks

/-!
# Counting strict changes by a drop of the packing number
-/

namespace Voronoi.Loans

open Finset Branches Depths
open scoped Classical
noncomputable section

variable {γ : Type} [PartialOrder γ] [Fintype γ]
variable {A V U : Finset γ} {j : γ → ℤ} {F n : ℕ} {a b c d r f g : γ → γ}
variable {v w x y u : γ} {G : ℤ}

omit [Fintype γ] in
theorem Jump.restrict (p : Jump V r a b) (h : U ⊆ V) : Jump U r a b where
  low _ i := p.low _ (h i)
  mid _ i := p.mid _ (h i)
  high _ i := p.high _ (h i)
  step _ i _ l := p.step _ (h i) _ (h l)

theorem one (τ : Tree γ F) (z : StrictAnti j) (h : 0 < G)
    (l : Jump V r a b) (q : Jump V r b c) (p : Jump V r c d)
    (s : ∀ v ∈ V, r v ∈ A)
    (t : ∀ v ∈ V, Gaps j G a b c d v)
    (e : ∀ v ∈ V, trace A (a v) ≠ trace A (b v))
    (i : ∀ v ∈ V, trace A (c v) ≠ trace A (d v)) :
    V.card + 2 * packing (forks A) j (256*G) ≤ 2 * packing (forks A) j G := by
  choose! f mf lf rf using fun v m =>
    bend τ (l.mid v m) (l.low v m) (s v m) (e v m)
  choose! g mg lg rg using fun v m =>
    bend τ (p.mid v m) (p.low v m) (s v m) (i v m)
  refine Depths.drop τ z h mf mg
    (fun v m w n => separated τ z p q l m n (t v m) (t w n)
      (lf v m) (rf v m) (lf w n) (rf w n)) ?_ ?_
  · intro v m near
    obtain ⟨u,_,b',a',_⟩ := near
    have := z.antitone b'
    have := z.antitone (lf v m)
    have := z (rg v m)
    have := (t v m).gap
    omega
  · intro v m
    have gm := (rg v m).le.trans ((q.mid v m).trans (lf v m))
    have := z (rf v m)
    have := z.antitone (lg v m)
    have := (t v m).near
    exact ⟨g v,gm,le_rfl,by omega,by omega⟩

theorem many (τ : Tree γ F) (z : StrictAnti j)
    (l : Jump V r a b) (q : Jump V r b c) (p : Jump V r c d)
    (s : ∀ v ∈ V, r v ∈ A)
    (t : ∀ v ∈ V, ∃ i : ℕ, Gaps j (2^i) a b c d v)
    (e : ∀ v ∈ V, trace A (a v) ≠ trace A (b v))
    (i : ∀ v ∈ V, trace A (c v) ≠ trace A (d v)) :
    V.card ≤ 32 * A.card := by
  choose! k hk using t
  let m := V.sup k + 1
  let W := fun x => V.filter fun v => k v = x
  let count := fun x : ℕ => packing (forks A) j (2^x)
  have f : ∀ v ∈ V, k v ∈ range m := fun v h =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=k) h))
  have a₀ : ∀ x ∈ range m, (W x).card + 2 * count (8+x) ≤ 2 * count x := by
    intro x _
    have sub : W x ⊆ V := filter_subset _ _
    unfold count
    rw [pow_add]
    refine one τ z (by positivity : 0 < (2:ℤ)^x)
      (l.restrict sub) (q.restrict sub) (p.restrict sub)
      (fun v j => s v (sub j)) ?_ (fun v j => e v (sub j)) (fun v j => i v (sub j))
    intro v h
    rw [← (mem_filter.mp h).2]
    exact hk v (sub h)
  have top : (∑ x ∈ range 8, count x) ≤ 8*(forks A).card :=
    (sum_le_sum (fun x _ => packing_le (forks A) j ((2:ℤ)^x))).trans (by simp)
  have total := sum_le_sum a₀
  rw [sum_add_distrib,← mul_sum,← mul_sum] at total
  have bal : V.card = ∑ x ∈ range m, (W x).card :=
    card_eq_sum_card_fiberwise (s:=V) (t:=range m) (f:=k) f
  have := shifted count m 8
  have := forks_size τ A
  omega

end
end Voronoi.Loans
