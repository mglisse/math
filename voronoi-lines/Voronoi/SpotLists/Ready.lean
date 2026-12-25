import Voronoi.SpotLists.Rate

/-!
# Combining the three calendars for points inside contact intervals
-/

namespace Voronoi.SpotLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Anchors Orders.Space Spots Tickets CellLists
open scoped Classical
noncomputable section


open Timeline Lanes

variable {α τ : Type} [Fintype α] {I : Finset τ}
variable {a : Trio τ α} {l r : τ → ℕ} {e : τ → α × α} {D n C : ℕ}

theorem supply (low : ∀ i ∈ I, l i ≤ r i)
    (ok : CellLists.toll C ≤ n) (degree : CellLists.load D ≤ n)
    (test : CellLists.Ready I l r e (fun _ => ()) C D) :
    Supply I e l r (fun _ => False) (4*n*(I.image e).card) n := by
  obtain ⟨A,out,p,d,v⟩ := CellLists.prepare (w:=id) (p:=l) (q:=r) low
    (units_constant I e ()) (single_run ..) test
  have t := ok
  have k := Nat.mul_le_mul_right (I.image e).card t
  refine (give (P:=fun _ => False) A out p (fun t x => (d t x).trans degree) ?_).mono Subset.rfl
    (fun _ _ z => False.elim z) ?_ le_rfl
  · intro i m
    obtain ⟨s,w,q,a⟩ := v i m
    refine ⟨s,w,?_,False.elim⟩
    rcases le_or_gt (l i) s with z|z
    · exact .inl ⟨z,q⟩
    obtain ⟨_,u,f⟩ := a z
    exact .inr ⟨z.le,u,f⟩
  rw [mul_assoc]
  omega

theorem table (low : ∀ i ∈ I, l i ≤ r i)
    (ok : CellLists.toll C ≤ n) (degree : CellLists.load D ≤ n)
    (test : ∀ c, CellLists.Ready I l r (a.pair c) (fun _ => ()) C D) :
    ∃ R : Runs.Book α ℕ, R.rows.card ≤ 4*n*a.width I ∧ R.degree (3*n) ∧
      ∀ i ∈ I, All R a i (l i) (r i) := by
  obtain ⟨R,p,d,f,_⟩ := combine (a:=a) (supply low ok degree (test none))
    (supply low ok degree (test (some false))) (supply low ok degree (test (some true)))
  refine ⟨R,p.trans_eq ?_,?_,f⟩
  · change 4*n*(I.image a.short).card + 4*n*(I.image (a.long false)).card +
      4*n*(I.image (a.long true)).card = _
    rw [Trio.width,mul_add,mul_add]
  rwa [show 3*n = n+n+n by omega]

end
end Voronoi.SpotLists
