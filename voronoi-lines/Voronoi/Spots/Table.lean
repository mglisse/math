import Voronoi.Spots.Move
import Voronoi.Depot.Budget

/-!
# A table of records and directions for the three pairs
-/

namespace Voronoi.Spots

open Finset Timeline Tickets Lanes
open scoped Classical
noncomputable section

variable {α ι : Type} [Fintype α] {I : Finset ι}
variable {a : Trio ι α} {l r : ι → ℕ} {e : ι → α × α} {h b D n K : ℕ}


theorem supply (sz : I.card ≤ 2^h) (low : ∀ i ∈ I, l i ≤ r i)
    (ok : Depot.Allowed h n b D) (test : Test I l r e (fun _ => ()) b D) :
    Supply I e l r (fun _ => False) (4*n*(I.image e).card) n := by
  obtain ⟨A,out,p,d,v⟩ := prepare (w:=id) (p:=l) (q:=r) sz ok.1 low
    (units_constant I e ()) (single_run ..) test
  have t := ok.2.1
  have k := Nat.mul_le_mul_right (I.image e).card t
  refine (give (P:=fun _ => False) A out p (fun t x => (d t x).trans ok.2.2) ?_).mono Subset.rfl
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

theorem table (sz : I.card ≤ 2^h) (low : ∀ i ∈ I, l i ≤ r i)
    (ok : Depot.Allowed h n b D)
    (test : ∀ c, Test I l r (a.pair c) (fun _ => ()) b D) :
    ∃ R : Runs.Book α ℕ, R.rows.card ≤ 4*n*a.width I ∧ R.degree (3*n) ∧
      ∀ i ∈ I, All R a i (l i) (r i) := by
  obtain ⟨R,p,d,f,_⟩ := combine (a:=a) (supply sz low ok (test none))
    (supply sz low ok (test (some false))) (supply sz low ok (test (some true)))
  refine ⟨R,p.trans_eq ?_,?_,f⟩
  · change 4*n*(I.image a.short).card + 4*n*(I.image (a.long false)).card +
      4*n*(I.image (a.long true)).card = _
    rw [Trio.width,mul_add,mul_add]
  rwa [show 3*n = n+n+n by omega]

end
end Voronoi.Spots
