import Voronoi.CylinderTest.Realize
import Voronoi.ContactOrder.Weak
import Voronoi.Log.Sparsity

/-!
# A sparse cover from the cylinder test
-/

namespace Voronoi.CylinderTest

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {d n m b q : ℕ} {p : Departure.Gauge}
variable {N O : R3} {H A B ε δ : ℝ} {l₁ z₁ : Fin n → ℝ}

open Log.Cut.Overlap

theorem on_records {S : Sample R3 (some d)} {F : S.label → S.label → Prop}
    (P : Departure.Net p) (len : windows P (Exposure.loss d 4) = n)
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₁ k) (valid : ∀ k, l₁ k ≤ z₁ k)
    (cap : ∀ k, 4*z₁ k ≤ p.ε) (gap : ∀ ⦃k j⦄, k < j → 32*p.K*z₁ k ≤ l₁ j)
    (all : ∀ ⦃x y⦄, F x y → ∀ k, Window S O N H (p.ε/64) (l₁ k) (z₁ k) x y) :
    Sparse univ F q (16*(4*cost P (Exposure.loss d 4))) := by
  have pn : 0 < n := len ▸ Nat.succ_pos _
  refine Sample.by_roles (S:=S) (fun _ _ h => (all h ⟨0,pn⟩).roles) ?_
  intro r t ne
  let G := fun e : S.label × S.label => S.RolesAt r t F e.1 e.2
  let U := univ.filter G
  have bound : ∀ E ⊆ U, Thin Prod.fst Prod.snd E (cost P (Exposure.loss d 4)) := by
    intro E s
    letI : DecidableEq S.label := Classical.typeDecidableEq _
    let W := E.image Prod.fst ∪ E.image Prod.snd
    have ge (e) (m : e ∈ E) : S.RolesAt r t F e.1 e.2 := (mem_filter.mp (s m)).2
    have sub : E ⊆ W ×ˢ W := fun _ m =>
      mem_product.mpr ⟨mem_union_left _ (mem_image_of_mem _ m),
        mem_union_right _ (mem_image_of_mem _ m)⟩
    unfold Log.Cut.Overlap.Thin Log.Cut.Overlap.mass
    refine (realized (S:=S) (O:=O) (H:=H) P len unit pos valid cap gap sub
      (fun e m h => ne ((ge e m).1.symm.trans ((congrArg S.color h).trans (ge e m).2.1)))
      ?_ (fun e m => all (ge e m).2.2)).trans (Nat.mul_le_mul_left _ (card_union_le (E.image Prod.fst) (E.image Prod.snd)))
    intro e m z hz
    rw [(ge e m).1,(ge e m).2.1]
    rcases mem_union.mp hz with h|h
    · obtain ⟨f,w,rfl⟩ := mem_image.mp h
      exact .inl (ge f w).1
    obtain ⟨f,w,rfl⟩ := mem_image.mp h
    exact .inr (ge f w).2.1
  rw [show 4*cost P (Exposure.loss d 4) = 2*cost P (Exposure.loss d 4) + 2*cost P (Exposure.loss d 4) by omega]
  exact (peel bound).sparse (side:=fun x => S.color x = r)
    (fun _ _ h => ⟨h.1,fun v => ne (v.symm.trans h.2.1)⟩) fun x y g =>
      ⟨(x,y),mem_filter.mpr ⟨mem_univ _,g⟩,rfl,rfl⟩

def loss (χ : Option ℕ) := Exposure.loss (χ.getD 0) 4

theorem sparse {S : Sample R3 χ} {F : S.label → S.label → Prop}
    (P : Departure.Net p) (len : windows P (loss χ) = n)
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l₁ k) (valid : ∀ k, l₁ k ≤ z₁ k)
    (cap : ∀ k, 4*z₁ k ≤ p.ε) (gap : ∀ ⦃k j⦄, k < j → 32*p.K*z₁ k ≤ l₁ j)
    (all : ∀ ⦃x y⦄, F x y → ∀ k, Window S O N H (p.ε/64) (l₁ k) (z₁ k) x y) :
    Sparse univ F q (16*(4*cost P (loss χ))) := by
  cases χ with
  | none =>
    apply on_records (S:=recorded S) (O:=O) (H:=H) P len unit pos valid cap gap
    intro x y g k
    obtain ⟨i,u,l⟩ := all g k
    exact ⟨i,⟨u.mem,u.left,u.right,u.ne⟩,l⟩
  | some d => exact on_records (S:=S) P len unit pos valid cap gap all

end
end Voronoi.CylinderTest
