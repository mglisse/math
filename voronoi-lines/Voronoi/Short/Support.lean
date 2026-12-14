import Voronoi.Short.Stages
import Voronoi.Exponent.ExactCount

/-!
# A power of the logarithm with an arbitrarily small extra exponent
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

def PerPair (f : ℕ → ℕ) :=
  ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
  ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
  ∀ M : Finset (Finset α), Family L M k →
    M.card ≤ (support M).card * f (levels (Fintype.card α))

theorem support_cost (done : Feasible (χ:=none) a (fun _ _ => True)) :
    ∃ f : ℕ → ℕ, Slow f ∧ PerPair (fun h => f h * h^a) := by
  obtain ⟨B,f,p,pos,t⟩ := done
  refine ⟨_,(Slow.const (256*B)).mul p.fee,?_⟩
  intro α _ _ n L sk k pk cap M g
  obtain ⟨U,sub,many,⟨s⟩⟩ := g.retain sk cap
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  let h := levels S.n
  have b := (t h S rfl trivial).count (pos h) cap s.size
  have small := card_le_card (support_mono sub)
  exact many.trans ((Nat.mul_le_mul_left 256 (b.trans (Nat.mul_le_mul_right _ small))).trans_eq
    (by change 256*((support M).card*(B*h^a*fee (f h))) = (support M).card*((256*B*fee (f h))*h^a)
        ring))

theorem exact_cost (cost : PerPair f)
    {α : Type} [Fintype α] (n : 1 ≤ Fintype.card α)
    (L : α → Site R3) (sk : Skew L) (k : ℕ) (pk : 1 ≤ k) (small : k ≤ 2) :
    (realized L k).card ≤ (Fintype.card α)^2 * f (levels (Fintype.card α)) := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have b : (support (realized L k)).card ≤ (Fintype.card α)^2 :=
    (support_bound (M:=realized L k) (fun S _ => subset_univ S)).trans_eq (by rw [card_univ])
  exact (cost n L sk k pk small _ (realized_family L k)).trans (Nat.mul_le_mul_right _ b)

end
end Voronoi.Short
