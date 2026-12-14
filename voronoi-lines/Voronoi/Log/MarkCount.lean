import Voronoi.Log.Programs
import Voronoi.Log.Copies

/-!
# Polylogarithmic loss per actual pair in the support
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Nearest Budget Rate

variable {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D j l : ℕ}

/-- A uniform loss per pair for triples and quartets. The two
powers after the color factor count copies and then recovered labels. -/
def charge (b u : ℕ) :=
  256*((2*u*u+1)^(b+1) * (4*((u+1)*(u*(4*(8*2)^3))))^2)

theorem charge_poly (b : ℕ) {f : ℕ → ℕ} (a : Poly f) :
    Poly (fun t => charge b (f t)) := by
  have copies := ((((Poly.const 2).mul a).mul a).add (Poly.const 1)).pow (b+1)
  have out := a.mul (Poly.const (4*(8*2)^3))
  have decode := ((Poly.const 4).mul ((a.add (Poly.const 1)).mul out)).pow 2
  exact (Poly.const 256).mul (copies.mul decode)

def PerPair (f : ℕ → ℕ) :=
  ∀ {α : Type} [Fintype α] [LinearOrder α], 1 ≤ Fintype.card α →
  ∀ (L : α → Site R3), Skew L → ∀ k : ℕ, 1 ≤ k → k ≤ 2 →
  ∀ M : Finset (Finset α), Family L M k →
    M.card ≤ (support M).card * f (levels (Fintype.card α))

theorem support_cost (done : Feasible (fun _ _ => True)) :
    ∃ f : ℕ → ℕ, Poly f ∧ PerPair f := by
  obtain ⟨b,f,p,t⟩ := done
  refine ⟨_,charge_poly b (p.add (Poly.const 1)),?_⟩
  intro α _ _ n L sk k pk cap M g
  obtain ⟨U,sub,many,⟨s⟩⟩ := g.retain sk cap
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  let h := levels S.n
  let u := f h+1
  have a : Funds S h b u := (t h S trivial).grow le_rfl (Nat.le_succ _)
  obtain ⟨ν,κ,T,P,fin⟩ := a
  have pos : 0 < u := Nat.succ_pos _
  have bound := Log.count P fin (k:=k) (fun Z hz => ⟨subset_univ _,s.size Z hz⟩)
    S.rank_size pos
  have pairs := card_le_card (support_mono sub)
  have price := Nat.pow_le_pow_right (by positivity : 0 < 4*((u+1)*(u*(4*(8*2)^3)))) cap
  calc
    M.card ≤ 256*U.card := many
    _ ≤ 256*((support M).card * (2*u*u+1)^(b+1) * (4*((u+1)*(u*(4*(8*2)^3))))^2) := by
      refine Nat.mul_le_mul_left _ (bound.trans (Nat.mul_le_mul (Nat.mul_le_mul_right _ pairs) ?_))
      exact (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega : k+2 ≤ 4)) _).trans price
    _ = _ := by change _ = _ * charge b u; unfold charge; ring

theorem exact_cost {f : ℕ → ℕ} (cost : PerPair f)
    {α : Type} [Fintype α] (n : 1 ≤ Fintype.card α)
    (L : α → Site R3) (sk : Skew L) (k : ℕ) (pk : 1 ≤ k) (small : k ≤ 2) :
    (realized L k).card ≤ (Fintype.card α)^2 * f (levels (Fintype.card α)) := by
  letI : LinearOrder α := LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective
  have b : (support (realized L k)).card ≤ (Fintype.card α)^2 :=
    (support_bound (M:=realized L k) (fun S _ => subset_univ S)).trans_eq (by rw [card_univ])
  exact (cost n L sk k pk small _ (realized_family L k)).trans (Nat.mul_le_mul_right _ b)

end Voronoi.Log
