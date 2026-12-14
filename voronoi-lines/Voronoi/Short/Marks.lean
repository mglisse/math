import Voronoi.Short.Power
import Voronoi.Short.Stages

/-!
# Per-pair counts for additional conditions on witnesses
-/

namespace Voronoi.Short

open Finset Exponent Exponent.Count Nearest Budget Orders
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q j a L : ℕ}
variable {f g l : ℕ → ℕ} {S : Sample R3} {G : TestGraph S q} {N : R3}
variable {K H p ξ C c η δ M R : ℝ} {D : ℕ}

theorem color_marks [Fintype α] {L : α → Site R3} (sk : Skew L)
    {A : Finset (Finset α)} {Q : Finset α → R3 → ℝ → Prop} (small : k ≤ 2)
    (b : ∀ i ∈ A, i.card = k+2 ∧ ∃ X r d, Mark L i X r d ∧ Q i X d) :
    ∃ U ⊆ A, A.card ≤ 256*U.card ∧
      ∃ s : Colored L U k, ∀ i ∈ U, Q i (s.center i) (s.diameter i) := by
  have g : Family L A k := by
    intro i hi
    obtain ⟨z,X,_,_,m,_⟩ := b i hi
    exact ⟨z,X,m.wins⟩
  obtain ⟨U,sub,many,⟨s⟩⟩ := g.retain sk small
  have exists_data (i : Finset α) :
      ∃ X r d, i ∈ U → Mark L i X r d ∧ Q i X d := by
    by_cases h : i ∈ U
    · obtain ⟨_,X,r,d,m⟩ := b i (sub h)
      exact ⟨X,r,d,fun _ => m⟩
    · exact ⟨0,0,0,fun hi => (h hi).elim⟩
  choose X r d yes using exists_data
  let t : Colored L U k := { s with
    center := X
    radius := r
    diameter := d
    mark := fun _ h => (yes _ h).1 }
  exact ⟨U,sub,many,t,fun _ h => (yes _ h).2⟩

def retained (P : Sample R3 → Prop) [Fintype α] [LinearOrder α]
    (n : 1 ≤ Fintype.card α) {L : α → Site R3} (sk : Skew L)
    (pk : 1 ≤ k) (cap : k ≤ 2) (A : Finset (Finset α)) :=
  ∃ U ⊆ A, A.card ≤ 256*U.card ∧ ∃ s : Colored L U k, P ⟨α,n,L,sk,k,pk,cap,U,s⟩

/-- Turn any bounded-depth test into a bound relative to the set of
supporting pairs. The application chooses which witnesses to retain. -/
theorem Feasible.support_power {P : Sample R3 → Prop} (d : Feasible a (fun _ => P))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α] (n : 1 ≤ Fintype.card α)
    {L : α → Site R3} (sk : Skew L) {k : ℕ} (pk : 1 ≤ k) (cap : k ≤ 2),
    ∀ A : Finset (Finset α), retained P n sk pk cap A →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (Fintype.card α:ℝ))^((a:ℝ)+ε) := by
  obtain ⟨B,f,p,posf,t⟩ := d
  have slow := (Slow.const (256*B)).mul p.fee
  obtain ⟨j,pj,u⟩ := choose_power pos
  obtain ⟨H,h⟩ := slow.at_power j pj
  refine ⟨_,price_pos (Nat.succ_pos H) a ε,?_⟩
  rintro α _ _ n L sk k pk cap A ⟨U,sub,many,s,w⟩
  let S : Sample R3 := ⟨α,n,L,sk,k,pk,cap,U,s⟩
  let l := levels S.n
  have b := (t l S rfl w).count (posf l) cap s.size
  have small := card_le_card (support_mono sub)
  have bd : A.card ≤ (support A).card*(256*B*fee (f l)*l^a) :=
    many.trans ((Nat.mul_le_mul_left 256 (b.trans (Nat.mul_le_mul_right _ small))).trans_eq
      (by ring))
  apply convert_with n pos u
  intro r pr z
  refine bd.trans ?_
  rw [mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    ((h _ r pr z).trans (Nat.mul_le_mul_right _ (Nat.le_succ H))))

theorem Feasible.support_bound {P : Sample R3 → Prop} (d : Feasible 0 (fun _ => P))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {α : Type} [Fintype α] [LinearOrder α] (n : 1 ≤ Fintype.card α)
    {L : α → Site R3} (sk : Skew L) {k : ℕ} (pk : 1 ≤ k) (cap : k ≤ 2),
    ∀ A : Finset (Finset α), retained P n sk pk cap A →
      (A.card:ℝ) ≤ C * (support A).card * (1+Real.log (Fintype.card α:ℝ))^ε := by
  simpa only [Nat.cast_zero,zero_add] using d.support_power pos

end
end Voronoi.Short
