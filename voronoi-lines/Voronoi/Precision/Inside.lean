import Voronoi.Precision.LocalSets

/-!
# Counting vertices by isolated quadruple ties in a fixed ball
-/

namespace Voronoi.Precision

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {ι : Type} {L₁ : ι → Site R3} {M₀ : Finset (Finset ι)}
variable {r₀ : Finset ι → ℕ} {u₀ : ι × ι → ℕ}
open Arbitrary Filter
open scoped Topology
variable {B₀ : ι → Site R3} {j₀ : Type} {v₀ : j₀ ↪ ι}

theorem four_cost :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ {ι : Type} [Fintype ι] [Nonempty ι]
      (L : ι → Site R3), Generic L → ∀ R, (vertices L R).card ≤
        ((vertices L R).image Cell.labels).card*m := by
  obtain ⟨m,p,tag⟩ := tie_tags 4
  refine ⟨m,p,?_⟩
  intro ι _ _ L g R
  obtain ⟨t,h⟩ := tag L
  let f (C : Cell L) := (C.labels,t C.labels C.rep)
  rw [← Fintype.card_fin m,← card_univ,← card_product]
  refine Finset.card_le_card_of_injOn f (fun C c => mem_product.mpr
    ⟨mem_image_of_mem Cell.labels c,mem_univ _⟩) ?_
  intro C hc D _ eq
  have a : C.labels = D.labels := (Prod.mk.inj eq).1
  have b : t C.labels C.rep = t D.labels D.rep := (Prod.mk.inj eq).2
  rw [← a] at b
  have n := (mem_filter.mp hc).2.1
  have u := h C.labels n.le C.rep D.rep C.win.tied b
  have e := (isolated_four (g.regular C.win) C.win.tied n).eq_of_joined u
  exact Cell.common C.inside (e ▸ D.inside)

theorem snapshot :
    ∃ f : ℕ → ℕ, Repetition.Small f ∧
    ∀ {ι : Type} [Fintype ι], 1 ≤ Fintype.card ι → ∀ (L : ι → Site R3), Generic L →
    ∀ q R, Protected L q R →
      Inside L R ((q+3)*f (levels (Fintype.card ι))*(Fintype.card ι)^2) := by
  obtain ⟨f,s,t⟩ := sets
  obtain ⟨m,p,c⟩ := four_cost
  refine ⟨_,s.mul (Repetition.Small.const m),?_⟩
  intro ι _ n L g q R v
  haveI : Nonempty ι := Fintype.card_pos_iff.mp n
  let d := Fintype.card ι
  have pay (k) (u : 1 ≤ k) (w : k ≤ 2) (M : Finset (Finset ι)) (l : ∀ i ∈ M, Held L k R i) :
      M.card*m ≤ (q+3)*(f (levels d)*m)*d^2 :=
    (Nat.mul_le_mul_right m (t n L g.skew k u w q R v M l)).trans_eq (by unfold d; ring)
  refine ⟨fun M h => le_trans (Nat.le_mul_of_pos_right _ p)
    (pay 1 le_rfl (by decide) M h),?_⟩
  refine (c L g R).trans (pay 2 (by decide) le_rfl _ ?_)
  intro i e
  obtain ⟨C,m,rfl⟩ := mem_image.mp e
  obtain ⟨b,x,u,l⟩ := (mem_filter.mp m).2
  exact ⟨b,x,l,C.exact_at u⟩

end
end Voronoi.Precision
