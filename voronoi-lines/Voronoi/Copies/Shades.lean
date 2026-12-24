import Voronoi.Copies.Field
import Voronoi.Copies.Encode
import Voronoi.Copies.Plan

/-!
# A bounded partition fixes the two fields on every pair
-/

namespace Voronoi.Copies

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {α β γ ι κ : Type} [Fintype α] [LinearOrder α] [Fintype β]
variable {F G : α → α → Prop} {M N : Finset (Finset α)} {p : β → α} {v : α → α → β}
variable {a b k n q m D L : ℕ}

variable {S : Sample R3 χ} {B : ℝ} {J : ℕ}

def tags (B : ℝ) (s t : α → α → ℝ) (i : Finset α) (x : α) :=
  (field B s i x,field B t i x)

def colors (J : ℕ) (B : ℝ) (s t : α → α → ℝ) (i : Finset α) (x : α) :=
  (shade B J s i x,shade B J t i x)

theorem marked (b : B ≤ 2^J) (s t : S.label → S.label → ℝ) :
    ∃ (δ : Type) (z : Finset S.label → δ), (S.M.image z).card ≤ ((J+2)^2)^4 ∧
      ∀ i ∈ S.M, Consistent (S.piece z i).M (tags B s t) := by
  choose r h using S.choose_role
  let δ := Fin (S.k+2) → Option (Fin (J+1)) × Option (Fin (J+1))
  let z : Finset S.label → δ := fun i a => colors J B s t i (r a i)
  have read (i) (m : i ∈ S.M) (x) (l : x ∈ i) : z i (S.color x) = colors J B s t i x := by
    have e := h (S.color x) i m
    unfold z
    rw [S.s.inj _ m e.1 l e.2]
  refine ⟨δ,z,(card_le_univ _).trans ?_,?_⟩
  · have u : S.k+2 ≤ 4 := Nat.add_le_add_right S.small _
    unfold δ
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_option,← sq]
    exact Nat.pow_le_pow_right (by positivity) u
  intro i _ j m k n x l y r d l' r'
  obtain ⟨p,hj⟩ := mem_fiber.mp m
  obtain ⟨q,hk⟩ := mem_fiber.mp n
  have a := (read j p x l).symm.trans ((congrFun (hj.trans hk.symm) (S.color x)).trans
    (read k q x l'))
  exact Prod.ext (same_field (a₀:=s) b r r' d (congrArg Prod.fst a))
    (same_field (a₀:=t) b r r' d (congrArg Prod.snd a))

end
end Voronoi.Copies
