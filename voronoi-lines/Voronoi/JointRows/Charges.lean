import Voronoi.JointRows.Lift
import Voronoi.Joint.Edge

/-!
# Charging both sides of a matching
-/

namespace Voronoi.JointRows

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space Joint Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open Joint.Family

variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)}
variable {A : β → Finset ι} {P : α → Finset ι} {e : γ × γ}
variable [Fintype ι] [LinearOrder ι]

variable {G : Type} [AddCommGroup G] [Fintype G]
variable [Fintype α] [Fintype β] [Nonempty ι]

theorem duplicated (s : f.Select d A P) (test : Test f b copies C)
    (g : β ↪ G) (size : Fintype.card (Site α G) ≤ 2^h)
    (card : Fintype.card ι ≤ 2^h) (r : ℕ) :
    weight A ≤ payment b r h * (Fintype.card β + C * (2 * weight P)) := by
  let name := Function.extend (f.edge g) Prod.fst (fun _ => f.row (Classical.arbitrary ι))
  have exact_name (z) : name (f.edge g z) = z.1 := (f.edge_inj g).extend_apply _ _ _
  have x := JointRows.count (f.matching g exact_name) s test size card r
  have num : (∑ e ∈ univ.image (f.edge g), (A (name e)).card) =
      Fintype.card G * weight A := by
    rw [sum_image (f.edge_inj g).injOn,Fintype.sum_prod_type]
    simp [exact_name,weight,mul_sum]
  have mass : weight (P ∘ (forget : Site α G → α)) = Fintype.card G * (2 * weight P) := by
    simp only [weight,Site,Fintype.sum_prod_type,Function.comp_apply,forget,
      sum_const,card_univ,nsmul_eq_mul,Fintype.card_bool,Nat.cast_id,← mul_sum]
    ring
  rw [num,mass,card_image_of_injective _ (f.edge_inj g),card_univ,
    Fintype.card_prod] at x
  exact Nat.le_of_mul_le_mul_left (x.trans_eq (by ring)) (Fintype.card_pos (α:=G))

theorem selection (s : f.Select d A P) (test : Test f b copies C)
    (verts : Fintype.card α ≤ 2^h) (rows : Fintype.card β ≤ 2^h)
    (card : Fintype.card ι ≤ 2^h) (r : ℕ) :
    weight A ≤ payment b r (2*h+2) * (Fintype.card β + C * (2 * weight P)) := by
  let G := ZMod (Fintype.card β+1)
  have size : Fintype.card β ≤ Fintype.card G := by simp [G,ZMod.card]
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le size
  refine duplicated s test g ?_ (card.trans (Nat.pow_le_pow_right (by decide) (by omega))) r
  have k : Fintype.card G ≤ 2 * 2^h := by
    rw [show Fintype.card G = _ from ZMod.card _]
    have : 1 ≤ 2^h := Nat.one_le_two_pow
    omega
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool]
  refine le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul verts k)) ?_
  rw [pow_add,mul_comm 2 h,pow_mul]
  exact le_of_eq (by ring)

end
end Voronoi.JointRows
