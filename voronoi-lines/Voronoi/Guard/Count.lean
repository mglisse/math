import Voronoi.Guard.Order

/-!
# Using common orders and paired orders in different parts of a partition
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}
variable {z : Finset S.label → R3} {g : Finset S.label → Finset S.label}
variable {L : Finset (R3 × ℝ)} {𝒢 : Anchors.Grid L} {w : R3 × ℝ → ℕ}
variable {E : Finset (S.label × S.label)} {T : ℝ}

open Repetition
variable {Q W U₀ : Sample R3 χ → Prop}

theorem Bound.of_feasible (a : Feasible (χ:=χ) 0 (fun _ => Q)) : Bound (χ:=χ) Q := by
  obtain ⟨B,f,p,posf,t⟩ := a
  refine ⟨_,Small.costs ((Slow.const B).mul p.fee),?_⟩
  intro S w
  have b := (t (levels S.n) S rfl w).count (posf _) S.small S.s.size
  exact b.trans_eq (by ring)

/-- Use a specified function of the level, so that one can track the
cost of a partition uniformly in an extra parameter. -/
def Pays (Q : Sample R3 χ → Prop) (f : ℕ → ℕ) :=
  ∀ S, Q S → S.M.card ≤ (Count.support S.M).card * f (levels S.n)

theorem Pays.either {g : ℕ → ℕ} (h : Pays Q f) (v : Pays W g) :
    Pays (fun S => Q S ∨ W S) (fun l => f l + g l) := by
  rintro S (p|p)
  · exact (h S p).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
  exact (v S p).trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))

theorem Pays.layers (h : Pays W f) (u : ℕ → ℕ)
    (plan : ∀ S, Q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ u (levels S.n) ∧ ∀ i ∈ S.M, W (S.piece z i)) : Pays Q (fun l => u l * f l) := by
  intro S p
  obtain ⟨β,z,sz,good⟩ := plan S p
  let B := S.M.image z
  let A (t : β) := S.M.filter fun j => z j = t
  have c : S.M.card = ∑ t ∈ B, (A t).card :=
    card_eq_sum_card_fiberwise (f:=z) (fun _ m => mem_image_of_mem z m)
  have pay (t) (l : t ∈ B) :
      (A t).card ≤ (Count.support S.M).card * f (levels S.n) := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp l
    have sub : (S.piece z i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
    exact (h _ (good i m)).trans (Nat.mul_le_mul_right _ (card_le_card (support_mono sub)))
  have l := sum_le_sum pay
  rw [sum_const,smul_eq_mul] at l
  exact c.le.trans (l.trans ((Nat.mul_le_mul_right _ sz).trans_eq (by ring)))

instance : Costs Small where
  constant := Small.const
  add := Small.add
  mul := Small.mul
  repetition := Small.price

theorem Bound.classical_rate (a : Bound (χ:=χ) Q (Agreement.Bound 1)) : Bound (χ:=χ) Q := by
  obtain ⟨f,s,h⟩ := a
  exact ⟨f,s.small,h⟩

variable {Λ : (ℕ → ℕ) → Prop} [Costs Λ]

theorem Bound.from_feasible (a : Feasible (χ:=χ) 0 (fun _ => Q) Λ) : Bound (χ:=χ) Q Λ := by
  obtain ⟨B,f,p,posf,t⟩ := a
  refine ⟨_,Costs.mul (Costs.constant B) (Costs.fee p),?_⟩
  intro S w
  have b := (t (levels S.n) S rfl w).count (posf _) S.small S.s.size
  exact b.trans_eq (by ring)

theorem Bound.either (a : Bound (χ:=χ) Q Λ) (b : Bound (χ:=χ) W Λ) : Bound (χ:=χ) (fun S => Q S ∨ W S) Λ := by
  obtain ⟨f,s,h⟩ := a
  obtain ⟨g,t,v⟩ := b
  exact ⟨_,Costs.add s t,Pays.either (f:=f) (g:=g) h v⟩

theorem Bound.layers (a : Bound (χ:=χ) W Λ) (g : Λ u)
    (plan : ∀ S, Q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ u (levels S.n) ∧ ∀ i ∈ S.M, W (S.piece z i)) : Bound (χ:=χ) Q Λ := by
  obtain ⟨f,s,h⟩ := a
  exact ⟨_,Costs.mul g s,Pays.layers (f:=f) h u plan⟩

theorem Bound.partition (a : Bound (χ:=χ) W Λ) (b : ℕ)
    (plan : ∀ S, Q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ b ∧ ∀ i ∈ S.M, W (S.piece z i)) : Bound (χ:=χ) Q Λ :=
  a.layers (Costs.constant b) plan

theorem Bound.split (a : Bound (χ:=χ) W Λ) (b : Bound (χ:=χ) U₀ Λ)
    (plan : ∀ S, Q S → ∃ z : Finset S.label → Bool, ∀ i ∈ S.M, W (S.piece z i) ∨ U₀ (S.piece z i)) :
    Bound (χ:=χ) Q Λ := by
  refine (a.either b).partition 2 ?_
  intro S p
  obtain ⟨z,g⟩ := plan S p
  exact ⟨Bool,z,(card_le_univ _).trans (by decide),g⟩

end
end Voronoi.Guard
