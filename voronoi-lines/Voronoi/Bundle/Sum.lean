import Voronoi.Guard.Count

/-!
# Splitting the marks with bounded multiplicity on the supporting pairs
-/

namespace Voronoi.Bundle

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N T X Y U V : R3} {a b d m r s c θ τ ε δ σ h A B C D E H K M R : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {f : ℕ → ℕ} {w : Finset S.label → ℝ}

variable {α β : Type} [LinearOrder α]

/-- Count a pair once for each part in which it actually occurs. -/
theorem sum_support [DecidableEq β] (M : Finset (Finset α)) (z : Finset α → β) :
    ∑ t ∈ M.image z, (Count.support (M.filter (z · = t))).card =
    ∑ e ∈ Count.support M, ((occurrences M e).image z).card := by
  let A (t : β) := M.filter (z · = t)
  let E := Count.support M
  have one (t : β) : Count.support (A t) =
      E.filter (fun e => t ∈ (occurrences M e).image z) := by
    ext e
    constructor
    · intro h
      obtain ⟨i,u,v⟩ := mem_biUnion.mp h
      obtain ⟨m,c⟩ := mem_filter.mp u
      exact mem_filter.mpr ⟨support_mono (filter_subset _ M) h,
        mem_image.mpr ⟨i,mem_occurrences.mpr ⟨m,v⟩,c⟩⟩
    intro h
    obtain ⟨i,u,c⟩ := mem_image.mp (mem_filter.mp h).2
    obtain ⟨m,v⟩ := mem_occurrences.mp u
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨m,c⟩,v⟩
  have two (e : α × α) : (M.image z).filter (· ∈ (occurrences M e).image z) =
      (occurrences M e).image z := by
    exact filter_mem_eq_inter.trans (inter_eq_right.mpr (image_mono z (filter_subset _ _)))
  change (∑ t ∈ M.image z, (Count.support (A t)).card) = _
  simp_rw [one,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← card_filter,two]

/-- The number of parts can be unbounded. Only the number of parts
touching a given pair must be uniformly bounded. -/
theorem parts {Q W : Sample R3 χ → Prop} (a : Guard.Bound (χ:=χ) W) (b : ℕ)
    (plan : ∀ (S : Sample R3 χ), Q S → ∃ (β : Type) (z : Finset S.label → β),
      (∀ e ∈ Count.support S.M, ((occurrences S.M e).image z).card ≤ b) ∧
      ∀ i ∈ S.M, W (S.piece z i)) : Guard.Bound (χ:=χ) Q := by
  obtain ⟨f,s,h⟩ := a
  refine ⟨_,(Repetition.Small.const b).mul s,?_⟩
  intro S p
  obtain ⟨β,z,sz,good⟩ := plan S p
  let A (t : β) := S.M.filter fun j => z j = t
  have c : S.M.card = ∑ t ∈ S.M.image z, (A t).card :=
    card_eq_sum_card_fiberwise (f:=z) (fun _ m => mem_image_of_mem z m)
  have pay (t) (l : t ∈ S.M.image z) :
      (A t).card ≤ (Count.support (A t)).card * f (levels S.n) := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp l
    exact h _ (good i m)
  have l := sum_le_sum pay
  rw [← sum_mul] at l
  have u := sum_le_sum sz
  rw [← sum_support,sum_const,smul_eq_mul] at u
  exact c.le.trans (l.trans ((Nat.mul_le_mul_right _ u).trans_eq (by ring)))

end
end Voronoi.Bundle
