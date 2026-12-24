import Voronoi.Guard.Test

/-!
# Taking one word of cases across all the steps
-/

namespace Voronoi.Guard

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse Nearby
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {N O X Y U V : R3}
variable {K H ξ C c η δ M R τ B : ℝ} {D n m k b q : ℕ} {u v f : ℕ → ℕ}
variable {i j a s l : Finset S.label} {x y : S.label}
variable {A J ρ ζ γ θ α : ℝ}
variable {P : Angles χ} {F : Finset (Finset S.label)}

theorem Test.partition {Λ : (ℕ → ℕ) → Prop} [Costs Λ] {W T : Sample R3 χ → Prop} (next : Test (χ:=χ) J γ ρ W Λ) (m : ℕ)
    (plan : ∀ S, T S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ m ∧ ∀ i ∈ S.M, W (S.piece z i)) :
    Test (χ:=χ) J γ ρ T Λ := by
  obtain ⟨K,b,f,slow,test⟩ := next
  let l := m*b+1
  refine ⟨K,l,_,Costs.mul (Costs.constant (m^l)) slow,?_⟩
  intro q S h A apart
  obtain ⟨β,z,sz,good⟩ := plan S h
  let B := S.M.image z
  let step (c : ↥B) (t : Fin l) (x y : S.label) :=
    ∃ i ∈ A.part t, S.Hit i x y ∧ z i = c.val
  have card : Fintype.card ↥B ≤ m := (Fintype.card_coe B).le.trans sz
  have many : Fintype.card ↥B*b < l := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ card)
  refine Sparse.grow (Sparse.steps (l:=f (levels S.n)) step many ?_ ?_)
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card _))
  · intro x y g t
    obtain ⟨i,hi,w⟩ := g t
    exact ⟨⟨_,mem_image_of_mem z w.mem⟩,i,hi,w,rfl⟩
  intro c u
  obtain ⟨i,hi,e⟩ := mem_image.mp c.property
  let U := fiber S.M z i
  have sub : U ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  let F (x y : S.label) := A.record x y ∧ ∀ t, step c (u t) x y
  by_cases ne : ∃ x y, F x y
  case neg => exact Sparse.empty fun x y g => ne ⟨x,y,g⟩
  obtain ⟨D,ss,r⟩ := keep_subseries (z:=S.d) (K:=K) sub (A.part ∘ u) ne (by
    intro x y g t
    obtain ⟨j,hj,w,d⟩ := g.2 t
    exact ⟨j,hj,mem_fiber.mpr ⟨w.mem,d.trans e.symm⟩,w⟩)
    (fun _ _ lt _ hj _ _ hk _ => A.gaps (u.strictMono lt) _ hj _ hk)
  have d := apart.sub (Z:=D) _ u.strictMono ss
  exact (test q _ (good i hi) (D.take (Nat.le_succ _) le_rfl) (d.take _ _)).mono fun _ _ g =>
    (r g).take _ _

end
end Voronoi.Guard
