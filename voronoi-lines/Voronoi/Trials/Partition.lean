import Voronoi.Trials.Either

/-!
# Selecting one color in a sequence of diameter bands
-/

namespace Voronoi.Trials

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry

theorem Rule.partition (next : Rule μ J γ ρ W) (m : ℕ)
    (plan : ∀ S, T S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ m ∧ ∀ i ∈ S.M, W (S.piece z i)) :
    Rule μ J γ ρ T := by
  obtain ⟨K,b,f,bs,fs,test⟩ := next
  have len := ((Rate.const m).mul bs).add (.const 1)
  refine ⟨K,_,fun h a => m^(m*b h+1)*f h a,len,(len.exp m).rise.mul fs,?_⟩
  intro w q S h A apart
  let l := m*b w+1
  obtain ⟨β,z,sz,good⟩ := plan S h
  let B := S.M.image z
  let step (c : ↥B) (t : Fin l) (x y : S.label) :=
    ∃ i ∈ A.part t, S.Hit i x y ∧ z i = c.val
  have card : Fintype.card ↥B ≤ m := (Fintype.card_coe B).le.trans sz
  have many : Fintype.card ↥B*b w < l := Nat.lt_succ_of_le (Nat.mul_le_mul_right _ card)
  refine Sparse.grow (Sparse.steps (l:=f w (levels S.n)) step many ?_ ?_)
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
  exact (test w q _ (good i hi) (D.take (Nat.le_succ _) le_rfl) (d.take _ _)).mono fun _ _ g =>
    (r g).take _ _

end
end Voronoi.Trials
