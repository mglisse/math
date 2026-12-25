import Voronoi.LocalWindows.Word

/-!
# Access to a full group of occurrences
-/

namespace Voronoi.LocalWindows

open Finset Timeline RankWords Endpoint
open scoped Classical
noncomputable section

variable {α β γ ι : Type} [LinearOrder ι]
variable {A : γ → Finset ι} {E : Finset γ} {f : γ → α × α} {P : α → Finset ι}
variable {p q s : Finset ι} {t v : ι}
variable {i j k L b D N M C : ℕ} {z w : Word k} {Q : ℕ → Finset (Word k)}
variable {r u : Fin (k+1) → ι} {x : Fin L → ι}
variable {U : α → Finset (Word k)} {Z : Type} [Fintype Z]
variable {e : Z → γ} {X : Fin b → Z → ι} {V : Bool → Z → β}

theorem access (test : Rule k L C M) (l : 1 < L) (size : ∀ a, width (P a) ≤ M)
    (d : Paid f A P E) :
    ∃ U : α → Finset (Word k), Cost U P C ∧
      ∀ e ∈ E, ∀ x : Fin L → ι, StrictMono x → (∀ i, x i ∈ A e) → Access U P f e x := by
  obtain ⟨Q,p,r⟩ := test
  refine ⟨fun a => Q (width (P a)),?_,?_⟩
  · intro a
    exact (p _).trans ((Nat.mul_le_mul_left C (width_size _)).trans_eq (by ring))
  intro e m x h v
  obtain ⟨l₁,l₂⟩ := ranked (d _ m).1 h v l
  obtain ⟨r₁,r₂⟩ := ranked (d _ m).2 h v l
  obtain ⟨u,i,w,j,t⟩ := r (size _) (size _) l₁ r₁ l₂ r₂
  obtain ⟨c,a,b⟩ := samples (by omega) h t
  refine ⟨c,fun a => if a then w else u,?_⟩
  intro s
  cases s
  · exact ⟨i,a⟩
  exact ⟨j,b⟩

omit [LinearOrder ι] in
theorem vertices [Fintype α] (c : Cost U P C) (a : Z → α) (w : Z → Word k)
    (p : ∀ z, w z ∈ U (a z)) :
    (univ.image fun z => (a z,w z)).card ≤ 4*C*weight P := by
  let S := univ.sigma U
  have sub : (univ.image fun z => (a z,w z)) ⊆ S.image (fun z => (z.1,z.2)) := by
    intro x h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨⟨a z,w z⟩,mem_sigma.mpr ⟨mem_univ _,p z⟩,rfl⟩
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  unfold S
  rw [card_sigma,weight,mul_sum]
  exact sum_le_sum fun i _ => c i

end
end Voronoi.LocalWindows
