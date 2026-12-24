import Voronoi.Axial.Coded
import Voronoi.Exponent.Codes

/-!
# The count on a sublist with a common frame
-/

namespace Voronoi.Axial

open Exponent Exponent.Nearest Exponent.Height
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {N O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}
variable {l₁ z₁ : Fin m → ℝ} {S : ι → Site R3} {G : ι → ι → Prop}
variable {p : Parameters}

open Finset Exponent.Count

def Directions (V : Finset ι) (L : ι → Site R3) :=
  ∀ ⦃i j⦄, i ∈ V → j ∈ V → i ≠ j → (L i).u ≠ (L j).u ∧ (L i).u ≠ -(L j).u

theorem Directions.faces (D : Directions V L) (f : Frame R3)
    (mi : i ∈ V) (mj : j ∈ V) (ne : i ≠ j) :
    ((L i).face f.e).u ≠ ((L j).face f.e).u := by
  obtain ⟨a,b⟩ := D mi mj ne
  rcases ((L i).face_same f.e).2 with e|e <;> rcases ((L j).face_same f.e).2 with u|u <;>
    rw [e,u]
  · exact a
  · exact b
  · intro h
    exact b (by rw [← h,neg_neg])
  · exact fun h => a (neg_injective h)

theorem framed (I : Intervals p l₀ z₀) (D : Directions V L)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (t : Fin (p.steps+1) ↪o Fin n)
    (obs : ∀ e ∈ E, ∀ k, Coded V L f e.1 e.2 p.ε (l₀ (t k)) (z₀ (t k))) :
    E.card ≤ 12 * V.card := by
  by_cases ne : E.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ne,Finset.card_empty]
    exact Nat.zero_le _
  let G (x y : ι) := (x,y) ∈ E ∨ (y,x) ∈ E
  let U := V.filter (fun x => ∃ y, G x y)
  let S := fun i => (L i).face f.e
  have sm : U ⊆ V := filter_subset _ _
  have sub : E ⊆ U ×ˢ U := by
    rintro ⟨x,y⟩ h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (ends h)).1,y,.inl h⟩,
      mem_filter.mpr ⟨(mem_product.mp (ends h)).2,x,.inr h⟩⟩
  have non ⦃a b⦄ (e : G a b) : a ≠ b :=
    e.elim (fun h => diff _ h) (fun h => Ne.symm (diff _ h))
  have see ⦃a b⦄ (e : G a b) (k) : Coded V S f a b p.ε (l₀ (t k)) (z₀ (t k)) := by
    have d : Coded V L f a b p.ε (l₀ (t k)) (z₀ (t k)) :=
      e.elim (fun h => obs _ h k) (fun h => (obs _ h k).flip)
    exact d.face (fun i => (L i).face_same _)
  let l := l₀ ∘ tail t
  let z := z₀ ∘ tail t
  have size (k : Fin p.steps) : l k ≤ 1 := by
    obtain ⟨e,he⟩ := ne
    exact (obs e he k.succ).size
  have win := (I.sub (tail t)).windows size
  have old {a b} (e : G a b) (k : Fin p.steps) :
      |inner ℝ (S a).u f.N| ≤ p.ε*(4*(l k/16)) :=
    (see e 0).tilt.trans (I.earlier (first_tail t k))
  have graph : Graph U G S f (fun k => l k/16) (fun k => p.D*z k) p.δ := by
    refine ⟨fun _ h => non h rfl,fun _ _ h => Or.symm h,
      fun _ _ i j => D.faces f (sm i) (sm j),?_,?_,?_⟩
    · intro a ha
      obtain ⟨b,e⟩ := (mem_filter.mp ha).2
      let k : Fin p.steps := ⟨0,p.many⟩
      exact (see e k.succ).axis ((L a).face_pos _) (old e k)
    · intro k a ha
      obtain ⟨b,e⟩ := (mem_filter.mp ha).2
      have pos : 0 < l k := I.pos _
      exact (old e k).trans (mul_le_mul_of_nonneg_right p.le (by positivity))
    · intro a b c d ma mb mc md ab cb cd ac bd ad k
      exact (see ab k.succ).test (sm ma) (sm mb) (sm mc) (sm md) ac (non cb).symm ad bd
  exact (graph.edges p.set win le_rfl sub (fun _ h => .inl h)).trans
    (Nat.mul_le_mul_left _ (card_le_card sm))

end
end Voronoi.Axial
