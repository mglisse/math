import Voronoi.Cylinder.Read

/-!
# Using the first observation to bound the tilt of every direction
-/

namespace Voronoi.Cylinder

open Finset Exponent Departure Reach
open Axial (view)
open Nearest Height
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {Z : ι → R3} 
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M S ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {G : ι → ι → Prop} {u₀ v₀ : Fin n}

open Exponent.Count

theorem framed (I : Bands C l₀ z₀) (D : Axial.Directions V L)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (t : Fin (frameSteps+1) ↪o Fin n)
    (obs : ∀ e ∈ E, ∀ k, Code V L O f S e.1 e.2 C.ε (l₀ (t k)) (z₀ (t k))) :
    E.card ≤ 12 * V.card := by
  let G (x y : ι) := (x,y) ∈ E ∨ (y,x) ∈ E
  let U := V.filter (fun x => ∃ y, G x y)
  let L' := fun i => (L i).face f.e
  have sm : U ⊆ V := filter_subset _ _
  have sub : E ⊆ U ×ˢ U := by
    rintro ⟨x,y⟩ h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (ends h)).1,y,.inl h⟩,
      mem_filter.mpr ⟨(mem_product.mp (ends h)).2,x,.inr h⟩⟩
  have see ⦃a b⦄ (e : G a b) (k) :
      Code V L' O f S a b C.ε (l₀ (t k)) (z₀ (t k)) := by
    have d : Code V L O f S a b C.ε (l₀ (t k)) (z₀ (t k)) :=
      e.elim (fun h => obs _ h k) (fun h => (obs _ h k).flip)
    exact d.face (fun i => (L i).face_same _)
  let l := l₀ ∘ tail t
  let z := z₀ ∘ tail t
  have old {a b} (e : G a b) (k : Fin frameSteps) :
      |inner ℝ (L' a).u f.N| ≤ C.ε*(l k/32) :=
    (see e 0).tilt.trans (I.first (first_tail t k))
  have chart : Chart U L' f (fun k => l k/32) (fun k => C.D*z k) := by
    refine ⟨⟨(I.sub (tail t)).spans,(I.sub (tail t)).room⟩,fun _ => I.high _,
      fun _ _ i j => D.faces f (sm i) (sm j),?_,?_⟩
    · intro a ha
      obtain ⟨b,e⟩ := (mem_filter.mp ha).2
      let k : Fin frameSteps := ⟨0,frameSteps_pos⟩
      exact (see e k.succ).axis ((L a).face_pos _) (old e k)
    · intro k a ha
      obtain ⟨b,e⟩ := (mem_filter.mp ha).2
      have pos : 0 < l k := I.pos _
      exact (old e k).trans (mul_le_mul_of_nonneg_right
        (by linarith only [angle C,C.pos]) (by positivity))
  exact (chart.edges (S:=2*S) (O:=O) le_rfl sub diff
    (fun _ _ h k => (see h k.succ).event sm)).trans (Nat.mul_le_mul_left _ (card_le_card sm))

end
end Voronoi.Cylinder
