import Voronoi.CylinderTest.Edges

/-!
# Reference observations and strict observations
-/

namespace Voronoi.CylinderTest

open Finset Exponent Exponent.Nearest Departure Reach Cylinder
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L L' : ι → Site R3} {C : Gauge}
variable {n m q l D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {r S A B ε θ : ℝ} {X Y O Q N T : R3}

open Exponent.Count

/-- All tests of an observation use the same frame. The points
realizing the strict wins may depend on the test. -/
structure Coded (D : ℕ) (V : Finset ι) (L : ι → Site R3) (O : R3)
    (g : Fin n → Frame R3) (S : ℝ) (i j : ι) (ε : ℝ) (l₀ z₀ : Fin n → ℝ) : Prop where
  ref : ∀ k, Code ∅ L O (g k) S i j ε (l₀ k) (z₀ k)
  tests : ∀ U ⊆ V, U.card ≤ 4 → i ∈ U → j ∈ U →
    Usually D (fun k => Code U L O (g k) S i j ε (l₀ k) (z₀ k))

variable {r₀ : Fin n → Frame R3}

theorem Coded.flip (h : Coded D V L O r₀ S i j ε l₀ z₀) :
    Coded D V L O r₀ S j i ε l₀ z₀ :=
  ⟨fun _ => (h.ref _).flip,fun _ u c l r => (h.tests _ u c r l).imp fun _ v => v.flip⟩

theorem Coded.take (h : Coded D V L O r₀ S i j ε l₀ z₀)
    (e : Fin m ↪o Fin n) (eq : ∀ k, r₀ (e k) = f) :
    Coded D V L O (fun _ => f) S i j ε (l₀ ∘ e) (z₀ ∘ e) := by
  refine ⟨fun k => (eq k) ▸ h.ref (e k),fun U s c l r => ?_⟩
  exact ((h.tests _ s c l r).sub e.injective).imp fun k v => (eq k) ▸ v

theorem framed (I : Bands C l₀ z₀) (ang : Axial.Directions V L)
    (ends : E ⊆ V ×ˢ V) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (t : Fin (rows D+1) ↪o Fin n)
    (obs : ∀ e ∈ E, Coded D V L O (fun _ => f) S e.1 e.2 C.ε (l₀ ∘ t) (z₀ ∘ t)) :
    E.card ≤ 12 * V.card := by
  let G (x y : ι) := (x,y) ∈ E ∨ (y,x) ∈ E
  let U := V.filter (fun x => ∃ y, G x y)
  let L' := fun i => (L i).face f.e
  have sm : U ⊆ V := filter_subset _ _
  have sub : E ⊆ U ×ˢ U := by
    rintro ⟨x,y⟩ h
    exact mem_product.mpr ⟨mem_filter.mpr ⟨(mem_product.mp (ends h)).1,y,.inl h⟩,
      mem_filter.mpr ⟨(mem_product.mp (ends h)).2,x,.inr h⟩⟩
  have seen ⦃a b⦄ (e : G a b) : Coded D V L O (fun _ => f) S a b C.ε (l₀ ∘ t) (z₀ ∘ t) :=
    e.elim (fun h => obs _ h) (fun h => (obs _ h).flip)
  have see ⦃a b⦄ (e : G a b) (k) : Code ∅ L' O f S a b C.ε (l₀ (t k)) (z₀ (t k)) :=
    ((seen e).ref k).face (fun i => (L i).face_same _)
  let l := l₀ ∘ tail t
  let z := z₀ ∘ tail t
  have old {a b} (e : G a b) (k : Fin (rows D)) :
      |inner ℝ (L' a).u f.N| ≤ C.ε*(l k/32) :=
    (see e 0).tilt.trans (I.first (first_tail t k))
  have chart : Chart U L' f (fun k => l k/32) (fun k => C.D*z k) := by
    refine ⟨⟨(I.sub (tail t)).spans,(I.sub (tail t)).room⟩,fun _ => I.high _,
      fun _ _ i j => ang.faces f (sm i) (sm j),?_,?_⟩
    · intro a ha
      obtain ⟨b,e⟩ := (mem_filter.mp ha).2
      let k : Fin (rows D) := ⟨0,rows_pos D⟩
      exact (see e k.succ).axis ((L a).face_pos _) (old e k)
    · intro k a ha
      obtain ⟨b,e⟩ := (mem_filter.mp ha).2
      have pos : 0 < l k := I.pos _
      exact (old e k).trans (mul_le_mul_of_nonneg_right
        (by linarith only [angle C,C.pos]) (by positivity))
  refine (edges (D:=D) (S:=2*S) (O:=O) chart le_rfl sub diff ?_).trans
    (Nat.mul_le_mul_left _ (card_le_card sm))
  intro i j e W s c u v
  have p := (seen e).tests W (s.trans sm) c u v
  refine (p.sub (f:=Fin.succ) (Fin.succ_injective _)).imp fun k h => ?_
  exact (h.face (L':=L') (fun i => (L i).face_same _)).event (Subset.refl _)

end
end Voronoi.CylinderTest
