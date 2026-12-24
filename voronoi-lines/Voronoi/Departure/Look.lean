import Voronoi.Departure.Gauge

/-!
# A pair observed near its two designated anchors
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x r w A H K ε δ : ℝ} {X Y O Q N : R3}

open Nearest Height Book
variable {B : Book ι n} {u : Fin n} {U : ι → ι → ℝ}
variable {x₀ y₀ D θ β y : ℝ} {S : ι → Site R3}
variable {C : Gauge}

structure Look (V : Finset ι) (L : ι → Site R3) (Z : ι → R3) (N : R3)
    (a b : ι) (ε : ℝ) (X Q : R3) : Prop where
  height : 0 < z N (X-Q)
  pos : 0 < Polar.slope N (X-Q)
  cap : Polar.slope N (X-Q) ≤ ε
  small : ∀ i, i = a ∨ i = b → dist ((L i).foot X) Q ≤ ε*‖h N (X-Q)‖
  anchor : ∀ i, i = a ∨ i = b → dist ((L i).foot X) (Z i) ≤ ε*‖h N (X-Q)‖
  tie : (L b).score X = (L a).score X
  strict : ∀ i ∈ V, i ≠ a → i ≠ b → (L i).score X < (L a).score X

def Across (V : Finset ι) (L : ι → Site R3) (Z : ι → R3) (N : R3)
    (a b : ι) (ε x y : ℝ) :=
  ∃ X Q, Look V L Z N a b ε X Q ∧ Polar.slope N (X-Q) ∈ Set.Icc x y

def Encoded (V : Finset ι) (L : ι → Site R3) (Z : ι → R3) (f : Frame R3)
    (a b : ι) (ε x y : ℝ) :=
  ∃ X Q, Look V L Z f.N a b ε X Q ∧ Polar.slope f.N (X-Q) ∈ Set.Icc x y ∧
    ‖Polar.ray f.N (X-Q)-f.T‖ < ε

namespace Look
variable (v : Look V L Z N a b ε X Q)
include v

theorem flip : Look V L Z N b a ε X Q :=
  ⟨v.height,v.pos,v.cap,fun _ e => v.small _ e.symm,fun _ e => v.anchor _ e.symm,
    v.tie.symm,fun _ m p q => (v.strict _ m q p).trans_eq v.tie.symm⟩

theorem face (same : ∀ i, (L i).Same (S i)) : Look V S Z N a b ε X Q := by
  refine ⟨v.height,v.pos,v.cap,?_,?_,?_,?_⟩
  · intro i e
    rw [(same i).foot]
    exact v.small i e
  · intro i e
    rw [(same i).foot]
    exact v.anchor i e
  · rw [(same b).score,(same a).score,v.tie]
  · intro i m p q
    rw [(same i).score,(same a).score]
    exact v.strict i m p q

theorem spot : Spot ∅ L N a b ε X Q :=
  ⟨v.height,v.pos,v.cap,v.small,by simp,v.tie,by simp⟩

end Look

namespace Encoded

theorem flip (v : Encoded V L Z f a b ε x y) : Encoded V L Z f b a ε x y := by
  obtain ⟨X,Q,e,w⟩ := v
  exact ⟨X,Q,e.flip,w⟩

theorem face (v : Encoded V L Z f a b ε x y) (same : ∀ i, (L i).Same (S i)) :
    Encoded V S Z f a b ε x y := by
  obtain ⟨X,Q,e,w⟩ := v
  exact ⟨X,Q,e.face same,w⟩

variable (v : Encoded V L Z f a b C.ε x y)
include v

theorem tilt : |inner ℝ (L a).u f.N| ≤ 2*y := by
  obtain ⟨_,_,u,h,_⟩ := v
  linarith only [h.2,u.spot.tilt f.normN (by linarith only [C.tiny]) (i:=a) (.inl rfl)]

theorem axis (front : 0 ≤ inner ℝ (L a).u f.e)
    (earlier : |inner ℝ (L a).u f.N| ≤ C.ε*(x/32)) :
    ‖(L a).u-f.e‖ ≤ accuracy := by
  obtain ⟨_,_,u,h,m⟩ := v
  exact (u.spot.axis C.pos C.tiny m (.inl rfl) front (by
    linarith only [earlier,mul_le_mul_of_nonneg_left h.1 C.pos.le,mul_pos C.pos u.pos])).trans C.axis

end Encoded

end
end Voronoi.Departure
