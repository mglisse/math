import Voronoi.Homogeneous.Sides

/-!
# One layer pattern per side with bounded loss in edge density
-/

namespace Voronoi.Homogeneous

open Finset
open scoped Classical
noncomputable section

variable {α β ι : Type} {S T E F : Finset α} {R P : α → α → Prop}
variable {W J : Finset ι} {C : ι → α → α → Prop}
variable {m n h d b k i : ℕ} {a : Bool} {v : α → β} {V : Bool → α → β}
variable {e f g x y z : α}
variable {A : Bool → ι → α → α → Prop} {U : Bool → α → Finset α}
variable {L : Bool → Finset ι}

/-- Start with a graph of density greater than `loss b d`. After splitting
vertices and keeping a subset of the edges we have density greater than `d`.
The two layer masks are shared over the whole graph. -/
theorem common (V : Bool → α → β) (p : ∀ a i, i ∈ W → Strict E (A a i))
    (hw : W.card ≤ b) (sz : loss b d * vertices V E < E.card) :
    ∃ (F : Finset α) (U : Bool → α → Finset α) (L : Bool → Finset ι),
      Split V E F A W U L ∧ d * vertices U F < F.card := by
  obtain ⟨G,s,U,t,k,q⟩ := both V p hw (blockSize b d)
  obtain ⟨F,u,l,L,r⟩ := select t s hw (enough sz k q)
  exact ⟨F,U,L,r,(Nat.mul_le_mul_left d (vertices_mono U u)).trans_lt l⟩

theorem Split.same (p : Split V E F A W U L) (m : e ∈ F) (n : f ∈ F)
    (r : U a e = U a f) (ne : e ≠ f) {i : ι} (w : i ∈ W) :
    i ∈ L a ↔ A a i e f ∨ A a i f e := by
  have t := p.pattern m a
  have u := p.mem m a
  have v : f ∈ U a e := by rw [r]; exact p.mem n a
  refine ⟨fun l => t.chain l u v ne,fun q => ?_⟩
  by_contra x
  exact q.elim (t.anti w x u v ne) (t.anti w x v u ne.symm)

theorem loss_formula (b d : ℕ) :
    loss b d = 2 * (4 * (2^b*2^b*d)+1)^(2^b) := rfl

end
end Voronoi.Homogeneous
