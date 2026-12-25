import Voronoi.SlicePlans.Marks

/-!
# All pairs of edges in a neighborhood satisfy the sign checks
-/

namespace Voronoi.SlicePlans

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {α : Type} {δ : α → S.label}
variable {E T : Finset (α × α)} {e g z : α × α}
variable {L H : α × α → Fin b → ℝ} {B : Fin b → α × α → ℝ}
variable {D : α × α → Fin b → Finset S.label} {t : Fin b}
variable {f : View}

/-- The order test is strict. If the starting lines coincide the
test is empty. Otherwise a single auxiliary plan can prescribe the
marks of these two actual edges, irrespective of all other copies. -/
theorem check (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f) (m : z ∈ E)
    {a c : Fin (S.k+2)} (diff : a ≠ c) (paths : Paths n)
    (x : S.color (δ e.1) = a ∧ S.color (δ e.2) = c)
    (y : S.color (δ g.1) = a ∧ S.color (δ g.2) = c)
    (p : ∀ i, Both S f.U s (L z) (H z) (fun j => B j z) (δ e.1) (δ e.2) i (D e i))
    (q : ∀ i, Both S f.U s (L z) (H z) (fun j => B j z) (δ g.1) (δ g.2) i (D g i)) :
    Reach.Usually (loss d n) (fun t => (scenes u v z t).check e.1 e.2 g.1 g.2) := by
  by_cases h : δ g.1 = δ e.1
  · have eq (t) : (scenes u v z t).r g.1 = (scenes u v z t).r e.1 :=
      congrArg ((plan u v z (fun _ _ => ∅)).scene t).r h
    simp [Reach.Usually,WeakOrder.Sketch.check,eq]
  let C : Readings S b := fun i => if i = δ e.1 then D e else D g
  have he : C (δ e.1) = D e := if_pos rfl
  have hg : C (δ g.1) = D g := if_neg h
  let G (i j : S.label) := (i = δ e.1 ∧ j = δ e.2) ∨ (i = δ g.1 ∧ j = δ g.2)
  have roles : RoleGraph S G a c := by
    refine ⟨diff,?_⟩
    rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact x
    exact y
  have ch : ∀ ⦃i j⦄, G i j → ∃ w, Chosen (plan u v z C) s (L z) (H z) i j w := by
    rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact ⟨_,chosen u v p he⟩
    exact ⟨_,chosen u v q hg⟩
  have o := Flow.checks roles paths u.up (u.ord z m) ch
  have j := @o (δ e.1) (δ e.2) (δ g.1) (δ g.2) (.inl ⟨rfl,rfl⟩) (.inr ⟨rfl,rfl⟩)
  refine j.imp fun t l => ?_
  unfold WeakOrder.Sketch.check
  rw [sign_eq u v he,sign_eq u v he,sign_eq u v hg]
  exact l

end
end Voronoi.SlicePlans
