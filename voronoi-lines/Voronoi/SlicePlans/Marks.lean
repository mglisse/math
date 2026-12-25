import Voronoi.SlicePlans.Chart

/-!
# Both orders of a marked pair use the same observation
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

variable {C : Readings S b}

theorem chosen (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f)
    (p : ∀ i, Both S f.U s (L z) (H z) (fun j => B j z) (δ e.1) (δ e.2) i (D e i))
    (h : C (δ e.1) = D e) :
    Chosen (plan u v z C) s (L z) (H z) (δ e.1) (δ e.2) (D e) := by
  refine ⟨fun i => (p i).1,fun i => congrArg S.X (congrFun h i),?_⟩
  change Flight f S.L (δ e.1) (δ e.2) (fun i => S.X (C (δ e.1) i)) (fun i => B i z)
  rw [h]
  exact ⟨u.up _,u.up _,fun i => ⟨(p i).2.1.2.1,(p i).2.2.2.1⟩,
    fun _ j t => ⟨(p j).2.1.2.2 _ t,(p j).2.2.2.2 _ t⟩⟩

theorem swapped (u : Slabs S δ E f.U D s L H B r r' k) (m : z ∈ E)
    (y : e ∈ near E z (AffineStars.zone k)) (i : Fin b) :
    Both S f.U s (L z) (H z) (fun j => B j z) (δ e.swap.1) (δ e.swap.2) i (D e.swap i) := by
  rw [u.swap e (mem_near.mp y).last]
  exact (u.pass z m e y i).flip

theorem sign_eq (u : Slabs S δ E f.U D s L H B r r' k) (v : Separates S B f)
    (h : C (δ e.1) = D e) (x : α) :
    (scenes u v z t).side e.1 e.2 x =
      ((plan u v z C).scene t).side (δ e.1) (δ e.2) (δ x) := by
  change LinearSlice.sign f S.L _ _ (S.X (D e t)) _ =
    LinearSlice.sign f S.L _ _ (S.X (C (δ e.1) t)) _
  rw [h]

end
end Voronoi.SlicePlans
