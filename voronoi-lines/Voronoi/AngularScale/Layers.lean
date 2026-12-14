import Voronoi.AngularScale.Ranked

/-!
# A constant number of layers suffices without an offset rank partition
-/

namespace Voronoi.AngularScale

open Finset Exponent Exponent.Count Exponent.Nearest Angular AngularCount
open scoped Classical
noncomputable section

variable {E α : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m n q B : ℕ} {a b c d i j h l y z : α} {F G : α → α → Prop}
variable {V : Finset α} {left : α → Prop} {L : α → Site E} {f : Frame E}
variable {ε K θ r x t : ℝ} {H X w : α → α → ℝ} {T : Fin m → ℝ}
variable {o W : ℝ} {ω : Fin m → ℝ}

def layers (n : ℕ) := Fintype.card Letter * (2*(2*n+1)) + 1
def cost (m : ℕ) := 3 + Fintype.card Letter^m * 33

variable [Fintype α] [DecidableEq α]

theorem on_layers (s : Run F f L ε K T n) (g : Scale ε K)
    (many : layers n ≤ m) (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (off : ∀ ⦃x y⦄, F x y → ‖(L x).p‖ ≤ ‖(L y).p‖) :
    Sparse univ F q (cost m) := by
  let A x y := F x y ∧ ‖(L y).p‖ ≤ 2*‖(L x).p‖
  let B x y := F x y ∧ 2*‖(L x).p‖ < ‖(L y).p‖
  have big : 2*n+1 ≤ m := by
    have d : 1 ≤ Fintype.card Letter := Fintype.card_pos
    unfold layers at many
    have := Nat.mul_le_mul_right (2*(2*n+1)) d
    omega
  have a : Sparse univ A q 3 :=
    comparable (s.restrict (OrderEmbedding.ofStrictMono (fun i : Fin m => i) strictMono_id) (G:=A) fun _ _ e => e.1) g big
      (fun _ _ e => lr e.1) (fun _ _ e => ⟨off e.1,e.2⟩)
  have b : Sparse univ B q (Fintype.card Letter^m * 33) := by
    refine Sparse.steps (fun u i x y => Has f L (T i) u x y) many
      (fun x y _ i => letter f L (T i) x y) ?_
    intro u t
    let D x y := B x y ∧ ∀ k, Has f L (T (t k)) u x y
    have r := s.restrict t (G:=D) (fun _ _ e => e.1.1)
    obtain ⟨w,ω,v⟩ := launched r g (by omega) (by omega)
      (fun _ _ e => e.1.2) u (fun _ _ e => e.2)
    exact weighted r v g le_rfl (fun _ _ e => lr e.1.1)
  exact (a.union b).mono fun _ _ e =>
    (le_or_gt _ _).imp (fun d => ⟨e,d⟩) (fun d => ⟨e,d⟩)

end
end Voronoi.AngularScale
