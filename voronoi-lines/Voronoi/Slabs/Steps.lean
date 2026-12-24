import Voronoi.Slabs.Space

/-!
# Increasing the separation without further groups
-/

namespace Voronoi.Slabs

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section


open Timeline Tickets
variable {ι β : Type} {L : Finset ι}
variable {g : ι → ℕ} {a : ι → β} {b : ι → ℝ} {K : ℝ}

theorem Spaced.more (h : Spaced L a g b 10) (k : ℕ) :
    Sight.Select L (2^k) (fun J => Spaced J a g b ((10:ℝ)^(k+1))) := by
  induction k generalizing L with
  | zero =>
    simp only [zero_add,pow_one,pow_zero]
    exact Sight.Select.one h (le_refl 1)
  | succ k ih =>
    rw [pow_succ (2:ℕ),mul_comm (2^k)]
    apply (ih h).next
    intro J w₁ _ u
    let T x := (cl J a x).image g
    let color i := parity (index (T (a i)) (g i))
    apply Sight.select ((card_le_univ (J.image color)).trans (by simp))
    intro I z _ v i m j n r l
    have d := v i m j n
    unfold color at d
    rw [←r] at d
    have p : g i ∈ T (a i) := mem_image_of_mem _ (Tickets.self _ (z m))
    have q : g j ∈ T (a i) := mem_image_of_mem _ (mem_cl.mpr ⟨z n,r.symm⟩)
    obtain ⟨k',w,t,e⟩ := between p q l d
    obtain ⟨s,a₀,rfl⟩ := mem_image.mp w
    obtain ⟨x,y⟩ := mem_cl.mp a₀
    rw [pow_succ _ (k+1),mul_comm _ (10:ℝ),mul_assoc]
    exact (mul_lt_mul_of_pos_left (u (z m) x y.symm t) (by norm_num : (0:ℝ) < 10)).trans
      (h (w₁ x) (w₁ (z n)) (y.trans r) e)

end
end Voronoi.Slabs
