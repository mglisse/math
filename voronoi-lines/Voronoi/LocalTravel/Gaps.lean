import Voronoi.LocalTravel.Marks

/-!
# All earlier contacts are behind the later front
-/

namespace Voronoi.LocalTravel

open Finset Exponent Exponent.Count Nearest Travel Synchrony OffsetOrder OffsetWalks LocalPlanes
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {F : S.label → S.label → Prop} {U V N X : R3} {b n m k l h J q : ℕ}
variable {i j : Fin n} {a a' : Bool} {E : Finset (S.label × S.label)}
variable {e f g : S.label × S.label} {r r' : Fin (S.k+2)} {σ : Bool → Bool}
variable {R : Ribbon.Rows S F n} {D : Fin n → Edges F → ℝ} {w : Fin b → Fin n}

theorem ordered (p : SetUp S σ F R D) (t : Test S V)
    (w₀ : Spaced w (hops k)) {i j : Fin b} (m : i < j)
    (u : e ∈ near (edges F) g (AffineStars.zone k)) (v : f ∈ near (edges F) g (AffineStars.zone k))
    (a a' : Bool) :
    Travel.read V (σ a') (S.Q (mark R w e i) (ends a e)) <
      Travel.read V (σ a') (S.Q (mark R w f j) (ends a' f)) := by
  have y := mem_edges.mp (mem_near.mp u).last
  have z := mem_edges.mp (mem_near.mp v).last
  rw [point y,point z]
  exact (lt_add_of_pos_right _ (mul_pos (by norm_num : (0:ℝ) < 9000) (p.pos _ _))).trans_le
    (w₀.around p t m u v y z a' a)

theorem projected (p : SetUp S σ F R D) (h : Cap S U) (same : σ false = σ true)
    (n₀ : ‖N‖ = 1) (u₀ : ‖aim (σ false) U-N‖ < 1/20)
    (w₀ : Spaced w (hops k)) {i j : Fin b} (m : i < j)
    (u : e ∈ near (edges F) g (AffineStars.zone k)) (v : f ∈ near (edges F) g (AffineStars.zone k))
    (a a' : Bool) :
    inner ℝ (S.Q (mark R w e i) (ends a e)) N <
      inner ℝ (S.Q (mark R w f j) (ends a' f)) N := by
  have eq : σ a' = σ false := by cases a' <;> [rfl; exact same.symm]
  have z := ordered p (aim_test h n₀ u₀) w₀ m u v a a'
  rwa [eq,read,read] at z

end
end Voronoi.LocalTravel
