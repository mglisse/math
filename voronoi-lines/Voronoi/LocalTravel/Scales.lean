import Voronoi.LocalTravel.Reach

/-!
# Spacing the observations before the selections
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

def stride (l b : ℕ) := b*(2*(l+1))+1

structure Spaced (w : Fin b → Fin n) (l : ℕ) : Prop where
  pos : ∀ i, 0 < (w i).val
  gap : ∀ ⦃i j⦄, i < j → (w i).val + 2*(l+1) ≤ (w j).val

theorem spaced (h : stride l b ≤ n) : ∃ w : Fin b → Fin n, Spaced w l := by
  let d := 2*(l+1)
  have pd : 0 < d := by unfold d; omega
  have good (i : Fin b) : (i.val+1)*d < n :=
    lt_of_le_of_lt (Nat.mul_le_mul_right d i.isLt) h
  refine ⟨fun i => ⟨_,good i⟩,fun i => Nat.mul_pos (Nat.succ_pos _) pd,?_⟩
  intro i j m
  have z := Nat.mul_le_mul_right d (Nat.succ_le_succ (show i.val+1 ≤ j.val from m))
  rw [Nat.succ_mul] at z
  exact z

def hops (k : ℕ) := AffineStars.zone k + AffineStars.zone k

theorem Spaced.around (p : SetUp S σ F R D) (t : Test S V) (w₀ : Spaced w (hops k))
    {i j : Fin b} (m : i < j)
    (u : e ∈ near (edges F) g (AffineStars.zone k)) (v : f ∈ near (edges F) g (AffineStars.zone k))
    (y : F e.1 e.2) (z : F f.1 f.2) (a a' : Bool) :
    Travel.read V (σ a) (spot S R (w i) ⟨e,y⟩ a') + 9000*D (w i) ⟨e,y⟩ ≤
      Travel.read V (σ a) (spot S R (w j) ⟨f,z⟩ a) :=
  ahead p t (w₀.pos i) (w₀.gap m) (spread u v) y z a a'

end
end Voronoi.LocalTravel
