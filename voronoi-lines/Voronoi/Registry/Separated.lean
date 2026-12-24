import Voronoi.Registry.Lists
import Voronoi.Condense.Restrict

/-!
# Counting a separated set of normal directions
-/

namespace Voronoi.Registry

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {p : Plot.Parameters χ}
variable {V : ℕ → Motion χ} {f g x y : ℕ → ℕ} {u v : ℕ → ℕ}
variable {D k n m b h F : ℕ} {c ε η J K R : ℝ}
open Tier

open Plot Batch Beacon Glint Condense

theorem separated (χ : Option ℕ) : Needle.Uniform (Condense.Cost χ) (Tier.Rate .height 2) := by
  obtain ⟨u,b,v⟩ := lists χ (by norm_num : (0:ℝ) < 1/2)
  refine ⟨_,(Tier.Rate.const 1).add ((Tier.Rate.const 6).mul b),?_⟩
  intro h m hm S p f s I zone K₀ n e eq l a
  obtain ⟨H,d,y⟩ := v (S.within I l.mem) (fun _ x => f.roles.three (l.mem x))
  obtain ⟨k,w,z⟩ := place f l.mem (A:=Spots.points (S.within I l.mem)) y e
  change H.card ≤ (support I).card * u (levels S.n) at d
  apply (number w a).trans
  apply (Nat.add_le_add (l.long e) (z.trans (Nat.mul_le_mul_left _ (d.trans
    (Nat.mul_le_mul_right _ (total l)))))).trans
  change K₀ + 2*(K₀*3*u (levels S.n)) ≤ K₀*m
  rw [eq]
  exact (le_of_eq (by ring : K₀ + 2*(K₀*3*u h) = K₀*(1+6*u h))).trans
    (Nat.mul_le_mul_left _ hm)

end
end Voronoi.Registry
