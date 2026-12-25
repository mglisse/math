import Voronoi.NormalLists.Points
import Voronoi.Condense.Restrict

/-!
# Counting separated occurrences from lists of points and coarse cells
-/

namespace Voronoi.NormalLists

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder Anchors Spots Tickets Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k q D F B C N : ℕ} {S : Sample R3 (some d)}
variable {ι : Type} {K G ε : ℝ} {a : Bool} {i j : Finset S.label} {u : ι → R3}
variable {I I₁ : Finset (Finset S.label)} {A : Finset R3} {f : Anchors.Grid A}
variable {s : ℕ} {small : s < 4} {flags : ℕ → R3 → Bool}
variable {l : Layout A I (feet S) ε F}
variable {e : Finset S.label → S.label × S.label} {t : Finset S.label → ι}
variable {p : Plot.Parameters (some d)} {a₁ : Trio (Finset S.label) S.label}
variable {H δ : ℝ}

open Plot Batch Beacon Glint Condense

theorem separated (d : ℕ) : Needle.Uniform (Condense.Cost (some d)) (Tier.Rate .height 1) := by
  obtain ⟨u,b,v⟩ := lists d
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
end Voronoi.NormalLists
