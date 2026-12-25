import Voronoi.CourseBand.Price
import Voronoi.TransverseRows.All

/-!
# Removing restrictions on the radius and normals
-/

namespace Voronoi.CourseCount

open Finset Exponent Exponent.Count Exponent.Nearest Tier Breadth CourseRows
open scoped Classical
noncomputable section

variable {d n m b h L k q j : ℕ} {S : Sample R3 (some d)}
variable {A B C D G H J R K c ε η τ θ : ℝ} {D₀ : DiameterRows.Scheme d}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q}
variable {P : Sample R3 (some d) → Prop}

/-- Sufficient local hypotheses on the sample before assigning
diameters. The price is uniform over changes to the measuring map. -/
def Supplies (P : Sample R3 (some d) → Prop) (c ε η R : ℝ) (q : ℕ) :=
  ∀ S, P S → Common S c → BandGap R S →
    (∀ i ∈ S.M, S.d i ≤ c*S.r i) → Track S c ε η R q

def Stable (P : Sample R3 (some d) → Prop) :=
  ∀ S, P S → ∀ M (s : M ⊆ S.M), P (S.within M s)

theorem narrow (cfg : Plan d b j c ε η R H) (cap : c ≤ D₀.c)
    (stable : Stable P) (t : Supplies P c ε η R q) :
    ∃ K : ℝ, Guard.Bound (fun S => P S ∧ TransverseRows.Narrow K S) (Rate .height 1) := by
  obtain ⟨B,r⟩ := normal_cost (χ:=some d) cfg.setup
  obtain ⟨f,s,y⟩ := CourseBand.price cfg q D₀
  let K := max (EqualBoxes.floor D₀) (4/c)
  have p : EqualBoxes.floor D₀ ≤ K := le_max_left ..
  have g : 4 ≤ c*K := (div_le_iff₀' cfg.setup.pos).mp (le_max_right ..)
  have h (S : Sample R3 (some d)) (u : TransverseRows.Narrow K S) (i) (m : i ∈ S.M) :
      4*S.d i ≤ c*S.r i := by
    linarith only [mul_le_mul_of_nonneg_right g (S.positive_d _ m).le,
      mul_le_mul_of_nonneg_left (u _ m) cfg.setup.pos.le]
  refine ⟨K,_,(Rate.const B).mul s,r (f:=f) y (fun S w => h S w.2) ?_⟩
  intro S w M sub n bands
  have large (l : ℝ) (a : l ≤ K) (i) (m : i ∈ M) : l*S.d i ≤ S.r i :=
    (mul_le_mul_of_nonneg_right a (S.positive_d _ (sub m)).le).trans (w.2 _ (sub m))
  refine ⟨t _ (stable _ w.1 _ sub) n bands ?_,⟨large _ p,?_,?_⟩,?_⟩
  · intro i m
    change S.d i ≤ c*S.r i
    linarith only [h S w.2 i (sub m),S.positive_d _ (sub m)]
  · exact fun _ m _ b _ l _ u => (n _ m _ b _ l _ u).trans cap
  · intro i m k l e
    exact (mul_le_mul_of_nonneg_right (by linarith only [cfg.setup.high] : 4 ≤ R)
      (S.positive_r _ (sub m)).le).trans (bands _ m _ l e)
  intro i m
  simpa only [one_mul] using large 1 ((EqualBoxes.floor_pos D₀).trans p) i m

end
end Voronoi.CourseCount
