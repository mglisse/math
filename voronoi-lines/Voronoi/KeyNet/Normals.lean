import Voronoi.KeyNet.Contacts

/-!
# One rounded position for the ordinary normal and radius
-/

namespace Voronoi.KeyNet

open Finset Exponent Exponent.Count Exponent.Nearest ContactOrder Travel
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {D H M K c : ℝ} {U N O P Q B : R3}
variable {p z : Finset S.label → R3} {I I' : Finset S.label} {l l' : S.label}

structure Normals (S : Sample R3 (some d)) (D : ℝ) (p : Finset S.label → R3) : Prop where
  pos : 0 < D
  near : ∀ i ∈ S.M, ∀ x ∈ i, dist (normal S i x) (p i) ≤ 3*Travel.scale S D i
  gap : ∀ i ∈ S.M, ∀ j ∈ S.M, 0 < dist (p i) (p j) →
    Travel.scale S D i ≤ 4000*dist (p i) (p j)
  same : ∀ i ∈ S.M, ∀ j ∈ S.M, p i = p j → Travel.scale S D i ≤ 2*Travel.scale S D j

theorem normals (h : 0 < D) (v : ∀ i ∈ S.M, S.d i ≤ D) : ∃ p, Normals S D p := by
  obtain ⟨z,f⟩ := heads S
  let a := Travel.scale S D
  have pos : ∀ i ∈ S.M, 0 < a i := scale_pos h
  obtain ⟨p,r⟩ := round (Width.radial_spacing f.unit pos)
  refine ⟨p,h,?_,r.gap,r.same⟩
  intro i m x l
  obtain ⟨y,u,eq⟩ := f.head _ m
  have b : dist (normal S i x) (z i) ≤ a i := by
    rw [eq,dist_eq_norm]
    unfold a Travel.scale
    rw [le_div_iff₀' (S.positive_r _ m),Breadth.same_station m]
    exact (Aspect.span m l u).trans (v _ m)
  have w := Width.dev (f.unit _ m) (pos _ m)
  refine (dist_triangle _ (z i) _).trans ?_
  change _ ≤ 3 * a i
  linarith only [b,pos i m,w,r.near i m,dist_triangle (z i) (Width.radial z a i) (p i)]

end
end Voronoi.KeyNet
