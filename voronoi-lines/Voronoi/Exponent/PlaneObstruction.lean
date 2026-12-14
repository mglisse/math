import Voronoi.Exponent.PlaneRoots

/-!
# No continuous plane drawing of K₃,₃ with independent edges disjoint

Paths can have self intersections. Adjacent edges may also meet at
points other than their common vertex. For each fixed pair of rows
multiply the six corner identities. The result gives opposite
nonzero weights to those rows. This is impossible for three rows.
-/

namespace Voronoi.Exponent.Plane

open scoped unitInterval

abbrev Three := Fin 3

noncomputable def triple (a : Three → ℂ) := a 0 * a 1 * a 2

noncomputable def six (b : Three → Three → ℂ) :=
  b 0 1 * b 0 2 * b 1 0 * b 1 2 * b 2 0 * b 2 1

theorem multiply (a c : Three → ℂ) (b d : Three → Three → ℂ)
    (g : ∀ j l : Three, j ≠ l → a j*d l j = c l*b j l) :
    (triple a)^2 * six d = (triple c)^2 * six b := by
  calc
    _ = (a 0*d 1 0)*(a 0*d 2 0)*(a 1*d 0 1)*(a 1*d 2 1)*(a 2*d 0 2)*(a 2*d 1 2) := by
      unfold triple six
      ring
    _ = _ := by
      rw [g 0 1 (by decide),g 0 2 (by decide),g 1 0 (by decide),
        g 1 2 (by decide),g 2 0 (by decide),g 2 1 (by decide)]
      unfold triple six
      ring

structure Network (A B : Three → ℂ) (p : Three → Three → I → ℂ) : Prop where
  start : ∀ i j, p i j 0 = A i
  finish : ∀ i j, p i j 1 = B j
  miss : ∀ i k j l, i ≠ k → j ≠ l → Miss (p i j) (p k l)

namespace Network

variable {A B : Three → ℂ} {p : Three → Three → I → ℂ} {i j k l : Three}
variable (s : Network A B p)

noncomputable def U (p : Three → Three → I → ℂ) (A : Three → ℂ) (i k j : Three) :=
  transport (p i j) (A k)

noncomputable def V (p : Three → Three → I → ℂ) (B : Three → ℂ) (i j l : Three) :=
  transport (p i j) (B l)

noncomputable def part (A B : Three → ℂ) (i : Three) := triple fun j => B j - A i

noncomputable def weight (A B : Three → ℂ) (p : Three → Three → I → ℂ) (i : Three) :=
  part A B i * six (V p B i)

include s

theorem left (e : i ≠ k) (j : Three) : Avoids (p i j) (A k) := by
  obtain ⟨l,d⟩ := exists_ne j
  rw [← s.start k l]
  exact (s.miss i k j l e d.symm).hor 0

theorem right (i : Three) (d : j ≠ l) : V p B i j l ≠ 0 := by
  obtain ⟨k,e⟩ := exists_ne i
  unfold V
  rw [← s.finish k l]
  exact ((s.miss i k j l e.symm d).hor 1).nonzero

theorem distinct (i j : Three) : B j - A i ≠ 0 := by
  obtain ⟨k,e⟩ := exists_ne i
  rw [← s.finish k j]
  exact sub_ne_zero.mpr ((s.left e j).miss 1)

theorem weight_ne (i : Three) : weight A B p i ≠ 0 := by
  unfold weight part triple six
  apply mul_ne_zero
  · exact mul_ne_zero (mul_ne_zero (s.distinct _ _) (s.distinct _ _)) (s.distinct _ _)
  · repeat' first | apply mul_ne_zero | exact s.right _ (by decide)

theorem product (e : i ≠ k) : triple (U p A i k)^2 * (A i - A k)^3 = part A B k := by
  have eq (j : Three) : U p A i k j ^ 2 * (A i - A k) = B j - A k := by
    simpa only [s.start,s.finish,U] using (s.left e j).squared
  simp only [part,triple]
  rw [← eq 0,← eq 1,← eq 2]
  ring

theorem opposite (e : i ≠ k) : weight A B p k = -weight A B p i := by
  have a : triple (U p A i k)^2 * six (V p B k) =
      triple (U p A k i)^2 * six (V p B i) := by
    refine multiply _ _ _ _ ?_
    intro j l d
    simpa only [U,V,s.start,s.finish] using (s.miss i k j l e d).corners
  unfold weight
  rw [← s.product e,← s.product e.symm]
  calc
    _ = (triple (U p A i k)^2 * six (V p B k)) * (A i - A k)^3 := by ring
    _ = _ := by rw [a]; ring

theorem impossible : False := by
  have a := s.opposite (i:=0) (k:=1) (by decide)
  have b := s.opposite (i:=1) (k:=2) (by decide)
  have c := s.opposite (i:=0) (k:=2) (by decide)
  rw [a,neg_neg] at b
  have d : 2*weight A B p 0 = 0 := by linear_combination c - b
  exact s.weight_ne 0 ((mul_eq_zero.mp d).resolve_left (by norm_num))

end Network
end Voronoi.Exponent.Plane
