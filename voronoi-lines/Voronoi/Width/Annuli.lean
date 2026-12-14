import Voronoi.Width.Height

/-!
# One direction order for arbitrary radii
-/

namespace Voronoi.Width

open Finset Exponent Exponent.Count Nearest
open scoped Classical
noncomputable section

variable {χ : Option ℕ}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q k n m b l : ℕ} {S : Sample E χ} {N : E}
variable {p : Polar.Test E q χ} {H K D : ℝ} {i j : Finset S.label}
variable {X : Finset S.label → E} {g : Finset S.label → Finset S.label}

namespace Scene
variable (s : Scene p H S X g)
include s

theorem tally (hj : j ∈ S.M) (w : Annuli b K) {R : ℝ} (enough : 32*cut p*R < K)
    (large : 32*p.K ≤ K) (small : 400 ≤ K)
    (ang : p.Controls S l)
    (tall : ∀ {T : Sample E χ} {N : E}, Tall.Band T N (2*radius p) →
      ∀ B : Series T (T.Z N) n R, Sparse univ B.record q m)
    (many : 2*(p.b+n) < b) :
    Sparse univ (w.record (occurrences S.M) (V S X g) j) q (2^b*(l+m)) := by
  let G := w.record (occurrences S.M) (V S X g) j
  by_cases used : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y h => used ⟨x,y,h⟩
  have len : Fintype.card Bool * (p.b+n) < b := by simpa using many
  have r : 2^b = Fintype.card Bool ^ b := by simp
  rw [r]
  refine Sparse.steps (observation S X g j p w) len ?_ ?_
  · intro x y g' t
    obtain ⟨i,u,v⟩ := g'.2 t
    exact ⟨_,i,Sample.hit u,v,rfl⟩
  intro tag f
  cases tag
  · let z := fun t : Fin p.b => Count.tail f (Fin.castAdd n t)
    have mono : StrictMono z := fun _ _ e => (Count.tail f).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    have prior (t) : 100*width S j ≤ w.lo (z t) := by
      obtain ⟨x,y,g'⟩ := used
      obtain ⟨i,u,a,c⟩ := g'.2 (f 0)
      have hi := (Sample.hit (S:=S) u).mem
      have z' := (s.ratio hi hj ((w.lo_pos _).trans_le a)).2
      have lt : f 0 < z t := first_tail _ _
      have p := mul_le_mul_of_nonneg_right small ((w.lo_pos (f 0)).trans_le (w.valid _)).le
      linarith only [w.gaps lt,z',c,p]
    refine ((s.far_count hj large z mono prior ang).grow (Nat.le_add_right _ m)).mono ?_
    exact fun _ _ h t => h.2 (Fin.castAdd n t).succ
  · let z := fun t : Fin n => Count.tail f (Fin.natAdd p.b t)
    have mono : StrictMono z :=
      fun x y h => (Count.tail f).strictMono (by
        change p.b+x.val < p.b+y.val
        exact Nat.add_lt_add_left h _)
    refine ((s.close_count hj enough (by linarith only [small]) z mono tall (w:=w)).grow
      (Nat.le_add_left _ l)).mono ?_
    exact fun _ _ h t => h.2 (Fin.natAdd p.b t).succ

theorem leaf (j) (hj : j ∈ S.M) : Tall.AllHeights (2*radius p) (S.piece (V S X g) j) := by
  refine ⟨X (g j),s.on_band hj (U:=fiber S.M (V S X g) j) (filter_subset _ _) ?_⟩
  intro i hi
  obtain ⟨h,e⟩ := mem_fiber.mp hi
  rw [e,dist_self]
  exact mul_nonneg (by linarith only [pos_cut p]) (positive h).le

end Scene

end
end Voronoi.Width
