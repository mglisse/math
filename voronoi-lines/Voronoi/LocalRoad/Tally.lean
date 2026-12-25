import Voronoi.LocalRoad.Close

/-!
# Two cases for annuli of the normal key
-/

namespace Voronoi.LocalRoad

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel Synchrony Tier
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f f₀ g₀ x y : ℕ → ℕ} {V : ℕ → Motion χ}
variable {p : Polar.Test R3 q χ} {g : Finset S.label → Finset S.label}
variable {z₀ : Finset S.label → R3} {b₁ N₀ : ℕ}

theorem tally (s : Scene p S T D U z₀ g) (thin : Travel.Thin S T) (hj : j ∈ S.M) (w : Annuli b₁ K)
    (large : 32*p.K ≤ K) (wide : 10000000000000000000*Width.cut p ≤ K) (small : 40000 ≤ K)
    (ang : p.Controls S N₀) (test : TravelTest.Checks χ f₀ g₀)
    (many : 2*(p.b+f₀ (levels S.n)) < b₁) :
    Sparse univ (w.record (occurrences S.M) (key S D z₀ g) j) q (2^b₁*(N₀+g₀ (levels S.n))) := by
  let n := f₀ (levels S.n)
  let G := w.record (occurrences S.M) (key S D z₀ g) j
  by_cases used : ∃ x y, G x y
  case neg => exact Sparse.empty fun x y h => used ⟨x,y,h⟩
  have len : Fintype.card Bool * (p.b+n) < b₁ := by simpa using many
  have r : 2^b₁ = Fintype.card Bool ^ b₁ := by simp
  rw [r]
  refine Sparse.steps (observation S D z₀ g j p w) len ?_ ?_
  · intro x y g' t
    obtain ⟨i,u,v⟩ := g'.2 t
    exact ⟨_,i,Sample.hit u,v,rfl⟩
  intro tag t₀
  cases tag
  · let z := fun t : Fin p.b => Count.tail t₀ (Fin.castAdd n t)
    have mono : StrictMono z := fun _ _ e => (Count.tail t₀).strictMono (show
      Fin.castAdd n _ < Fin.castAdd n _ from e)
    have prior (t) : 100*scale S D j ≤ w.lo (z t) := by
      obtain ⟨x,y,g'⟩ := used
      obtain ⟨i,u,a,c⟩ := g'.2 (t₀ 0)
      have hi := (Sample.hit (S:=S) u).mem
      have z' := s.ratio hj hi (by rw [dist_comm]; exact (w.lo_pos _).trans_le a)
      rw [dist_comm] at z'
      have lt : t₀ 0 < z t := first_tail _ _
      have p := mul_le_mul_of_nonneg_right small ((w.lo_pos (t₀ 0)).trans_le (w.valid _)).le
      linarith only [w.gaps lt,z',c,p]
    refine ((s.far_count hj large z mono prior ang).grow (Nat.le_add_right _ (g₀ (levels S.n)))).mono ?_
    exact fun _ _ h t => h.2 (Fin.castAdd n t).succ
  · let z := fun t : Fin n => Count.tail t₀ (Fin.natAdd p.b t)
    have mono : StrictMono z :=
      fun x y h => (Count.tail t₀).strictMono (by
        change p.b+x.val < p.b+y.val
        exact Nat.add_lt_add_left h _)
    refine ((close_count s thin hj wide (by linarith only [small]) z mono test (w:=w)).grow
      (Nat.le_add_left _ N₀)).mono ?_
    exact fun _ _ h t => h.2 (Fin.natAdd p.b t).succ

end
end Voronoi.LocalRoad
