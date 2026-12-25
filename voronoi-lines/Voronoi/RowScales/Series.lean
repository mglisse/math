import Voronoi.RowScales.Bands

/-!
# Restoring the original ratio by keeping alternate bands
-/

namespace Voronoi.RowScales

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

def first (i : Fin b) : Fin (2*b) := ⟨2*i.val,by omega⟩
def second (i : Fin b) : Fin (2*b) := ⟨2*i.val+1,by omega⟩

theorem wider {r s t : ℝ} (k : 256 ≤ K) (hr : 0 < r)
    (a : K/16*r ≤ s) (c : K/16*s ≤ t) : K*r ≤ t := by
  have p : 0 ≤ K/16 := by linarith
  have v : K ≤ K/16*(K/16) := by nlinarith
  exact (mul_le_mul_of_nonneg_right v hr.le).trans
    ((mul_assoc _ _ _).le.trans ((mul_le_mul_of_nonneg_left a p).trans c))

def alternate (k : 256 ≤ K) (d : Annuli (2*b) (K/16)) : Annuli b K where
  core := d.core
  lo i := d.lo (second i)
  hi i := d.hi (second i)
  core_pos := d.core_pos
  lo_pos _ := d.lo_pos _
  valid _ := d.valid _
  near i := wider k d.core_pos ((d.near (first i)).trans (d.valid _))
    (d.gaps (show first i < second i from Nat.lt_succ_self _))
  gaps := by
    intro i j e
    have p : second i < first j := by unfold second first; simp; omega
    exact wider k ((d.lo_pos _).trans_le (d.valid _)) ((d.gaps p).trans (d.valid _))
      (d.gaps (show first j < second j from Nat.lt_succ_self _))

theorem series [Nonempty γ] (ord : Branches.Traversal w) (o : Strips.Ordered w a)
    (k : 256 ≤ K) (pack : Packing (E × ℝ) (64*K+2) D)
    (cap : Strips.steps D (2*b) ≤ m) (close : ∀ i, Around O (a i)) :
    ∃ (d : Annuli b K) (r : Fin b → Fin m),
      ∀ j u, size O (a (r j) u) ∈ Set.Icc (d.lo j) (d.hi j) := by
  obtain ⟨d,r,h⟩ := bands ord o (by linarith only [k]) pack cap close
  exact ⟨alternate k d,fun j => r (second j),fun j => h (second j)⟩

end
end Voronoi.RowScales
