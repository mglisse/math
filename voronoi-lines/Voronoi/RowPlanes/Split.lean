import Voronoi.RowPlanes.Intervals

/-!
# Looking at one point of each row on the same line
-/

namespace Voronoi.RowPlanes

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial RowScales
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

def width (D n b : ℕ) := n * Strips.steps D (2*b)

def Separated (s r : Fin n → ℝ) :=
  ∀ ⦃i j⦄, i < j → s i + 512*r i < s j - 512*r j

theorem split [Nonempty γ] (ord : Branches.Traversal w) (o : Strips.Ordered w a)
    (k : 256 ≤ K) (pack : Packing (E × ℝ) (64*K+2) D)
    (cap : width D n b ≤ m) {p : ℝ → E} (g : Isometry p)
    (s : Fin m → ℝ) (h : ∀ i, Close (a i) (p (s i))) :
    (∃ t : Fin n → Fin m, Separated (s ∘ t) (fun j => scale (a (t j)))) ∨
    (∃ (O : E) (d : Annuli b K) (r : Fin b → Fin m),
      ∀ j u, size O (a (r j) u) ∈ Set.Icc (d.lo j) (d.hi j)) := by
  let L i := s i - 512*scale (a i)
  let H i := s i + 512*scale (a i)
  have c : n * Strips.steps D (2*b) ≤ (univ : Finset (Fin m)).card := by
    simpa [width] using cap
  obtain ⟨t,_,e⟩|⟨z,l⟩ := intervals L H univ c
  · exact .inl ⟨t,e⟩
  right
  refine ⟨p z,selected ord o k pack l ?_⟩
  intro i e
  have v := (mem_filter.mp e).2
  apply (h i).around
  rw [g.dist_eq,Real.dist_eq,abs_le]
  unfold L H at v
  constructor <;> linarith only [v.1,v.2]

end
end Voronoi.RowPlanes
