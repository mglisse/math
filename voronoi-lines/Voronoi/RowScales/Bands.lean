import Voronoi.RowScales.Cross

/-!
# Separated bands about a common point for the whole table
-/

namespace Voronoi.RowScales

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E γ : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B P : Node f}
variable {K H : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

theorem bands [Nonempty γ] (ord : Branches.Traversal w) (o : Strips.Ordered w a)
    (k : 0 < K) (pack : Packing (E × ℝ) (64*K+2) D)
    (cap : Strips.steps D b ≤ m) (close : ∀ i, Around O (a i)) :
    ∃ (d : Annuli b (K/16)) (r : Fin b → Fin m),
      ∀ j u, size O (a (r j) u) ∈ Set.Icc (d.lo j) (d.hi j) := by
  obtain ⟨B,p,v,c,g,z⟩ :=
    Strips.blocks (fun i => height (a i)) (show (b+1)*(4*D+1) ≤ m from cap)
  choose r mem low using fun j : Fin b =>
    outside ord o pack (c j.succ) (z _ _ j.castSucc_lt_succ) O
  let L (j : Fin b) := 64*K*f.scale (p j.castSucc)
  let H (j : Fin b) := 1024*f.scale (p j.succ)
  have hits (j : Fin b) u : size O (a (r j) u) ∈ Set.Icc (L j) (H j) :=
    ⟨(low j u).le,(close _ u).trans
      (mul_le_mul_of_nonneg_left (f.strict.monotone (g _ _ (mem j))) (by norm_num))⟩
  refine ⟨⟨1024*f.scale (p 0),L,H,mul_pos (by norm_num) (f.pos _),fun _ =>
    mul_pos (mul_pos (by norm_num) k) (f.pos _),fun j => ?_,?_,?_⟩,r,hits⟩
  · have h := hits j (Classical.arbitrary γ)
    exact h.1.trans h.2
  · intro j
    unfold L
    linarith only [mul_le_mul_of_nonneg_left (f.strict.monotone (v (Fin.zero_le j.castSucc))) k.le]
  intro j j' e
  unfold H L
  linarith only [mul_le_mul_of_nonneg_left (f.strict.monotone (v
    (show j.succ ≤ j'.castSucc from e))) k.le]

end
end Voronoi.RowScales
