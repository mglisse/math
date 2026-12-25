import Voronoi.BeamRows.Codes

/-!
# Separating the two stations together from one row to the next
-/

namespace Voronoi.BeamRows

open Finset Exponent Exponent.Count Exponent.Nearest CenterSlice TiltedLevel RailSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {O : E} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

def larger (f : Frame E) (O P Q : E) := max (along f O P) (along (turn f) O Q)
def smaller (f : Frame E) (O P Q : E) := min (along f O P) (along (turn f) O Q)

structure Rows (f : Frame E) (O : E) (X P Q : Fin n → ι → E) : Prop where
  left : ∀ i e, Beam f O (X i e) (P i e)
  right : ∀ i e, Beam (turn f) O (X i e) (Q i e)
  gap : ∀ i j, i < j → ∀ e w, 1000*larger f O (P i e) (Q i e) < smaller f O (P j w) (Q j w)

theorem Rows.pick (p : Rows f O X P Q) (t : Fin m ↪o Fin n) :
    Rows f O (X ∘ t) (P ∘ t) (Q ∘ t) :=
  ⟨fun i => p.left (t i),fun i => p.right (t i),fun i j l => p.gap (t i) (t j) (t.strictMono l)⟩

theorem Rows.advance (p : Rows f O X P Q) (h : i < j) (e w : ι) :
    along f O (P i e) < along f O (P j w) := by
  have t := (lt_min_iff.mp (p.gap i j h e w)).1
  unfold larger at t
  linarith only [t,le_max_left (along f O (P i e)) (along (turn f) O (Q i e)),(p.left i e).side]

theorem Rows.heights [Fintype ι] [Nonempty ι] (p : Rows f O X P Q) :
    ∃ b : Fin n → ℝ, (∀ i, 0 < b i) ∧ (∀ i e, larger f O (P i e) (Q i e) ≤ b i) ∧
      ∀ i j, i < j → ∀ w, 1000*b i < smaller f O (P j w) (Q j w) := by
  choose v _ maxV using fun i => exists_max_image univ
    (fun e => larger f O (P i e) (Q i e)) univ_nonempty
  exact ⟨fun i => larger f O (P i (v i)) (Q i (v i)),
    fun i => (p.left i (v i)).side.trans_le (le_max_left ..),
    fun i e => maxV i e (mem_univ e),fun i j l => p.gap i j l (v i)⟩

end
end Voronoi.BeamRows
