import Voronoi.Flip.Height
import Voronoi.Flip.Pattern

/-!
# An explicit center over a designated crossing
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

def along (b : ι → ℝ) (i j : ι) (x w s : ℝ) :=
  x + w*(length (s*b j)-length (s*b i))/(b i-b j)

def above (a b : ι → ℝ) (i j : ι) (x w s : ℝ) :=
  a i + along b i j x w s*b i + w*length (s*b i)

def miss (a b : ι → ℝ) (i j : ι) (x w : ℝ) (k : ι) (s : ℝ) :=
  (above a b i j x w s - along b i j x w s*b k - a k) / length (s*b k)

def center (f : Frame R3) (a b : ι → ℝ) (i j : ι) (x w B s : ℝ) :=
  pt f (along b i j x w s) (s*above a b i j x w s) (s*w*alt B)

@[simp] theorem along_zero (b : ι → ℝ) (i j : ι) (x w : ℝ) :
    along b i j x w 0 = x := by simp [along]

theorem miss_cont (a b : ι → ℝ) (i j : ι) (x w : ℝ) (k : ι) :
    Continuous (miss a b i j x w k) := by
  unfold miss
  refine Continuous.div ?_ ?_ (fun _ => (length_pos _).ne')
  · unfold above along
    fun_prop
  · fun_prop

theorem measure (f : Frame R3) (a b : ι → ℝ) (i j : ι) (x w B s : ℝ) (k : ι) :
    (lines f a b s k).residual (center f a b i j x w B s) =
      (s*w*alt B) • f.N + (s*miss a b i j x w k s) • inward f (s*b k) := by
  rw [lines,center,residual,miss]
  congr 2
  ring

theorem Hit.hits (h : Hit ε a b i j x w) (s : ℝ) :
    miss a b i j x w i s = w ∧ miss a b i j x w j s = w := by
  have E : a i+along b i j x w s*b i+w*length (s*b i) =
      a j+along b i j x w s*b j+w*length (s*b j) := by
    have e : (along b i j x w s - x)*(b i-b j) =
        w*(length (s*b j)-length (s*b i)) := by
      rw [along,add_sub_cancel_left,div_mul_cancel₀ _ h.tilt]
    linarith only [e,h.eq]
  unfold miss above
  constructor
  · rw [div_eq_iff (length_pos _).ne']
    ring
  · rw [E,div_eq_iff (length_pos _).ne']
    ring

theorem Hit.observed (h : Hit ε a b i j x w) (f : Frame R3) (B s : ℝ) (hk : k = i ∨ k = j) :
    (lines f a b s k).residual (center f a b i j x w B s) =
      (s*w) • up f B (s*b k) := by
  have eq : miss a b i j x w k s = w := hk.elim
    (by rintro rfl; exact (h.hits s).1) (by rintro rfl; exact (h.hits s).2)
  rw [measure,eq,up,smul_add,smul_smul]

end
end Voronoi.Flip
