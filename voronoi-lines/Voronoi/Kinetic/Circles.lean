import Voronoi.Kinetic.Events
import Voronoi.Kinetic.Definition

/-!
# A transverse empty circle for planar motions
-/

namespace Voronoi.Kinetic

open Polynomial Set Filter
open scoped Classical Topology
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε : ℝ}
variable {P Q : Polynomial ℝ} {M : α → Polynomial ℝ} {i k l h : α} {j : Fin m}

theorem Flip.relabel {U : α → ℝ → Plane} (F : Flip U t) (e : α ≃ β) :
    Flip (fun i => U (e.symm i)) t := by
  obtain ⟨r₀,i,j,k,l,o,v,H,a,b,c,d,p,q,h,r,s,m,x,y⟩ := F
  refine ⟨r₀,e i,e j,e k,e l,o,v,H,?_⟩
  simp only [e.symm_apply_apply]
  refine ⟨a,b,c,d,p,q,h,r,s,fun n f g u w => m _ ?_ ?_ ?_ ?_,x,y⟩ <;>
    simp [Equiv.symm_apply_eq,f,g,u,w]

def point (x y : ℝ) : Plane := !₂[x,y]
@[simp] theorem point_x : point x y 0 = x := rfl
@[simp] theorem point_y : point x y 1 = y := rfl

theorem sq (x y u v : ℝ) :
    dist (point x y) (point u v)^2 = (x-u)^2+(y-v)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp [Fin.sum_univ_succ,Real.dist_eq,sq_abs]

def blue (ε j : ℝ) := point 0 (ε*j)
def red (P : Polynomial ℝ) (ε t : ℝ) := point (Xr P ε t) (Yr P ε t)

def mid (ε j x : ℝ) := point (x/2) (ε*(j+1/2))

theorem blue_gap (ε j k x : ℝ) :
    dist (blue ε k) (mid ε j x)^2 - dist (blue ε j) (mid ε j x)^2 =
      ε^2*((j+1/2-k)^2-(1/2)^2) := by
  rw [blue,blue,mid,sq,sq]
  ring

theorem red_gap (P : Polynomial ℝ) (j ε t x : ℝ) :
    dist (red P ε t) (mid ε j x)^2 - dist (blue ε j) (mid ε j x)^2 =
      raw P j ε t-x*Xr P ε t := by
  rw [red,blue,mid,sq,sq]
  unfold raw
  ring

theorem blue_tie (ε j x : ℝ) :
    dist (blue ε (j+1)) (mid ε j x)^2 = dist (blue ε j) (mid ε j x)^2 := by
  rw [← sub_eq_zero,blue_gap]
  ring

theorem blue_high {k : Fin (m+1)} (a : k ≠ j.castSucc) (b : k ≠ j.succ)
    (e : 0 < ε) (x : ℝ) :
    dist (blue ε j.val) (mid ε j.val x)^2 < dist (blue ε k.val) (mid ε j.val x)^2 := by
  rw [← sub_pos,blue_gap]
  apply mul_pos (by positivity)
  have E : k.val ≠ j.val := fun e => a (Fin.ext e)
  have F : k.val ≠ j.val+1 := fun e => b (Fin.ext e)
  have ord : k.val+1 ≤ j.val ∨ j.val+2 ≤ k.val := by omega
  rw [sq_sub_sq]
  rcases ord with e|e
  · have f : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast e
    exact mul_pos (by linarith) (by linarith)
  · have f : (j.val:ℝ)+2 ≤ k.val := by exact_mod_cast e
    exact mul_pos_of_neg_of_neg (by linarith) (by linarith)

def size (P : Polynomial ℝ) (j ε t : ℝ) := raw P j ε t / Xr P ε t
def center (P : Polynomial ℝ) (j ε t : ℝ) := mid ε j (size P j ε t)

theorem center_ct (j : ℝ) (h : 0 < Xr P ε t) : ContinuousAt (center P j ε) t := by
  have E : ContinuousAt (size P j ε) t := by
    unfold size
    refine ContinuousAt.div (f:=raw P j ε) (g:=Xr P ε) ?_ ?_ h.ne'
    · unfold raw Xr Yr dx dy; fun_prop
    · unfold Xr dx; fun_prop
  have Q : ContinuousAt (fun t => fun k : Fin 2 => center P j ε t k) t := by
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact E.div_const _
    · exact continuousAt_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).continuousAt.comp Q

theorem through (j : ℝ) (h : 0 < Xr P ε t) :
    dist (red P ε t) (center P j ε t)^2 = dist (blue ε j) (center P j ε t)^2 := by
  rw [← sub_eq_zero,center,red_gap,size,div_mul_cancel₀ _ h.ne',sub_self]

end
end Voronoi.Kinetic
