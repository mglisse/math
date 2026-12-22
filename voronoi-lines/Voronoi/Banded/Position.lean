import Voronoi.Banded.Basic

/-!
# Recording the group in a new real coordinate
-/

namespace Voronoi.Banded

open Finset Exponent Exponent.Count Nearest Budget Endpoint Timeline ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
variable {g : Finset S.label → ℕ} {scale : ℕ → ℝ}

namespace Plan
variable (p : Plan S) {u v : Time S}

/-- The extra coordinate separates all groups by more than the
diameter of the data at the original labels. -/
def Wide (R : ℝ) : Prop :=
  0 < R ∧ ∀ x u v, dist (p.data x u) (p.data x v) < R

theorem unit_exists : ∃ R, p.Wide R := by
  let V := (univ : Finset (S.label × Time S)).image (fun t => p.data t.1 t.2)
  refine ⟨Spatial.width V+1,add_pos_of_nonneg_of_pos (Spatial.nonneg _) one_pos,?_⟩
  have inside (x u) : p.data x u ∈ V :=
    mem_image.mpr ⟨(x,u),mem_univ _,rfl⟩
  intro x u v
  exact lt_add_of_le_of_pos (Spatial.dist_le (inside x u) (inside x v)) one_pos

def height (R : ℝ) (u : Time S) := R * (p.idx u:ℝ)
def place (R : ℝ) (x : S.label) (u : Time S) := (p.height R u,p.data x u)

theorem low (R : ℝ) (x : S.label) (u v) :
    dist (p.height R u) (p.height R v) ≤ dist (p.place R x u) (p.place R x v) :=
  le_max_left _ _

theorem monotone (w : p.Wide R) (t : p.height R u < p.height R v) : p.idx u < p.idx v := by
  have a : (p.idx u:ℝ) < p.idx v := lt_of_mul_lt_mul_left t w.1.le
  exact_mod_cast a

theorem separated (w : p.Wide R) (d : p.idx u ≠ p.idx v) :
    R ≤ dist (p.height R u) (p.height R v) := by
  rw [Real.dist_eq,height,height,le_abs]
  rcases lt_or_gt_of_ne d with l|l
  · have t : (p.idx u:ℝ)+1 ≤ p.idx v := by exact_mod_cast l
    exact .inr (by linarith only [mul_le_mul_of_nonneg_left t w.1.le])
  · have t : (p.idx v:ℝ)+1 ≤ p.idx u := by exact_mod_cast l
    exact .inl (by linarith only [mul_le_mul_of_nonneg_left t w.1.le])

theorem same (w : p.Wide R) (h : dist (p.place R x u) (p.place R x v) < R) :
    p.idx u = p.idx v := by
  by_contra e
  exact h.not_ge ((p.separated w e).trans (p.low R x u v))

theorem close (R : ℝ) (x : S.label) (h : p.idx u = p.idx v) :
    dist (p.place R x u) (p.place R x v) = dist (p.data x u) (p.data x v) := by
  rw [place,place,Prod.dist_eq]
  dsimp only [height]
  rw [h,dist_self,max_eq_right dist_nonneg]

theorem far (w : p.Wide R) (x : S.label) (d : p.idx u ≠ p.idx v) :
    dist (p.place R x u) (p.place R x v) = dist (p.height R u) (p.height R v) :=
  max_eq_left ((w.2 x u v).le.trans (p.separated w d))

theorem inj (w : p.Wide R) : Endpoint.PairUnique (p.place R) (pairs S) := by
  rintro ⟨x,y⟩ a c u v f e
  have eq : p.idx a = p.idx c := p.same w (x:=side f (x,y)) (by rw [e,dist_self]; exact w.1)
  have i : S.Hit (mark S a) x y := hit (.inl u)
  have j : S.Hit (mark S c) x y := hit (.inl v)
  let T := p.block (p.idx c)
  have h : T.Hit (mark S a) x y := ⟨p.member.mpr ⟨i.mem,eq⟩,i.left,i.right,i.ne⟩
  have l : T.Hit (mark S c) x y := ⟨p.member.mpr ⟨j.mem,rfl⟩,j.left,j.right,j.ne⟩
  have b : p.data (side f (x,y)) a = p.data (side f (x,y)) c := congrArg Prod.snd e
  refine time_eq i.left ?_
  cases f
  · change p.data x a = p.data x c at b
    rw [p.correct i.left eq,p.correct j.left rfl] at b
    exact point_inj (S:=T) h l (p.single _) b
  change p.data y a = p.data y c at b
  rw [p.correct i.right eq,p.correct j.right rfl] at b
  exact point_inj (S:=T) h.symm l.symm (p.single _) b

theorem comp (w : p.Wide R) : Endpoint.Comparable (p.place R) (pairs S) 3 := by
  intro x y u v a c
  by_cases eq : p.idx u = p.idx v
  · have i := hit a
    have j := hit c
    let T := p.block (p.idx v)
    have h : T.Hit (mark S u) x y := ⟨p.member.mpr ⟨i.mem,eq⟩,i.left,i.right,i.ne⟩
    have l : T.Hit (mark S v) x y := ⟨p.member.mpr ⟨j.mem,rfl⟩,j.left,j.right,j.ne⟩
    rw [p.close R _ eq,p.close R _ eq,p.correct i.left eq,p.correct i.right eq,
      p.correct j.left rfl,p.correct j.right rfl]
    exact ContactOrder.compare h l (p.single _)
  rw [p.far w _ eq,p.far w _ eq]
  exact le_mul_of_one_le_left dist_nonneg (by norm_num)

end Plan

end
end Voronoi.Banded
