import Voronoi.ContactOrder.Match

/-!
# A common transverse plane from a single pair
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}
open Local

namespace Patch
variable (u : Patch P H L η B δ)
include u

def delta (P : ListData S b K) (B : Scale R3) (e : Edge S) (k) :=
  S.Y B (P.next e k)-S.Y B (P.base e)

def dir (P : ListData S b K) (B : Scale R3) (e : Edge S) (k) :=
  Frame.direction (delta P B e k)

theorem nonzero (m : e ∈ H) (k) : 0 < ‖delta P B e k‖ :=
  (rings P B u.posK).lo_pos k |>.trans_le (u.length_bounds m k).1

theorem unit_dir (m : e ∈ H) (k) : ‖dir P B e k‖ = 1 :=
  Frame.dir_unit (u.nonzero m k)

theorem full_chord (m : e ∈ H) : 1/1 ≤ ‖axis P B e‖ :=
  le_trans (by norm_num : (1:ℝ)/1 ≤ 4) ((u.separation m false).trans (B.contract _))

theorem slant_one (m : e ∈ H) (k a) :
    inner ℝ (delta P B e k)
      (S.grad B (P.base e) (site e a)-S.grad B (P.base e) (site e (!a))) ≤
        ‖delta P B e k‖*(100*δ) := by
  let i := P.base e
  let j := P.next e k
  let x := site e a
  let y := site e (!a)
  let Z := delta P B e k
  have t := Sample.sandwich B (u.core _ m).mem ((u.core _ m).inc a)
    (u.outer _ m k).mem ((u.outer _ m k).inc (!a))
  have p := gradient_change (S.Y B i) (S.Y B j-S.Y B i) (u.direction m (!a))
  rw [add_sub_cancel] at p
  have b : ‖S.grad B j y-S.grad B i y‖ ≤ 100*δ := by
    refine p.trans ?_
    have h : ‖S.Y B j-S.Y B i‖ ≤ δ := (u.length_bounds m k).2.trans (u.maximum m k)
    linarith only [h]
  have z := (abs_real_inner_le_norm Z (S.grad B j y-S.grad B i y)).trans
    (mul_le_mul_of_nonneg_left b (norm_nonneg _))
  rw [inner_sub_right] at z ⊢
  change inner ℝ Z (S.grad B i x) ≤ inner ℝ Z (S.grad B j y) at t
  change inner ℝ Z (S.grad B i x) - inner ℝ Z (S.grad B i y) ≤ ‖Z‖*(100*δ)
  linarith only [t,(abs_le.mp z).2]

theorem slanted (m : e ∈ H) (k) :
    |inner ℝ (delta P B e k) (axis P B e)| ≤ ‖delta P B e k‖*(100*δ) := by
  rw [abs_le]
  refine ⟨?_,u.slant_one m k false⟩
  have t := u.slant_one m k true
  rw [neg_le,← inner_neg_right]
  unfold axis
  rw [neg_sub]
  exact t

theorem perpendicular (m : e ∈ H) (k) :
    ∃ G : Frame R3, G.N = Frame.direction (axis P B e) ∧ ‖dir P B e k-G.T‖ ≤ 600*δ := by
  have p : 0 < 100*δ := by linarith only [u.posδ]
  have f : 0 < ‖axis P B e‖ := lt_of_lt_of_le (by norm_num) (u.full_chord m)
  have t : Along (S.Y B (P.base e)) (dir P B e k) (S.Y B (P.next e k))
      ‖delta P B e k‖ (100*δ) := by
    change ‖delta P B e k-‖delta P B e k‖ • dir P B e k‖ ≤ _
    rw [dir,← Frame.dir_eq (u.nonzero m k),sub_self,norm_zero]
    exact mul_nonneg p.le (norm_nonneg _)
  have s := t.slant (u.unit_dir m k) (u.nonzero m k) (by linarith only [u.cap]) p
    one_pos (u.full_chord m) (u.slanted m k)
  obtain ⟨U,unit,orth,close⟩ := Local.correct (u.unit_dir m k) (Frame.dir_unit f)
    (by linarith only [u.cap]) s
  rw [real_inner_comm] at orth
  obtain ⟨G,eq,rfl,_⟩ := Frame.euclidean.with_axes (Frame.dir_unit f) unit orth 0
  exact ⟨G,eq,by linarith only [close]⟩

end Patch
end
end Voronoi.ContactOrder
