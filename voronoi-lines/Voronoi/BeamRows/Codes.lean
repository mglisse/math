import Voronoi.RailSlice.Pass
import Voronoi.Exponent.TwoLists
import Voronoi.RisingRows.Selection

/-!
# Bounded description of the pair paths in two cones
-/

namespace Voronoi.BeamRows

open Finset Exponent Exponent.Count Exponent.Nearest CenterSlice TiltedLevel RailSlice
open scoped Classical
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {α β ι : Type} {n m q b d k : ℕ} {O : E} {f : Frame E}
variable {X P Q : Fin n → ι → E} {i j : Fin n}
variable {χ : Option ℕ} {S : Sample E χ} {G : TestGraph S q}

open RealAlgebra RealAlgebra.Context

structure Params (n : ℕ) extends Sides n where
  f : Frame R3
  O : R3

namespace Params

variable {W R : Type*} [CommRing R] {D : Context (Params n) W R}
variable {X P : Params n → W → R3}

theorem narrow (x : D.vector X) (p : D.vector P) (f : Params n → Frame R3) :
    D.formula (fun a w => Beam (f a) a.O (X a w) (P a w)) := by
  have y := p.sub (D.vector_const Params.O)
  have s := y (fun a => (f a).e)
  have z := y (fun a => (f a).N)
  have t := (x.sub (D.vector_const Params.O)) (fun a => (f a).N)
  have l := (D.scalar_real 2).mul s
  have b := (D.scalar_real 256).mul z
  refine (s.pos.and ((y.square.lt (l.pow 2)).and
    ((b.neg.lt s).and ((b.lt s).and (s.lt t))))).congr ?_
  intro a w
  constructor
  · rintro ⟨i,j,k,h,r⟩
    refine ⟨i,(sq_lt_sq₀ (norm_nonneg _) (mul_pos (by norm_num : (0:ℝ) < 2) i).le).mp j,?_,r⟩
    rw [←abs_of_pos (show (0:ℝ) < 256 by norm_num),←abs_mul]
    exact abs_lt.mpr ⟨neg_lt.mp k,h⟩
  intro u
  have g : |256*TiltedLevel.up (f a) a.O (P a w)| < along (f a) a.O (P a w) := by
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 256 by norm_num)]
    exact u.low
  exact ⟨u.side,(sq_lt_sq₀ (norm_nonneg _) (mul_pos (by norm_num) u.side).le).mpr u.narrow,
    neg_lt.mpr (abs_lt.mp g).1,(abs_lt.mp g).2,u.high⟩

def good (p : Params n) := domain p.A p.B p.i p.j p.f p.O

theorem formula (x : D.vector X) : D.formula (fun a w => X a w ∈ a.good) :=
  (x.sides Params.toSides).and ((narrow x (x.foot (fun a => a.A a.i)) Params.f).and
    (narrow x (x.foot (fun a => a.B a.j)) (fun a => turn a.f)))

theorem codes (n : ℕ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ a : Params n, ∃ tag : R3 → Fin m, ∀ x y, x ∈ a.good →
      tag x = tag y → JoinedIn a.good x y :=
  space_bound (A:=Params n) (P:=fun a x => x ∈ a.good) (formula (xyz_poly (Params n)))

end Params

end
end Voronoi.BeamRows
