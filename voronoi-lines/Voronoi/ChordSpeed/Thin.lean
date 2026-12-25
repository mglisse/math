import Voronoi.ChordSpeed.Width

/-!
# A reference chord with its own width and angle bounds
-/

namespace Voronoi.ChordSpeed

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Travel
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {i j k l : Finset S.label}
variable {x y : S.label} {a b : Bool} {T D L A B r u v : ℝ} {Y Z N : R3}

structure Base (S : Sample R3 χ) (T : ℝ) (i : Finset S.label) (x y : S.label) : Prop where
  mem : i ∈ S.M
  left : x ∈ i
  right : y ∈ i
  pos : 0 < span S i x y
  short : 1000000*span S i x y ≤ T
  width : T*‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ span S i x y^2
  other : T*‖Height.h (S.L y).u (S.Q i x-S.Q i y)‖ ≤ span S i x y^2
  lines : T*‖(S.L y).u-(S.L x).u‖ ≤ 8*span S i x y

theorem Out.base (t : Travel.Thin S T) (p : Out S T i j x y) : Base S T j x y := by
  have v := p.grew t
  have m := p.left.last
  have z := S.positive_d _ p.left.first
  refine ⟨m,p.left.b,p.right.b,by linarith only [v,z],?_,p.width t,by rw [flip]; exact p.symm.width t,?_⟩
  · have s : span S j x y ≤ S.d j := Aspect.span m p.left.b p.right.b
    linarith only [s,t.little _ m]
  linarith only [v,z,t.lines _ p.left.first _ p.right.a _ p.left.a]

theorem Base.diam (p : Base S T i x y) : span S i x y ≤ S.d i :=
  Aspect.span p.mem p.left p.right

theorem Base.pace (p : Base S T i x y) : 0 < speed S i x y :=
  div_pos p.pos (S.positive_r _ p.mem)

theorem Base.eq (p : Base S T i x y) :
    S.r i*speed S i x y = span S i x y :=
  mul_div_cancel₀ _ (S.positive_r _ p.mem).ne'

end
end Voronoi.ChordSpeed
