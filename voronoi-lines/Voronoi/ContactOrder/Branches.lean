import Voronoi.ContactOrder.Direction
import Voronoi.Short.Resources

/-!
# Testing the later marks by motion of both feet or by angle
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

variable {O N : R3} 
open Height

def widen (A : Annuli b K) : Annuli b (K/16) where
  core := A.core
  lo k := A.lo k/16
  hi := A.hi
  core_pos := A.core_pos
  lo_pos k := by have := A.lo_pos k; positivity
  valid k := by linarith only [A.lo_pos k,A.valid k]
  near k := by linarith only [A.near k]
  gaps := by intro i j h; linarith only [A.gaps h]

abbrev relocate (S : Sample R3 χ) (O : R3) := S.inUnits O one_pos

theorem shift_X (S : Sample R3 χ) (O : R3) (i) :
    (relocate S O).X i = S.X i-O := by
  change Site.moved O 1 (S.X i) = _
  rw [Site.moved,inv_one,one_smul]

theorem sides {z : S.label} (p : z = e.1.1 ∨ z = e.2.1) : ∃ a, z = site e a :=
  p.elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)

theorem shifted_hit (a : visits e i) (O : R3) :
    (relocate S O).Hit i e.1.1 e.2.1 :=
  ⟨a.mem,a.inc false,a.inc true,(a.direct false).ne⟩

namespace Cluster
variable (c : Cluster P H O N δ) (u : P.Valid H L) (v : e ∈ H)
open NearFoot.Cheap
include c u v

theorem angle (k a) (cap : P.A.hi k ≤ δ/100)
    (low : dist (S.Q (P.next e k) (site e a)) O < δ*(P.A.lo k/16)/4) :
    NearFoot.Cheap.Flag (relocate S O) N δ (widen P.A) true k e.1.1 e.2.1 := by
  let i := P.next e k
  let t := ‖P.V e k a‖
  let X := (relocate S O).X i
  have g : t/2 ≤ ‖Height.h N X‖ ∧ ‖Height.h N X‖ ≤ 2*t ∧
      Height.z N X ∈ Set.Icc (1/2:ℝ) 3 := by
    unfold X
    rw [shift_X]
    exact c.projected u v k a cap
  obtain ⟨l,r,h,w⟩ := g
  have hp : 0 < Height.z N X := by linarith only [h]
  have x : P.A.lo k/16/6 ≤ Polar.β (relocate S O) N i := by
    change _ ≤ ‖Height.h N X‖ / Height.z N X
    rw [le_div_iff₀ hp]
    have m : P.A.lo k ≤ t := (u.length _ v k a).1
    linarith only [l,m,P.A.lo_pos k,mul_le_mul_of_nonneg_left w (P.A.lo_pos k).le]
  have y : Polar.β (relocate S O) N i ≤ 4*P.A.hi k := by
    change ‖Height.h N X‖ / Height.z N X ≤ _
    rw [div_le_iff₀ hp]
    have m : t ≤ P.A.hi k := (u.length _ v k a).2
    linarith only [r,m,mul_le_mul_of_nonneg_right h (P.A.hi_pos k).le]
  refine ⟨i,⟨shifted_hit (u.outer _ v k) O,hp,lt_of_lt_of_le (by have := P.A.lo_pos k; positivity) x,
    y.trans (by linarith only [cap,c.pos]),?_⟩,x,y⟩
  intro z hz
  obtain ⟨d,rfl⟩ := sides hz
  rw [Sample.shift]
  have q : 0 < t := u.cost v k a
  exact (c.both u v k a low d).trans (by
    change δ*t/8 ≤ δ*‖Height.h N X‖
    linarith only [mul_le_mul_of_nonneg_left l c.pos.le,mul_pos c.pos q])

theorem flag (k) (split : P.A.hi k ≤ δ/100 ∨ 16 ≤ P.A.lo k) :
    ∃ b, NearFoot.Cheap.Flag (relocate S O) N δ (widen P.A) b k e.1.1 e.2.1 := by
  by_cases g : ∀ a, δ*(P.A.lo k/16)/4 ≤ dist (S.Q (P.next e k) (site e a)) O
  · refine ⟨false,P.next e k,shifted_hit (u.outer _ v k) O,?_⟩
    intro z hz
    obtain ⟨d,rfl⟩ := sides hz
    rw [Sample.shift]
    exact ⟨g d,(c.upper u v k d).trans (show 2*P.A.hi k ≤ 6*P.A.hi k by
      linarith only [P.A.hi_pos k])⟩
  push Not at g
  obtain ⟨a,l⟩ := g
  exact ⟨true,c.angle u v k a (split.resolve_right fun h => l.not_ge (c.large u v k h a)) l⟩

end Cluster

end
end Voronoi.ContactOrder
