import Voronoi.StationWalks.Equal
import Voronoi.Vane.Frame
import Voronoi.RisingRows.Test
import Voronoi.SmallStars.Simple

/-!
# Choosing the height direction perpendicular to the station axis
-/

namespace Voronoi.OpposedRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}

structure High (S : Sample R3 (some d)) (U : R3) (D : ℝ) : Prop where
  cap : Travel.Cap S U
  pos : 0 < D
  large : ∀ i ∈ S.M, 100000 * D ≤ S.r i
  common : Breadth.Common S (1/8)
  box : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ 201*D

def Pole (S : Sample R3 (some d)) (N : R3) :=
  ∀ i ∈ S.M, ∀ x ∈ i, 1/4 ≤ inner ℝ (normal S i x) N

/-- Project any one normal onto the plane perpendicular to U.
The cap on the line directions makes this projection long. -/
theorem High.frame (p : High S U D) (m : I ∈ S.M) (h : l ∈ I) (b : Bool) :
    ∃ f : Frame R3, f.e = axis U b ∧ Pole S f.N := by
  have v := p.cap.near _ m _ h
  have ortho : inner ℝ (normal S I l) (S.L l).u = 0 := by
    rw [real_inner_comm,normal_orth]
  obtain ⟨g,r,t,eq,_,w,u⟩ := Frame.euclidean.separated_axes p.cap.unit (norm_normal m h)
    ortho (by rw [abs_of_pos (by linarith only [v])]; linarith only [v]) 0
  rw [(S.L l).unit,abs_of_pos (by linarith only [v])] at u
  have val : inner ℝ (normal S I l) g.T = r := by
    rw [w.eq,inner_add_left,real_inner_smul_left,real_inner_smul_left,g.TT,g.NT]
    ring
  have pole : Pole S g.T := by
    intro j n x a
    have d := real_inner_le_norm (normal S I l - normal S j x) g.T
    rw [g.normT,mul_one,inner_sub_left,val] at d
    linarith only [d,p.common _ m _ h _ n _ a,u,v]
  cases b
  · exact ⟨(Vane.rotate g).flip,congrArg Neg.neg eq,pole⟩
  exact ⟨Vane.rotate g,eq,pole⟩

end
end Voronoi.OpposedRows
