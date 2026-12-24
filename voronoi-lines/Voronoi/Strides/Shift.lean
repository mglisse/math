import Voronoi.Strides.Graph
import Voronoi.Heavy.Count

/-!
# Moving the origin for the branch test
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}

theorem translate (g : Group S c J a t) (O : R3) :
    Group (S.inUnits O one_pos) c J a t := by
  let T := S.inUnits O one_pos
  have r (i) : T.r i = S.r i := div_one _
  have s (i) : T.d i = S.d i := div_one _
  have e (i) : Guard.band T i = Guard.band S i := congrArg Dyadic.idx (r i)
  change Group T c J a t
  refine ⟨⟨g.pa,g.pt,fun i m => (s i).trans (g.size _ m),?_⟩,g.small,g.dir,g.near,?_,?_⟩
  · intro i mi
    rw [s]
    change Aspect.BandAt (fun x => (S.L x).inUnits O 1) 1 _
      i (Site.moved O 1 (S.X i)) (S.d i)
    simpa only [Aspect.BandAt,BroadAt,Site.inUnits_foot,Site.inUnits_residual,inv_one,one_smul]
      using g.band i mi
  · intro i mi x hx j mj y hy
    rw [Guard.normal_shift,Guard.normal_shift]
    exact g.cap _ mi _ hx _ mj _ hy
  intro i mi j mj
  rw [r,r,e,e]
  exact g.bands _ mi _ mj

theorem Repeat.translate (h : Repeat S t i j x y) (O : R3) :
    Repeat (S.inUnits O one_pos) t i j x y := by
  have r (i) : (S.inUnits O one_pos).r i = S.r i := div_one _
  have s (i) : (S.inUnits O one_pos).d i = S.d i := div_one _
  constructor
  · rw [r,r]
    exact h.rise
  · rw [r,r,Guard.normal_shift,Guard.normal_shift]
    exact h.turn₁
  · rw [r,r,Guard.normal_shift,Guard.normal_shift]
    exact h.turn₂
  · rw [s,Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right]
    exact h.left
  rw [s,Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right]
  exact h.right

end
end Voronoi.Strides
