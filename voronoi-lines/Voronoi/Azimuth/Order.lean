import Voronoi.Azimuth.Spatial
import Voronoi.Azimuth.Cover

/-!
# The normal order with spatial orders inside its cells
-/

namespace Voronoi.Azimuth

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {p : Axial.Parameters} {C₀ : Axial.Mesh p}
variable {g : Finset S.label → Finset S.label}
variable {N₁ : Finset S.label → R3}
variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

def Ready (A₀ : Test p) (M c η J : ℝ) (S : Sample R3) :=
  ∃ D U a t, Window S D c η J U a t ∧ A₀.property S (M*D)

theorem order (V : Motion) (A₀ : Test p) (e : Descent.Params c ε η J K H)
    (pk : 10000000000000000 ≤ K) (tiny : 4*c ≤ p.ε) (pos : 0 ≤ M) :
    Guard.Bound (χ:=none) (Ready A₀ M c η J) := by
  obtain ⟨m,b,g,sl,d⟩ := within_cell V e.toSetup (by linarith only [e.high]) K
  obtain ⟨R,h⟩ := gaps p M
  obtain ⟨D₀,pack⟩ := Spatial.packing R3 (8*R+2)
  obtain ⟨L,mesh⟩ := Spatial.packing R3 4000
  have fee := A₀.slow
  obtain ⟨f,slow,pay⟩ := Ribbon.count_cover m (Registers.costs
    (χ:=none) (Orders.Space.need D₀ (A₀.steps+2)*(b+1)+1) _ (fee.add sl))
  have placed : Guard.Bound (χ:=none) (fun S => ∃ D U a t w,
      Window S D c η J U a t ∧ Grid p S D w ∧ A₀.property S (M*D)) := by
    refine ⟨f,slow,?_⟩
    rintro S ⟨D,U,a,t,w,v,y,u⟩
    letI : DecidableEq R3 := Classical.typeDecidableEq _
    obtain ⟨ι,Z,t₀,c₀,rates⟩ := y.tally h A₀ u pos le_rfl
    obtain ⟨r,inj,lim⟩ := Registers.spatial (S:=S) (v:=w)
      (by linarith only [h.big] : 0 < R) pack rates
    apply pay S
    suffices z : ∀ k ∈ S.M.image (r ∘ w), Ribbon.Cover
        (fun Y => Ribbon.Schedule Y b (g (levels S.n))) m (Ribbon.group S (r ∘ w) k) by
      obtain ⟨l,size,cov⟩ := Registers.stack (S:=S) c₀ lim z
      exact ⟨l,size,fun I s ne f => cov I s ne f⟩
    intro k _
    let Y := Ribbon.group S (r ∘ w) k
    have sub : Y.M ⊆ S.M := filter_subset _ _
    apply d
    refine (v.sub sub).plan e pk (y.small sub ?_)
    intro i hi j hj
    exact inj (mem_image_of_mem _ (sub hi)) (mem_image_of_mem _ (sub hj))
      ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  refine placed.partition (L*2+1) ?_
  rintro S ⟨D,U,a,t,v,u⟩
  obtain ⟨z,l⟩ := heads S
  obtain ⟨g,f₁,k,h⟩ := (spacing (S:=S) z v.pos).group mesh
  refine ⟨ℕ,f₁,?_,?_⟩
  · have sub : S.M.image f₁ ⊆ range (L*2+1) := by
      intro r t
      obtain ⟨i,m,rfl⟩ := mem_image.mp t
      exact mem_range.mpr (k i m)
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have sub : (S.piece f₁ i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨D,U,a,t,z ∘ g,v.sub sub,(v.sub sub).grid e.toSetup tiny (l.sub sub) (h.restrict i),
    A₀.sub sub u⟩

end
end Voronoi.Azimuth
