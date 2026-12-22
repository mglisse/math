import Voronoi.ContactOrder.Annuli

/-!
# The separated chart test needs only the two winning lines
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}
open Local

namespace Patch
variable (u : Patch P H L η B δ)
include u

open Log

theorem panel (m : e ∈ H) (g : Frame R3) (gn : g.N = Frame.direction (axis P B e))
    (near : ∀ w ∈ H, ∀ k, ‖dir P B w k-g.T‖ ≤ 601*δ)
    (test : Distant.FarTest R3 0 n (10000+1) (2000*δ)) :
    Panel (fun G : TestGraph S 0 => ∀ f, projectedPairs H (G.x f) (G.y f))
      (Fin b) (Exposure.charge 0 n d₀) := by
  have pos : 0 < 1000*δ := mul_pos (by norm_num) u.posδ
  obtain ⟨Y,r₀,good⟩ := Exposure.realize
    (Exposure.room S B (S.Y B (P.base e)) pos (rings P B u.posK))
  let c (k : Fin b) :=
    Local.slope B g (S.Y B (P.base e)) g.T ((rings P B u.posK).lo k) ∘ Y.1
  refine ⟨c,c,?_⟩
  intro G h
  have left : ∀ i, ∃ w ∈ H, G.i i = site w false := by
    intro i
    obtain ⟨r,rfl⟩ := G.usedL i
    obtain ⟨w,z,x,_⟩ := projected_mem (h r)
    exact ⟨w,z,x.symm⟩
  have right : ∀ i, ∃ w ∈ H, G.j i = site w true := by
    intro i
    obtain ⟨r,rfl⟩ := G.usedR i
    obtain ⟨w,z,_,x⟩ := projected_mem (h r)
    exact ⟨w,z,x.symm⟩
  have l := u.anchors m false (l:=G.i) left
  have r := u.anchors m true (l:=G.j) right
  rw [← gn] at l r
  have f : 0 < ‖axis P B e‖ := lt_of_lt_of_le (by norm_num) (u.full_chord m)
  exact (u.trail m g.normT near G h).distant pos (by linarith) good r₀ (by norm_num) test l r
    ((by norm_num : (1:ℝ)/10000 ≤ 1/1).trans (u.full_chord m))
    (gn.symm ▸ Frame.dir_eq f)

theorem sparse (m : e ∈ H) (p : roles H)
    (close : ∀ w ∈ H, ∀ k j, ‖dir P B w k-dir P B e j‖ ≤ δ)
    (test : Distant.FarTest R3 0 n (10000+1) (2000*δ)) (many : Middle.layers (Exposure.charge 0 n d₀) ≤ b) :
    Cheap H (L*Orders.density (Display.cost b)) := by
  let k := (⟨0,u.many⟩ : Fin b)
  obtain ⟨G,eq,h⟩ := u.perpendicular m k
  have near (w) (m' : w ∈ H) (j) : ‖dir P B w j-G.T‖ ≤ 601*δ := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (dir P B w j) (dir P B e k) G.T,
      close w m' j k,h]
  have pin : projectedPairs H e.1.1 e.2.1 :=
    mem_image.mpr ⟨e,m,rfl⟩
  refine counted u.copies (Panel.anchored (q:=0) (projected_roles p u.toValid m)
    many pin ((u.panel m G eq near test).mono ?_))
  exact fun _ h => h.1

end Patch
end
end Voronoi.ContactOrder
