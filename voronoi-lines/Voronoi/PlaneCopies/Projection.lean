import Voronoi.PlaneCopies.Active

/-!
# A local plane test on the graph of copies
-/

namespace Voronoi.PlaneCopies

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies Compression Exposure.Flow Towers
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E H : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N : R3} {t : Fin b ↪o Fin n}

theorem display (p : Seen T V E L) (simple : Simple V T.l E)
    (ne : r ≠ s) (colors : Colors T E r s) (w : Separated T V E U (LocalTravel.hops k)) :
    LocalPlanes.Display S (label T.l) (graph V E) U (records T V E) r s k := by
  refine ⟨roles p simple ne colors,fun _ m => GraphCopies.swap _ m,?_,?_⟩
  · intro j h i
    obtain ⟨x,m,rfl⟩ := mem_image.mp h
    rw [contacts p simple m]
    change S.Hit _ (label T.l (vertex V E false x)) (label T.l (vertex V E true x))
    rw [vertex_label p.copies m,vertex_label p.copies m]
    exact p.outer _ m i
  intro z _ i j lt e m f h a o
  obtain ⟨x,mx,rfl⟩ := mem_image.mp (OffsetWalks.mem_near.mp m).last
  obtain ⟨y,my,rfl⟩ := mem_image.mp (OffsetWalks.mem_near.mp h).last
  rw [contacts p simple mx,contacts p simple my,endpoint,endpoint,
    vertex_label p.copies mx,vertex_label p.copies my]
  exact w (GraphCopies.between p.copies simple mx my m h) lt a o

theorem simple [Fintype Z] (p : Seen T V E L) (g : Simple V T.l E)
    (ne : r ≠ s) (colors : Colors T E r s) (u : ‖U‖ = 1) (paths : LinearSlice.Paths m)
    (many : SlidePrice.need J (SlicePlans.loss d m) ≤ n)
    (lim : logStar (Fintype.card (Bool × Z))+2 ≤ J)
    (w : Separated T V E U (LocalTravel.hops (11*J+1))) :
    ThinAt V E (SlidePrice.price n J) := by
  obtain ⟨N,v,a,h⟩ := active u w
  exact GraphCopies.transfer p.copies g ((display p g ne colors h).thin v a paths many lim)

end
end Voronoi.PlaneCopies
