import Voronoi.PathLists.List

/-!
# Proving the required budget for every set of greedy visits
-/

namespace Voronoi.PathLists

open Finset Exponent Exponent.Count SpatialTree Exponent.Spatial Branches CellLists Timeline
open scoped Classical
noncomputable section

variable {E α ι κ ν : Type} [MetricSpace E] {S : Finset E} {f : Levels S}
variable {I J : Finset ι} {e : ι → α × α} {p q r : ι → Node f} {t : ι → ν}
variable {w w' : Node f → ℕ} {u : κ → Node f} {v : ν → κ}
variable {B : α × α → Finset ν} {ρ : α × α → ν → κ} {a : α × α → ν → Node f}
variable {H : α × α → Node f → Node f → Prop}
variable {b n C D K L h m N F : ℕ} {R : ℝ}

open FourthGrid (fee)

theorem ready [Fintype α] (z : Uses I p q r e H) (tr : Traversal w)
    (card : I.card*2 ≤ 2^h) (size : Fintype.card α ≤ 2^h) (o : 1 ≤ R)
    (pack : Packing (E × ℝ) (64*(8*1+2)^4) D)
    (pk : Packing (E × ℝ) (64*(8*(1*R)+2)^4) m) (pb : 0 < b)
    (test : PathGrid.PathTest H h (D*2) b C R) :
    CellLists.Ready I (w ∘ p) (w ∘ q) e (fun _ => ())
      (2*fee D m b h) (2*(fee D m b h*C)) := by
  intro J sub apart ν _ _ _ t cl
  obtain ⟨i,_,_⟩ := cl.onto (Classical.arbitrary ν)
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨T,ne,y,v,ord,eq,seen⟩ := list cl tr r
  let u : ↥T → Node f := Subtype.val
  letI : Nonempty ↥T := ne.to_subtype
  letI order : LinearOrder ↥T := LinearOrder.lift' (w ∘ u) ((PathGrid.injective tr).comp Subtype.val_injective)
  have st : @StrictMono ↥T ℕ order.toPreorder _ (w ∘ u) := fun _ _ h => h
  have sm : @Monotone ν ↥T _ order.toPreorder v := by
    intro i j h
    apply st.le_iff_le.mp
    exact ord.monotone h
  obtain ⟨ρ,a,g⟩ := select (u:=u) (v:=v) (z.sub sub) apart cl eq seen
  have small : Fintype.card ↥T ≤ 2^h := (Fintype.card_coe _).trans_le
    (y.trans ((Nat.mul_le_mul_right _ (card_le_card sub)).trans card))
  exact g.budget tr st sm small size o pack pk pb test

end
end Voronoi.PathLists
