import Voronoi.LocalPlanes.Slabs
import Voronoi.Log.Sparsity

/-!
# A hereditary bound on the pair graph
-/

namespace Voronoi.LocalPlanes

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count Exposure Exposure.Flow LinearSlice Log.Wall OffsetWalks OffsetOrder ParallelPlanes
open scoped Classical
noncomputable section

variable {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W : Finset S.label} {i j : S.label} {N X Y : R3} {A : Site R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {E T : Finset (S.label × S.label)} {e g z : S.label × S.label}
variable {L H : S.label × S.label → Fin b → ℝ} {B : Fin b → S.label × S.label → ℝ}
variable {D : S.label × S.label → Fin b → Finset S.label} {t : Fin b}
variable {f : View}
open scoped Topology
variable {c : ℝ} {a : Bool}

def edges {α : Type} [Fintype α] (F : α → α → Prop) : Finset (α × α) :=
  univ.filter (fun e => F e.1 e.2)

theorem mem_edges {α : Type} [Fintype α] {F : α → α → Prop} {e : α × α} :
    e ∈ edges F ↔ F e.1 e.2 := by simp [edges]

def fee (b J : ℕ) := 2*SlidePrice.price b J + 2*SlidePrice.price b J

theorem Table.sparse (p : Table S (edges F) N D r r' (11*J+1))
    (v : ‖N‖ = 1) (g : Active S N) (paths : Paths n)
    (many : SlidePrice.need J (SlicePlans.loss d n) ≤ b)
    (cap : Towers.logStar (Fintype.card S.label)+2 ≤ J) :
    Sparse univ F q (fee b J) := by
  have t := Log.Cut.Overlap.peel (E:=edges F) (v:=@ends S.label false) (w:=ends true)
    (n:=SlidePrice.price b J) (fun _ l => (p.sub l).thin v g paths many cap)
  refine Log.Charged.sparse (side:=fun i => S.color i = r) t ?_
    (fun x y h => ⟨(x,y),mem_edges.mpr h,rfl,rfl⟩)
  intro x y h
  obtain ⟨a,e⟩ := p.roles.color (x:=x) (y:=y) (mem_edges.mpr h)
  exact ⟨a,fun z => p.roles.diff (z.symm.trans e)⟩

end
end Voronoi.LocalPlanes
