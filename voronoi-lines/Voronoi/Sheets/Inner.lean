import Voronoi.Sheets.Supply
import Voronoi.Tilted.Tree

/-!
# From estimates on the records to an estimate on the triples
-/

namespace Voronoi.Sheets

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Rails Precision SpatialTree Portions
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {a t : Finset S.label → ℝ}
variable {A B : Finset ↥S.M} {i j k l : ↥S.M} {n m K D : ℕ}
variable {b : ↥S.M → ℕ} {x y z : ↥S.M → S.label} {R : ↥S.M → ℝ}
variable {X : Finset R3} {f : SpatialTree.Levels X} {s u v : ↥S.M → Node f}
variable {U : Finset ((S.label × S.label) × Node f)}
open Tables
variable {H : S.label × S.label → Finset (Node f)} {p q : ↥S.M → Node f}
variable {L : ℕ} {Y : R3} {g : ℕ → ℕ}

/-- The non-geometric part of the proof uses the partial order on
the spatial cells twice. The second use is on a different forest. -/
structure Page (S : Sample R3 χ) (a t : Finset S.label → ℝ)
    (n : ℕ) (b : ↥S.M → ℕ) (x y z : ↥S.M → S.label) : Prop where
  routes : Tilted.Routes S a t
  bands : Bands S a univ n b
  first : Side S a t univ n b x y z
  second : Side S a t univ n b y x z

variable (d : Page S a t n b x y z)
include d

theorem ledger (w : ∀ i, Tilted.Track S t i.val (p i) (q i))
    (H : S.label × S.label → Finset (Node f)) :
    ∃ s u v, Ledger S a t (needed S p q H) n b x y z s u v (archive (S:=S) H) := by
  obtain ⟨s,h,l⟩ := read w (x:=x) (y:=y) (fun i => (d.first.both _ (mem_univ i)).hit) H
  obtain ⟨u,j,m⟩ := read w (x:=x) (y:=z) (fun i => (d.first.both _ (mem_univ i)).long.hit) H
  obtain ⟨v,k,r⟩ := read w (x:=y) (y:=z) (fun i => (d.second.both _ (mem_univ i)).long.hit) H
  exact ⟨s,u,v,d.bands.sub (subset_univ _),d.first.sub (subset_univ _),d.second.sub (subset_univ _),
    h,j,k,l,m,r⟩

def toll (n D m h K G L : ℕ) := 2*(Tables.cost n D m h K G + (L+6)*K)+1

theorem carry (single : One univ b x y z K) (pack : Spatial.Packing R3 3 D)
    (t₀ : Rungs.Test (χ:=χ) m g) (cap : Travel.Cap S Y)
    (small : Returns S univ b x y L) :
    Powers.Carry S t (toll n D m (levels S.n) K (g (levels S.n)) L) := by
  obtain ⟨X,f,p,q,w⟩ := Tilted.tree d.routes
  refine ⟨_,_,Tilted.plan d.routes,X,f,p,q,fun i => (w i).scan,?_⟩
  apply supply w (fun i => d.routes.size3 i.property)
  intro H
  obtain ⟨s,u,v,l⟩ := ledger d w H
  have a₀ := l.count (single.sub (subset_univ _)) pack t₀ cap
    (L:=L) (fun _ _ => small _ (subset_univ _))
  rw [← mul_assoc]
  exact a₀.trans (Nat.mul_le_mul_right _ (archive_size H))

end
end Voronoi.Sheets
