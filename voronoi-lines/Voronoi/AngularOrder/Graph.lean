import Voronoi.AngularOrder.Words

/-!
# One annulus selection for the two angular counts
-/

namespace Voronoi.AngularOrder

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L H : ℝ}
variable {n m h q F : ℕ} {P : Angles χ}
variable {I I₁ : Finset (Finset S.label)} {p : Plot.Parameters χ} {f : Model S p}
variable {e e' big : Bool} {b : Option Bool} {κ₁ : Type} {tag : Finset S.label → κ₁}
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
variable {G : Departure.Gauge}
open AngularTest
variable {u : Test p} {v : Finset S.label → R3} {g : Canopy.Net R3}
variable {w : g.Cell → ℕ} {D₁ D₂ : ℕ}
variable {B₀ : g.Cell}
variable {d₀ : Finset S.label → ℝ} {F₀ : Finset (S.label × S.label)}

def length (u : Test p) (D : ℕ) := Horizon.steps D (count u) + 2

theorem graph (c : Cells u f big I O v g)
    (q : Spatial.Packing (R3 × ℝ) (64*spacing u+2) D₁)
    (o : Branches.Traversal w) (t : Task u f I big v b) :
    Recurs I (w ∘ cell g f big v) (f.R.pair b) (fun _ => ()) (length u D₁)
      (charge u (levels S.n)) := by
  intro E A mem edge _ ord
  rcases E.eq_empty_or_nonempty with z|⟨a,ma⟩
  · exact Horizon.empty z _
  let a₀ : ↥E := ⟨a,ma⟩
  letI : Nonempty ↥E := ⟨a₀⟩
  have v₀ : Anchors.amount 0 D₁ (count u+1) ≤ length u D₁ := Nat.le_add_right _ _
  obtain ⟨B,d,r,y⟩ := Node.select o (a:=fun t x => cell g f big v (A t x)) ord
    (positive u) q v₀
  let Z := offset g f big v B
  have p (t) (x) : 0 < Z (A (r t) x) := (d.lo_pos t).trans_le (y t x).1
  have l (t : Fin (count u)) (x) : spacing u*d.hi 0 ≤ Z (A (r t.succ) x) :=
    (d.gaps (Fin.succ_pos t)).trans (y _ _).1
  have s := c.origin (mem (r 0) a₀) (p 0 a₀) (y 0 a₀).2
  apply Rows.graph (u:=u) (O:=O) (I:=I) (f:=f) (v:=v) (big:=big) (b:=b) (d₀:=Z)
    (k:=A (r 0) a₀) (A:=fun i => A (r i.succ))
  refine ⟨c.toPlace,c.mem (mem ..),t,fun _ _ => mem ..,fun _ _ => edge ..,
    fun i x => s.outer c (mem ..) (l i x),?_,?_⟩
  · intro i j h x b
    exact (mul_le_mul_of_nonneg_left (y i.succ x).2 (positive u).le).trans
      ((d.gaps (Fin.succ_lt_succ_iff.mpr h)).trans (y j.succ b).1)
  intro e h i x
  subst b
  have z : f.R.long e (A (r i.succ) x) = x.val := edge ..
  rw [←show f.R.atEnd e (A (r i.succ) x) = x.val.1 from congrArg Prod.fst z]
  exact long (s.outer c (mem ..) (l i x)) u (c.mem (mem ..))
    (s.distant c (mem ..) (mem (r 0) x) (l i x) (p 0 x) (y 0 x).2
      (z.trans (edge (r 0) x).symm)) (c.accurate _ (mem ..)) e

end
end Voronoi.AngularOrder
