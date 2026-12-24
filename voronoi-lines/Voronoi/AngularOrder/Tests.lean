import Voronoi.AngularOrder.Graph

/-!
# Counting disjoint balls and looking up at a leaf
-/

namespace Voronoi.AngularOrder

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

open Breadth Paths ShortPairs Tickets SpatialTree Voronoi.Plot Plot.Model Dial Rings
variable {χ : Option ℕ} {depth₀ : ℕ}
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

structure Budgeted (u : Test p) (h n : ℕ) : Prop where
  positive : 1 ≤ n
  prices : Needle.Available (χ:=χ) h n
  costs : ∃ B C D, Spatial.Packing R3 8 B ∧ Spatial.Packing (R3 × ℝ) (shade u) C ∧
    Spatial.Packing (R3 × ℝ) (64*spacing u+2) D ∧ Canopy.cost B C ≤ n ∧
    Depot.Allowed h n (length u D) (charge u h)

theorem budget (u : Test p) (pz : Agreement.Bound (depth₀+1) p.angles.labels) :
    Needle.Uniform (Budgeted u) (Agreement.Bound depth₀) := by
  obtain ⟨B,h⟩ := Spatial.packing R3 8
  obtain ⟨C,c⟩ := Spatial.packing (R3 × ℝ) (shade u)
  obtain ⟨D,d⟩ := Spatial.packing (R3 × ℝ) (64*spacing u+2)
  have a : Agreement.Bound depth₀ u.rate :=
    (Agreement.Bound.const _).mul ((Recursive.earlier pz).add (.const _))
  have g : Agreement.Bound depth₀ (charge u) := (OneBand.density a).mul (.const _)
  have f := Once.expense (length u D) g
  obtain ⟨g,r,v⟩ := ((Needle.Uniform.fixed (Agreement.Bound depth₀) 1).and (Needle.prices_at (χ:=χ) depth₀)).and
    (Needle.Uniform.fixed (Agreement.Bound depth₀) (Canopy.cost B C))
  refine ⟨_,r.add f,?_⟩
  intro l n a
  obtain ⟨⟨y,z⟩,w⟩ := v _ _ ((Nat.le_add_right ..).trans a)
  exact ⟨y,z,B,C,D,h,c,d,w,Depot.allowed (Nat.le_add_left _ _) ((Nat.le_add_left ..).trans a)⟩

theorem lookup (a : Budgeted u (levels S.n) n) (z : Partner.Facts f I O big)
    (v : Finset S.label → R3) (y : ∀ i ∈ I, dist (v i) (normalAt f i) ≤ 2*radius u f big i) :
    Sight.Select I n (Sight.Lookup f.R (Guard.band S) v (levels S.n) n) := by
  obtain ⟨_,_,_,x,c,d,b,h⟩ := a.costs
  apply ((choose x c z y).mono b).map
  rintro J j _ ⟨g,l⟩
  obtain ⟨w,_,o⟩ := Node.walks g.f
  refine ⟨g.Cell,ℕ,inferInstance,inferInstance,w,cell g f big v,g.leaf ∘ v,o.left,
    ⟨⟨_,_,h,?_⟩,?_,?_⟩,fun _ _ => g.contains ..,fun _ _ _ _ e => congrArg g.leaf e⟩
  · intro e
    exact graph l d o.left (b:=some e) (by intro t; cases t)
  · intro e _ mi _ mj p _ q
    exact (l.same mi mj p q).2
  intro e _ mi _ mj p _ q
  exact (l.same mi mj p q.le).1

theorem disjoint (a : Budgeted u (levels S.n) n) (z : Partner.Facts f I O true)
    (y : ∀ i ∈ I, Bend.Big f i) :
    Sight.DisjointTest I f.R (Guard.band S) (normalAt f) (radius u f true) (levels S.n) n := by
  have pos (i) (mi : i ∈ I) : 0 ≤ radius u f true i :=
    (mul_pos (mul_pos (by norm_num) u.pos) (actual f true (z.mem mi))).le
  refine ⟨pos,?_⟩
  intro J j s
  obtain ⟨_,_,_,x,c,d,b,h⟩ := a.costs
  have v (i) (mi : i ∈ J) : dist (normalAt f i) (normalAt f i) ≤ 2*radius u f true i := by
    rw [dist_self]
    exact mul_nonneg (by norm_num) (pos _ (j mi))
  apply ((choose x c (z.sub j) v).mono b).map
  rintro L k _ ⟨g,l⟩
  obtain ⟨w,_,o⟩ := Node.walks g.f
  have big (i) (m : i ∈ L) := y _ (j (k m))
  refine ⟨ℕ,inferInstance,w ∘ cell g f true (normalAt f),_,_,h,?_,
    local_price l big (a.prices rfl f.roles f.measured) o.left⟩
  intro r
  apply graph l d o.left
  exact fun _ => ⟨rfl,rfl,big,Separated.sub s k⟩

end
end Voronoi.AngularOrder
