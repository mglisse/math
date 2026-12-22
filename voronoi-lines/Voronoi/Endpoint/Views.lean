import Voronoi.Endpoint.Timeline

/-!
# The two event chains seen by a split
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork


def name (P : α → Finset ι) (a : Bool) (v : Fork g A) :=
  g.tag P (side a v.edge) v.level v.key

def pair (P : α → Finset ι) (v : Fork g A) := (v.name P false,v.name P true)

def grade (P : α → Finset ι) (a : Bool) (v : Fork g A) :=
  g.rank P (side a v.edge) v.level v.key

theorem pair_side (P : α → Finset ι) (a : Bool) (v : Fork g A) :
    side a (v.pair P) = v.name P a := by cases a <;> rfl

theorem label (P : α → Finset ι) (a : Bool) (v : Fork g A) :
    (v.name P a).1 = side a v.edge := rfl

theorem own (q : g.Due A P) (v : Fork g A) (a : Bool) : g.Good P (v.name P a) :=
  g.good P (g.active q v a)

theorem score (q : g.Due A P) (v : Fork g A) (a : Bool) :
    tier (v.name P a).2 = v.grade P a := g.tag_tier P (g.active q v a)

theorem ordered (P : α → Finset ι) : Plot.Ordered (grade (g := g) (A := A) P) := by
  intro a u v h
  unfold grade
  rw [same_edge h,← show g.rank P (side a v.edge) v.level u.key =
    g.rank P (side a v.edge) v.level v.key from congrArg tier (g.same_bin P (up h a))]
  exact g.rank_mono P _ _ h.1

theorem identity (q : g.Due A P) (s : u ≤ v) (a : Bool) :
    u.name P a = v.name P a ↔ u.grade P a = v.grade P a := by
  constructor
  · intro l
    rw [← score q,← score q,l]
  · intro r
    have m := g.active q u a
    unfold grade at r
    unfold name
    rw [same_edge s] at m r ⊢
    exact g.stable P m s.1 (up s a) r

variable [Nonempty ι]

/-- At each endpoint the reference event lies in the correct projected cell. -/
def Sees (v : Fork g A) (z : Tag α ι × Tag α ι) :=
  v.edge = labels z ∧ g.track z v.level v.key

theorem Sees.mark (h : v.Sees z) : g.mark A z v.level := g.at_fork h.1 h.2

theorem own_pair (q : g.Due A P) (v : Fork g A) : v.Sees (v.pair P) := by
  refine ⟨rfl,fun a => ?_⟩
  rw [pair_side]
  exact (g.loc P (g.active q v a)).symm

theorem Sees.higher (h : u.Sees z) (m : u ≤ v) : v.Sees z := by
  have e := (same_edge m).symm.trans h.1
  refine ⟨e,fun a => ?_⟩
  rw [← e]
  exact (up m a).symm.trans (by rw [e]; exact g.tracks h.2 m.1 a)

theorem comparable (m : u.Sees z) (n : v.Sees z) (q : u.level ≤ v.level) :
    u ≤ v := by
  refine ⟨q,?_⟩
  rw [place,place,m.1,n.1,g.together_at (g.tracks m.2 q) n.2]

theorem distinguish (m : u.Sees z) (n : v.Sees z) (q : u.level = v.level) : u = v :=
  le_antisymm (comparable m n q.le) (comparable n m q.ge)

end Fork

end
end Voronoi.Endpoint
