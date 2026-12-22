import Voronoi.Endpoint.Intervals

/-!
# A graph test on split levels with bounded repetition of a label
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

/-- In each role a vertex has at most L partners of any one original label. -/
def Copies (H : Finset (Tag α ι × Tag α ι)) (L : ℕ) :=
  ∀ a : Bool, ∀ c : Tag α ι, ∀ e : α × α, (H.filter
    fun z => side a z = c ∧ labels z = e).card ≤ L

namespace Grid

variable [Nonempty ι] (g : Grid p)

def spot (c : Tag α ι) (t : ℕ) := g.center c.1 t (ref c)

def square (z : Tag α ι × Tag α ι) (t : ℕ) := (g.spot z.1 t,g.spot z.2 t)

theorem at_square (m : g.track z t i) : g.duo (labels z) t i = g.square z t :=
  Prod.ext (m false) (m true)

theorem square_side (z : Tag α ι × Tag α ι) (t : ℕ) (a : Bool) :
    side a (g.square z t) = g.spot (side a z) t := by cases a <;> rfl

theorem copies [Fintype ι] (k : 1 ≤ K) (pack : Packing E (8*K+2) D)
    (cmp : Comparable p A K)
    (met : ∀ z ∈ H, ∃ i ∈ A (labels z), g.track z t i)
    (one : ∀ z ∈ H, ∀ w ∈ H, labels z = labels w → g.square z t = g.square w t → z = w) :
    Copies H (D*2) := by
  intro a c e
  let R := H.filter fun z => side a z = c ∧ labels z = e
  have x (z) (m : z ∈ R) : ∃ i ∈ A e, g.duo e t i = g.square z t ∧
      g.center (side a e) t i = g.spot c t := by
    obtain ⟨h,l,r⟩ := mem_filter.mp m
    obtain ⟨i,u,v⟩ := met z h
    rw [← r,← l]
    refine ⟨i,u,g.at_square v,?_⟩
    rw [← g.duo_side,g.at_square v,g.square_side]
  rcases R.eq_empty_or_nonempty with h|h
  · rw [show H.filter (fun z => side a z = c ∧ labels z = e) = ∅ from h]; simp
  obtain ⟨z,m⟩ := h
  obtain ⟨i,u,_,r⟩ := x _ m
  obtain ⟨V,l,s⟩ := g.sheet k pack cmp u a t
  refine le_trans (card_le_card_of_injOn (fun z => g.square z t) ?_ ?_) l
  · intro w hw
    obtain ⟨j,b,y,y'⟩ := x _ hw
    change g.square w t ∈ V
    exact y ▸ s _ b (y'.trans r.symm)
  · intro v hv w hw d
    obtain ⟨y,_,b⟩ := mem_filter.mp hv
    obtain ⟨l,_,q⟩ := mem_filter.mp hw
    exact one v y w l (b.trans q.symm) d

variable [Fintype α] [Fintype ι]

/-- Every edge has a witnessed split in each ordered block.
No global separation between the two data points at one occurrence is assumed. -/
def Test (A : α × α → Finset ι) (L b C : ℕ) := ∀ H : Finset (Tag α ι × Tag α ι), Copies H L →
  (∃ x : Fin b → H → ℕ, (∀ i z, g.mark A z.val (x i z)) ∧
    ∀ i j, i < j → ∀ e f, x i e < x j f) → Cheap H C

end Grid

end
end Voronoi.Endpoint
