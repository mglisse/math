import Voronoi.Stations.Transfer

/-!
# Angular tests for a bipartite graph with one pinned role
-/

namespace Voronoi.Stations

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}
variable {b : Frame R3} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {side : S.label → Prop} {A₀ : Fin n → S.label → S.label → Finset S.label}
variable {G : S.label → S.label → Prop}
open Synchrony

/-- The order on edges with the same first label suffices to orient
the graph. Radius monotonicity on one edge is a separate hypothesis. -/
structure First (S : Sample R3 χ) (b : Frame R3) (c ε η J s : ℝ)
    (w : Finset S.label → ℝ) (F : S.label → S.label → Prop)
    (A₀ : Fin n → S.label → S.label → Finset S.label) : Prop where
  setup : Setup c ε η J
  dir : Aligned S c
  cap : Common S c
  size : ∀ i ∈ S.M, S.d i ≤ w i
  sides : ∃ side : S.label → Prop, ∀ ⦃x y⦄, F x y → side x ∧ ¬side y
  pin : ∀ r ⦃x y⦄, F x y → Pin S ε s (w (A₀ r x y)) (A₀ r x y) x y x
  same : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y⦄, F x y → S.r (A₀ r x y) ≤ 2*S.r (A₀ r' x y)
  left : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y z⦄, F x y → F x z →
    OrderAt S b c w (A₀ r x y) x (A₀ r' x z) x

def AngleTest (c : ℝ) (n : ℕ) (f : ℕ → ℕ) :=
  ∀ q (S : Sample R3 χ) ε η J s w F, LocalSteps S c ε η J s w F n → Sparse univ F q (f (levels S.n))

theorem First.both (d : First S b c ε η J s w F A₀) (test : AngleTest (χ:=χ) c n f)
    (right : ∀ ⦃r r'⦄, r < r' → ∀ ⦃x y z⦄, F x y → F z y →
      OrderAt S b c w (A₀ r x y) x (A₀ r' z y) z) (q : ℕ) :
    Sparse univ F q (f (levels S.n)) := by
  obtain ⟨side,l⟩ := d.sides
  refine test q S ε η J s w F ⟨d.setup,d.dir,d.cap,d.size,fun i e => A₀ i e.val.1 e.val.2,
    fun _ e => e.val.1,b.e,b.norme,fun i e => d.pin i e.property,?_,
    fun _ _ lt e => .inl (d.same lt e.property)⟩
  rintro i j lt u ⟨⟨x,y⟩,a⟩ ⟨⟨z,v⟩,p⟩ h k
  change F x y at a
  change F z v at p
  change u = x ∨ u = y at h
  change u = z ∨ u = v at k
  rcases h with rfl|rfl <;> rcases k with rfl|rfl
  · exact d.left lt a p
  · exact ((l p).2 (l a).1).elim
  · exact ((l a).2 (l p).1).elim
  exact right lt a p

def charge (n : ℕ) (f : ℕ → ℕ) := fun h => n*1+f h

theorem charge_slow (n : ℕ) (a : Slow f) : Slow (charge n f) := (Slow.const _).add a

theorem Series.angular (d : Series S b s F (n*9+1)) (g : Caps S b)
    (p : First S b c ε η J s w F d.row) (a : AngleTest (χ:=χ) c n f) (q : ℕ) :
    Sparse univ F q (charge n f (levels S.n)) := by
  obtain ⟨side,l⟩ := p.sides
  let row := fun r => d.row (start r)
  have inc : StrictMono (@start n) := fun _ _ lt => Ribbon.later lt _ _
  have sub : First S b c ε η J s w d.keep row :=
    ⟨p.setup,p.dir,p.cap,p.size,⟨side,fun _ _ h => l h.1⟩,fun _ _ _ h => p.pin _ h.1,
      fun _ _ lt _ _ h => p.same (inc lt) h.1,
      fun _ _ lt _ _ _ h k => p.left (inc lt) h.1 k.1⟩
  exact d.cost g l (sub.both a (fun i j lt _ _ _ h k =>
    d.transfer g p.setup.tiny i j lt h.1 k (p.left (first i) h.1 h.1)) q)

end
end Voronoi.Stations
