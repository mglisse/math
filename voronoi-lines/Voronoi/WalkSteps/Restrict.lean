import Voronoi.WalkSteps.Along

/-!
# From a small neighborhood to a single list of ordered observations
-/

namespace Voronoi.WalkSteps

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Synchrony
open scoped Classical
noncomputable section

variable {χ : Option ℕ} {S : Sample R3 χ} {x y z : S.label}
variable {c ε η J s : ℝ} {w : Finset S.label → ℝ}
variable {F G : S.label → S.label → Prop} {n m k l : ℕ}
variable {i j : Fin n} {U W E : Finset (S.label × S.label)} {e f : S.label × S.label}
variable {d₀ : LocalSteps S c ε η J s w F n}

def pick (sub : ∀ a ∈ W, F a.1 a.2) (e : Edges (graph W)) : Edges F :=
  ⟨e.val,sub _ e.property⟩

def rowAt (d : LocalSteps S c ε η J s w F n) (i : Fin n) (e : S.label × S.label) :=
  if h : F e.1 e.2 then d.row i ⟨e,h⟩ else ∅

theorem row_mem (d : LocalSteps S c ε η J s w F n) (i : Fin n) (e : Edges F) :
    rowAt d i e.val = d.row i e := dif_pos e.property

def views (d : LocalSteps S c ε η J s w F n) (t : Fin m → Fin n)
    (W : Finset (S.label × S.label)) : Ribbon.Rows S (graph W) m :=
  fun i e => rowAt d (t i) e.val

def observation (d : LocalSteps S c ε η J s w F n) (i : Fin n) (e : S.label × S.label) :=
  S.X (rowAt d i e)

theorem local_order (d : LocalSteps S c ε η J s w F n)
    (sub : ∀ a ∈ E, F a.1 a.2)
    (walk : ∀ e ∈ W, ∀ f ∈ W, OffsetWalks.Steps E e l f)
    {t : Fin m → Fin n} (p : Spaced t l) :
    ∃ d' : Steps S c ε η J s w (graph W) m, Facing.Directional d' d.V ∧
      d'.row = views d t W := by
  have within : ∀ a ∈ W, F a.1 a.2 := fun e m => sub e (walk e m e m).last
  let f := pick within
  have sep (i j) (lt : i < j) (e g : Edges (graph W)) :
      Reading.Separated c d.V (takeAt d (t i) (f e)) (takeAt d (t j) (f g)) :=
    along d sub (walk _ e.property _ g.property) (p lt) _ _
  let a : Steps S c ε η J s w (graph W) m :=
    ⟨d.setup,d.dir,d.cap,d.size,fun i e => d.row (t i) (f e),
      fun i e => d.which (t i) (f e),fun i e => Reading.t d.V (takeAt d (t i) (f e)),
      fun _ _ => d.pin _ _,
      fun i j lt e g => swing d.setup.pos d.unit (S.positive_r _ (d.pin _ _).hit.mem)
        (sep i j lt e g),
      fun _ _ lt e => d.same (p.inc lt) (f e)⟩
  refine ⟨a,⟨d.unit,fun _ _ => rfl,fun _ _ h e g => (sep _ _ h e g).1,
    fun _ _ h e g => (sep _ _ h e g).2⟩,?_⟩
  funext i e
  exact (row_mem d _ (f e)).symm

end
end Voronoi.WalkSteps
