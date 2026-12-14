import Voronoi.Overlap.Peel
import Voronoi.Log.Cover
import Voronoi.Exponent.BoundedStars
import Voronoi.Rate.Growth

/-!
# Recovering sparse covers with polynomial dependence on log n
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {E : Finset α} {v w : α → β} {V : Finset β} {F : β → β → Prop}
variable {side : β → Prop} [DecidableEq β]

theorem Charged.sparse (a : Charged E v w n)
    (left : ∀ ⦃x y⦄, F x y → side x ∧ ¬side y)
    (cover : ∀ ⦃x y⦄, F x y → ∃ e ∈ E, v e = x ∧ w e = y) :
    Sparse V F q (n+n) := by
  obtain ⟨L,R,cl,cr,access⟩ := a
  let G (x y : β) := F x y ∧ ∃ e ∈ L x, w e = y
  let H (y x : β) := F x y ∧ ∃ e ∈ R y, v e = x
  have l : Sparse V G q n :=
    Sparse.one_end (side:=side) (fun _ _ g => left g.1) L cl w fun _ _ g => g.2
  have r : Sparse V H q n := Sparse.one_end (side:=fun x => ¬side x) (fun _ _ g =>
    ⟨(left g.1).2,not_not.mpr (left g.1).1⟩) R cr v fun _ _ g => g.2
  refine (l.union r.symm).mono ?_
  intro x y f
  obtain ⟨e,he,rfl,rfl⟩ := cover f
  exact (access _ he).imp (fun t => ⟨f,e,t,rfl⟩) fun t => ⟨f,e,t,rfl⟩

namespace Cut.Overlap

open Rate

theorem expand_poly (b : ℕ) {f : ℕ → ℕ} (a : Poly f) : Poly (fun q => expand b (f q)) :=
  (Poly.const _).add ((Poly.const _).mul ((Poly.const _).mul a))

theorem words_poly (b : ℕ) : Poly (wordCost b) := by
  have lg : Poly (Nat.log 2) := Poly.var.mono (Nat.log_le_self 2)
  exact ((Poly.const _).mul ((Poly.const _).mul
    (((Poly.const _).add ((lg.add (Poly.const _)).mul (Poly.const _))).pow b))).mul
    (Poly.const _)

theorem cost_poly (b : ℕ) : Poly (cost b) :=
  (Poly.const _).mul (expand_poly b (expand_poly b (words_poly b)))

end Cut.Overlap

end Voronoi.Log
