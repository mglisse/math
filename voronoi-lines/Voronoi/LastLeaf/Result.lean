import Voronoi.LastLeaf.Cost

/-!
# Counting with a common far tree and one event per short key
-/

namespace Voronoi.LastLeaf

open Finset Timeline Endpoint Joint Menu Tickets Lookup Deadline
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable {last : ι → ι} {color : ι → κ}

variable {y : ι → ℕ} {far : α → Bool}
variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset (Date y)} {A : β → Finset ι}

variable {F : Bool → Family u α β}

structure Data (F : Bool → Family u α β) (far : α → Bool)
    (last : ι → ι) (color : ι → κ) : Prop where
  escape : ∀ a, Escape (F a) last
  split : ∀ a, Split (F a) far
  equal : ∀ a b i, vertex (F a) true i = vertex (F b) true i
  tree : ∀ a b i, let v := vertex (F a) true i
    (F a).tree v = (F b).tree v
  agrees : ∀ a i j, (F a).row i = (F a).row j → u i = u j → color i = color j

theorem Data.layout (g : Data F far last color) (a : Bool) :
    Layout (F a) (slot (F false)) := by
  have x : slot (F false) = slot (F a) := by
    funext i
    have e := g.tree false a i
    dsimp only at e
    unfold slot
    rw [e,g.equal false a i]
  rw [x]
  exact LastLeaf.layout _

variable [Fintype α] [Fintype β] [Fintype κ] [Nonempty ι]

theorem Data.count (g : Data F far last color) (r : Recover F) (h : ByColor F color M D)
    (p : ∀ a, (F a).Priced L) (m : Fintype.card β + (univ.image last).card ≤ M) :
    Fintype.card ι ≤ Deadline.cost L D * M := by
  let G := fun a => shell (F a) (slot (F false))
  have s : Common G id color :=
    ⟨fun _ => schedule ..,fun a => (g.layout a).agrees (g.agrees a),g.equal⟩
  obtain ⟨z⟩ := s.tables (fun a =>
    budget (g.escape a) (g.split a) (g.layout a) (p a) m) ((Nat.le_add_right ..).trans m)
  exact combine z s r h

/-- Count by rows and keys when an earlier key event escapes
every later room on a row. The far trees can branch arbitrarily. -/
theorem count (g : Data F far last color) (recov : Recover F) (loc : ByColor F color M D)
    (m : Fintype.card β + (univ.image last).card ≤ M)
    (vert : Fintype.card α ≤ 2^h) (card : Fintype.card ι ≤ 2^h)
    (rows : Fintype.card β ≤ 2^h) (test : ∀ a, (F a).Test b Joint.copies C) (r : ℕ) :
    Fintype.card ι ≤ Deadline.cost (Joint.price b r h C) D * M :=
  g.count recov loc (fun a => (test a).priced vert rows card r) m

end
end Voronoi.LastLeaf
