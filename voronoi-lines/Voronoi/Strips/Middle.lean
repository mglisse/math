import Voronoi.Strips.Packing

/-!
# A whole intermediate row lies strictly below the shared ancestor
-/

namespace Voronoi.Strips

open Finset SpatialTree Exponent Exponent.Count Exponent.Spatial
open scoped Classical
noncomputable section

variable {E ι γ β : Type} [MetricSpace E] {S : Finset E} {f : Levels S} {A B C : Node f}
variable {K H R : ℝ} {D n m h b t : ℕ} {O : E}
variable {w : Node f → ℕ} {a : Fin m → γ → Node f} {T : Finset (Fin m)}

def Ordered (w : Node f → ℕ) (a : Fin m → γ → Node f) :=
  ∀ i j, i < j → ∀ u v, w (a i u) < w (a j v)

theorem three {Y : Type} (y : Fin m → Y) (b : (T.image y).card ≤ D*2)
    (many : 4*D < T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, i < j ∧ j < k ∧ y i = y k := by
  by_contra fail
  have g : T.card ≤ 2*(T.image y).card := by
    refine card_le_mul_card_image_of_maps_to (f:=y) (fun _ m => mem_image_of_mem y m) _ ?_
    intro z _
    by_contra! h
    obtain ⟨U,u,p⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from h)
    let r := U.orderEmbOfFin p
    have e (i : Fin 3) : r i ∈ T ∧ y (r i) = z :=
      mem_filter.mp (u (U.orderEmbOfFin_mem p i))
    exact fail ⟨r 0,(e 0).1,r 1,(e 1).1,r 2,(e 2).1,
      r.strictMono (by decide),r.strictMono (by decide),(e 0).2.trans (e 2).2.symm⟩
  omega

theorem middle (ord : Branches.Traversal w) (o : Ordered w a)
    {i j k : Fin m} {x y : γ} (l : i < j) (r : j < k)
    (p : Node.up t (a i x) = Node.up t (a k y)) :
    ∃ P : Node f, P.height ≤ t ∧ ∀ z, P < a j z := by
  let P := Node.up t (a i x)
  have different : a i x ≠ a k y := fun e => (o i k (l.trans r) x y).ne (congrArg w e)
  have start : w P ≤ w (a i x) := ord.mono (Node.up_le _ _)
  have top : P ≤ a k y := p.le.trans (Node.up_le t (a k y))
  refine ⟨P,(Node.coarse p different).le.trans (min_le_left ..),?_⟩
  intro z
  have low := start.trans_lt (o i j l x z)
  exact lt_of_le_not_ge (ord.between top low.le (o j k r z y).le)
    (fun e => low.not_ge (ord.mono e))

end
end Voronoi.Strips
