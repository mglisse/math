import Voronoi.Reach.Tiles

/-!
# From comparable reaches to two common rank splits
-/

namespace Voronoi.Reach

open Finset Exponent Exponent.Count Log.Cut.Overlap Short
open scoped Classical
noncomputable section

variable {α β ι : Type} {s t r d n m k b h q j a l : ℕ}
variable {F G T : α → α → Prop} {left : α → Prop}
variable {L R : α → α} {x y u v w z c : α}

variable {X : Fin b → Scene α h} {o : Scene α h}

def Across (o : Scene α h) (T : α → α → Prop) : Prop :=
  ∀ ⦃x y u v⦄, T x y → T u v → o.r x < o.r v

structure Close (o : Scene α h) (L R : α → α) (x y : α) : Prop where
  low : o.dist x (R x) < 4*o.dist x y
  high : o.dist (L y) y < 4*o.dist x y

variable [Fintype α] [DecidableEq α]

/-- Sufficiently many layers strictly between two common cuts give
the fixed-plane test. -/
def Through (X : Fin b → Scene α h) (G : α → α → Prop) (m l q : ℕ) :=
  ∀ (t : Fin (m+2) ↪o Fin b) (T : α → α → Prop), (∀ ⦃x y⦄, T x y → G x y) →
    Across (X (t 0)) T → Across (X (t (Fin.last (m+1)))) T → Sparse univ T q l

theorem Through.reindex (p : Through X G m l q) (t : Fin n ↪o Fin b) :
    Through (X ∘ t) G m l q :=
  fun i => p (i.trans t)

theorem split (i : Fin b)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (incl : ∀ ⦃x y⦄, F x y → Refs X G L R x y)
    (bound : ∀ ⦃x y⦄, F x y → Close (X i) L R x y)
    (next : ∀ T : α → α → Prop, (∀ ⦃x y⦄, T x y → F x y) → Across (X i) T →
      Sparse univ T q l) : Sparse univ F q (9*l) := by
  let o := X i
  let s (x : α) := if left x then o.dist x (R x) else o.dist (L x) x
  let A (x) := tiles (o.r x) (s x)
  let H (m : Tile) x y := F x y ∧ Sides m (o.r x) (o.r y)
  refine Sparse.collect A H (fun x => few _ _) ?_ ?_
  · intro x y g
    obtain ⟨lx,ly⟩ := lr g
    have a := (incl g).lo i
    have b := (incl g).inc i
    have c := (incl g).hi i
    have low : o.r y - o.r x < s x ∧ s x < 4*(o.r y - o.r x) := by
      rw [show s x = o.dist x (R x) from if_pos lx]
      exact ⟨by unfold Scene.dist o; omega,(bound g).low⟩
    have high : o.r y - o.r x < s y ∧ s y < 4*(o.r y - o.r x) := by
      rw [show s y = o.dist (L y) y from if_neg ly]
      exact ⟨by unfold Scene.dist o; omega,(bound g).high⟩
    obtain ⟨t,hx,hy,f⟩ := separate _ _ _ _ b low.1 low.2 high.1 high.2
    exact ⟨t,hx,hy,g,f⟩
  · intro t
    exact next _ (fun _ _ g => g.1) (fun _ _ _ _ u v => u.2.lt v.2)

theorem comparable (t : Fin (m+2) ↪o Fin b) (p : Through X G m l q)
    (lr : ∀ ⦃x y⦄, F x y → left x ∧ ¬left y)
    (incl : ∀ ⦃x y⦄, F x y → Refs X G L R x y)
    (bound : ∀ ⦃x y⦄, F x y → ∀ i, Close (X i) L R x y) :
    Sparse univ F q (9*(9*l)) := by
  refine split (t 0) lr incl (fun _ _ g => bound g _) ?_
  intro T a c
  refine split (t (Fin.last (m+1))) (fun _ _ e => lr (a e))
    (fun _ _ e => incl (a e)) (fun _ _ e => bound (a e) _) ?_
  intro H b d
  exact p t H (fun _ _ e => (incl (a (b e))).mem)
    (fun _ _ _ _ e f => c (b e) (b f)) d

end
end Voronoi.Reach
