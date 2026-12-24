import Voronoi.Lookup.Price

/-!
# An interval from a stored mark to each served request
-/

namespace Voronoi.Lookup

open Finset Timeline Endpoint Joint Menu Tickets
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h M : ℕ}
variable {u : ι → ℕ} {i j w : ι} {f : Family u α β}
variable {d : α → Bool} {v : α} {a : Bool} {e : β}

variable [Fintype ι] [LinearOrder ι]
variable {P : α → Finset ι} {A : β → Finset ι}

variable [Fintype β]

structure Offer (f : Family u α β) (d : α → Bool) (L : ℕ) where
  start : ι → ι
  dir : ι → Bool
  out : α → ι → Finset β
  paid : (univ.image start).card ≤ fee L * Fintype.card β
  size : ∀ v j, (out v j).card ≤ fee L
  used : ∀ i, f.row (start i) = f.row i
  low : ∀ i, u (start i) ≤ u i
  seen : ∀ i j, let v := vertex f (dir i) i
    f.coord d v (start i) ≤ f.coord d v j →
    f.coord d v j ≤ f.coord d v (pick f i) → f.row i ∈ out v j

variable {o : Order f d}

theorem serves (z : Result o L) (i : ι) :
    ∃ a : Bool, z.ready (a,f.row i) (o.slot (vertex f a i) (pick f i)) := by
  have g : demand o (direction o false (pick f i)) (direction o true (pick f i)) :=
    ⟨pick f i,pick_pick f i,rfl,rfl⟩
  have q := z.satisfies _ _ g
  simp only [direction,Sum.elim_inr,Function.uncurry,slot,vertex,(pick_spec f i).1] at q
  exact q.elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)

theorem readout (z : Result o L) : Nonempty (Offer f d L) := by
  choose dir ok using serves z
  let row i := (dir i,f.row i)
  let time i := o.slot (vertex f (dir i) i) (pick f i)
  let key i := (row i,z.tick (row i) (time i))
  obtain ⟨x,n,s⟩ := representatives univ z.stock key u (fun i _ => z.listed (ok i)) z.paid
  have m (i) := (s i (mem_univ _)).2
  have eq (i) : row (x i) = row i := congrArg Prod.fst (m i).1
  have same (i) : f.row (x i) = f.row i := congrArg Prod.snd (eq i)
  refine ⟨pick f ∘ x,dir,fun v j => (z.out v (o.slot v j)).image Prod.snd,
    ?_,fun v j => card_image_le.trans (z.degree _ _),
    fun i => (pick_spec f _).1.trans (same i),
    fun i => (pick_spec f _).2.trans_le (m i).2,?_⟩
  · rw [← image_image]
    exact card_image_le.trans n
  · intro i j v a b
    have d₁ : dir (x i) = dir i := congrArg Prod.fst (eq i)
    have l : time (x i) ≤ o.slot v j := by
      change o.slot (vertex f (dir (x i)) (x i)) (pick f (x i)) ≤ _
      rw [vertex,d₁,same]
      exact (o.sorted ..).mpr a
    have y : z.tick (row (x i)) (time (x i)) = z.tick (row i) (time i) :=
      congrArg Prod.snd (m i).1
    rw [eq] at y
    have r : o.slot v j ≤ time i := (o.sorted ..).mpr b
    exact mem_image_of_mem Prod.snd (z.between (ok i) l r y)

end
end Voronoi.Lookup
