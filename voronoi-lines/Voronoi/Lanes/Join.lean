import Voronoi.Lanes.Above

/-!
# Combining two lists costs the sum of their sizes
-/

namespace Voronoi.Lanes

open Finset Timeline Tickets Branches
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {x y : ι → τ} {w w' : γ → τ}
variable {b n D K L h m F : ℕ}

variable [LinearOrder τ] {l : ι → ν}

theorem store [DecidableEq β] {f : ι → β}
    (b : Knows I f (fun i => (e i,k i))) : units I e k ≤ (I.image f).card :=
  b.card

theorem measure [DecidableEq β] {f : ι → β}
    (b : Knows I (fun i => (e i,k i)) f) : (I.image f).card ≤ units I e k :=
  b.card

theorem reduce {q : ι → ν}
    (h : ∀ ⦃i⦄, i ∈ I → ∀ ⦃j⦄, j ∈ I → e i = e j → k i = k j → q i = q j) :
    units I e q ≤ units I e k := by
  refine Knows.card (I:=I) (f:=fun i => (e i,k i)) (g:=fun i => (e i,q i)) ?_
  intro i m j n z
  exact Prod.ext (Prod.mk.inj z).1 (h m n (Prod.mk.inj z).1 (Prod.mk.inj z).2)

theorem join_runs (a : RunsOf I y e k) (c : RunsOf I y e l) :
    RunsOf I y e (fun i => (k i,l i)) := by
  intro i m j n v h r w z u t
  exact Prod.ext (a m n h r w (Prod.mk.inj z).1 u t) (c m n h r w (Prod.mk.inj z).2 u t)

/-- Pick one earliest use of each name. For a joint name, the
later of its two selected observations has both names. -/
theorem join_cost (a : RunsOf I y e k) (c : RunsOf I y e l) :
    units I e (fun i => (k i,l i)) ≤ units I e k + units I e l := by
  obtain ⟨r,h,u⟩ := first I (fun i => (e i,k i)) y
  obtain ⟨s,w,v⟩ := first I (fun i => (e i,l i)) y
  let f := fun i => (e i,k i,l i)
  have sub : I.image f ⊆ (I.image r ∪ I.image s).image f := by
    intro x g
    obtain ⟨i,m,rfl⟩ := mem_image.mp g
    obtain ⟨p,z,q⟩ := u i m
    obtain ⟨b,t,d⟩ := v i m
    obtain ⟨o,j⟩ := Prod.mk.inj z
    obtain ⟨o',j'⟩ := Prod.mk.inj t
    rcases le_total (y (r i)) (y (s i)) with l|l
    · have h := a p m b o (o'.trans o.symm) j l d
      exact mem_image.mpr ⟨_,mem_union_right _ (mem_image_of_mem s m),
        Prod.ext o' (Prod.ext (h.trans j) j')⟩
    have q := c b m p o' (o.trans o'.symm) j' l q
    exact mem_image.mpr ⟨_,mem_union_left _ (mem_image_of_mem r m),
      Prod.ext o (Prod.ext j (q.trans j'))⟩
  have b : Knows I f (fun i => (e i,(k i,l i))) := fun _ _ _ _ h => h
  refine (store b).trans ((card_le_card sub).trans
    (card_image_le.trans ((card_union_le _ _).trans (Nat.add_le_add (measure h) (measure w)))))

end
end Voronoi.Lanes
