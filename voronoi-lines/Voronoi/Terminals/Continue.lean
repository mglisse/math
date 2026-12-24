import Voronoi.Terminals.Advance

/-!
# Two paths suffice after extending every arm by a step
-/

namespace Voronoi.Terminals

open Finset Fast Homogeneous Cohesion
open scoped Classical
noncomputable section

variable {α β γ ι : Type} {S T E F G : Finset α} {P Q : α → α → Prop}
variable {W J I : Finset ι} {C : ι → α → α → Prop} {D : ι → α → ℕ}
variable {m n h d b k i M r : ℕ} {a : Bool} {V : Bool → α → β} {U : Bool → α → γ}
variable {e f g x y z : α} {c : α → ℕ} {j : ι}
variable {lo hi : Bool → α → α} {Y : Bool → α → Finset α} {L : Bool → Finset ι}
variable {δ : Type} {Z : Bool → α → δ}

theorem extend (p : Agrees V E W D P) (r : Refines V E U F)
    (u : Window V E U F W D P n lo hi) (q : Refines U F Z G)
    (d : DisjointEnds Z G W D P lo hi)
    (s : S ⊆ G) (w : ∀ x ∈ S, ∀ a, (next Z G P a x).Nonempty) :
    ∃ l b, Window V E Z S W D P (n+1) l b := by
  obtain ⟨l,b,c⟩ := choices (p.strict.sub (r.trans q).sub) p.total w
  refine ⟨fun a x => lo (!a) (l a x),fun a x => hi (!a) (b a x),?_,?_,?_,?_⟩
  · intro x m a
    have e := (c a x m).1
    exact longer (r.trans q) (s m) e (u.left (q.sub (inside _ _ _ _ _ e)) _)
  · intro x m a
    have e := (c a x m).2.1
    exact longer (r.trans q) (s m) e (u.right (q.sub (inside _ _ _ _ _ e)) _)
  · intro i j x m a
    obtain ⟨v,z,k⟩ := c a x m
    exact (increase u q d v z (k _ v).2 j).1.trans (u.valid j (q.sub (inside _ _ _ _ _ z)) _)
  intro x a f path i j
  obtain ⟨y,h,t,v⟩ := path.next
  have y' : y ∈ next Z G P a x := mem_filter.mpr ⟨s v.root,h,t⟩
  obtain ⟨m,z,k⟩ := c a x path.root
  have g := u.covers ((q.restrict s).arm v) j
  exact ⟨(increase u q d m y' (k _ y').1 j).1.trans g.1,
    g.2.trans (increase u q d y' z (k _ y').2 j).2⟩

theorem advance (p : Agrees V E W D P) (r : Refines V E U F)
    (u : Ready V E U F W D P n) (v : Window V E U F W D P n lo hi)
    (q : Refines U F Z G) (d : DisjointEnds Z G W D P lo hi)
    (big : (m+1)*vertices Z G < G.card) :
    ∃ S, Refines U F Z S ∧ Ready V E Z S W D P (n+1) ∧ m*vertices Z S < S.card := by
  obtain ⟨S,s,t,w⟩ := prune Z p.total big
  refine ⟨S,q.restrict s,?_,t⟩
  intro i j
  rcases Nat.eq_or_lt_of_le j with rfl|l
  · exact extend p r v q d s w
  exact u.keep (q.restrict s) Subset.rfl i (by omega)

end
end Voronoi.Terminals
