import Voronoi.Interleave.Arms

/-!
# Larger references force opposite signs by interleaving
-/

namespace Voronoi.Interleave

open Fast Compression Finset Log Log.Cut Log.Cut.Overlap Reach
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {a τ : Bool} {e f g x y z : α} {v w : α → β} {o : Scene β h}
variable {X : ι → Scene β h} {U W : Finset ι} {R : Bool → α → α} {N : ℕ}

abbrev heights (X : ι → Scene β h) (V : Bool → α → β) (i : ι) := length (X i) V

abbrev refs (X : ι → Scene β h) (V : Bool → α → β) (i : ι) := earlier (heights X V i)

def tint (X : ι → Scene β h) (V : Bool → α → β) (R : Bool → α → α) (e : α) (i : ι) :=
  sign (X i) (V false) (V true) (R true e) (V false e)

variable {j' : ι}

theorem further (up : Up (X j') (V false) (V true) E)
    (s : SimplePair (V false) (V true) E) (p : Later V E F U (refs X V) R)
    (j : j' ∈ U) (m : e ∈ F) (a : Bool) : heights X V j' e < heights X V j' (R a e) := by
  obtain ⟨u,t⟩ := p.atEnd m a
  have g := p.order m a _ j
  have ne := (wins (heights X V)).diff _ _ _ g
  exact g.resolve_right (fun k => distinct up s (p.sub m) u t.symm ne k.1)

theorem prepare (up : Up (X j') (V false) (V true) E)
    (s : SimplePair (V false) (V true) E) (p : Later V E F U (refs X V) R)
    (color : ∀ e ∈ F, tint X V R e j' = τ) (j : j' ∈ U) (sub : S ⊆ F)
    (test : ∀ e ∈ expandSet R S, ∀ f ∈ expandSet R S,
      (X j').check (V false e) (V true e) (V false f) (V true f)) :
    Order (X j') (V false) (V true) S (expandSet R S) τ := by
  have west ⦃e⦄ (m : e ∈ F) :
      V true (R true e) = V true e ∧ (X j').r (V false (R true e)) < (X j').r (V false e) := by
    have eq := (p.atEnd m true).2
    have l := further up s p j m true
    unfold heights length span at l
    rw [eq] at l
    exact ⟨eq,by omega⟩
  refine ⟨expanded,fun _ m => up (p.contains sub m),fun _ _ m n => test _ m _ n,?_,?_⟩
  · intro e m
    obtain ⟨b,l⟩ := west (sub m)
    exact ⟨_,in_expanded m true,b,l,color _ (sub m)⟩
  intro e m
  have eq := (p.atEnd (sub m) false).2
  have y := wider eq.symm (further up s p j (sub m) false)
  obtain ⟨b,l⟩ := west (sub m)
  have z := (test _ (in_expanded m true) _ (in_expanded m false)).2
    (l.trans_eq (congrArg (X j').r eq.symm))
    ((congrArg (X j').r eq).trans_lt ((up (p.sub (sub m))).trans_eq (congrArg (X j').r b.symm)))
    ((congrArg (X j').r b).trans_lt y)
  rw [eq,b] at z
  refine ⟨_,in_expanded m false,eq,y,Bool.eq_not_of_ne ?_⟩
  unfold sign
  rw [eq,← color e (sub m)]
  unfold tint sign
  rw [b]
  exact z.symm

end
end Voronoi.Interleave
