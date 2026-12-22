import Voronoi.Endpoint.Words

/-!
# A transition is identified by the two chains at its lower end
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork


variable [Nonempty ι]

theorem cross_level (q : g.Due A P) (l : F.Link (grade P) u v) (a : Bool)
    (e : v.name P a = c) :
    g.rank P c.1 v.level (ref c) = tier c.2 ∧ tier c.2 < g.rank P c.1 u.level (ref c) := by
  refine ⟨aligned q e,?_⟩
  have y := tracks_grade ((own_pair q v).higher l.below.le) a P
  rw [pair_side,e] at y
  rw [y,← e,score q]
  exact l.change a

theorem crossing (q : g.Due A P) (l : F.Link (grade P) u v) (a : Bool) :
    ∃ t, ∀ u' v', F.Link (grade P) u' v' → v'.name P a = v.name P a →
      v'.level ≤ t ∧ t < u'.level := by
  let c := v.name P a
  let r := fun t => g.rank P c.1 t (ref c)
  have grow : Monotone r := fun _ _ h => g.rank_mono P _ _ h
  have x := cross_level q l a (show v.name P a = c from rfl)
  obtain ⟨t,_,_,k⟩ := Grid.change_exists (fun j => tier c.2 < r j)
    l.below.le.1 (by
      have n : ¬ tier c.2 < r v.level := x.1.not_gt
      exact fun e => n (Eq.mpr e x.2))
  have p : ¬ tier c.2 < r (t-1) := by
    intro m
    exact k (propext (iff_of_true m (m.trans_le (grow (Nat.sub_le ..)))))
  have y : tier c.2 < r t := by
    by_contra n
    exact k (propext (iff_of_false p n))
  refine ⟨t-1,fun u' v' z e => ?_⟩
  obtain ⟨a1,a2⟩ := cross_level q z a e
  constructor
  · have h : v'.level < t := lt_of_not_ge (fun d => (y.trans_le (grow d)).ne a1.symm)
    omega
  · exact lt_of_not_ge (fun d => p (a2.trans_le (grow d)))

omit [Nonempty ι] in
theorem no_overlap (a : F.First (grade P) u) (b : F.First (grade P) w)
    (l : F.Link (grade P) u v) (m : F.Link (grade P) w y')
    (x : v.level ≤ t) (r : t < u.level) (y : y'.level ≤ t) (s : t < w.level)
    (d : place t v = place t y') : u = w := by
  have i := below_place _ _ _ _ l.below.le r.le y d
  have j := below_place _ _ _ _ m.below.le s.le x d.symm
  rcases IsWood.compare l.below.le j with e|e
  · exact m.disjoint a (lt_of_le_of_ne i (fun q => (y.trans_lt r).ne (congrArg level q))) e
  · exact (l.disjoint b (lt_of_le_of_ne j (fun q =>
      (x.trans_lt s).ne (congrArg level q))) e).symm

theorem link_inj (q : g.Due A P) (a : F.First (grade P) u) (b : F.First (grade P) w)
    (l : F.Link (grade P) u v) (m : F.Link (grade P) w y')
    (e : v.pair P = y'.pair P) : u = w := by
  obtain ⟨t,h⟩ := crossing q l false
  obtain ⟨x,r⟩ := h _ _ l rfl
  obtain ⟨y,s⟩ := h _ _ m (congrArg Prod.fst e.symm)
  have d := own_pair q v
  have n := own_pair q y'
  rw [e] at d
  apply no_overlap a b l m x r y s
  rw [place,place,d.1,n.1,g.together_at (g.tracks d.2 x) (g.tracks n.2 y)]

end Fork

end
end Voronoi.Endpoint
