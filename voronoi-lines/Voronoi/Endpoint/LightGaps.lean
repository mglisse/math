import Voronoi.Endpoint.Status

/-!
# The changing label uses the list of rank changes at the end of the path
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

namespace Fork.Route

variable [Nonempty ι] (J : Route F)

omit [Nonempty ι] in
theorem pinned (q : g.Due A P) (f : F.Uniform (grade P a)) (m : u ∈ F.nodes) :
    u.name P a = side a (J.dest P u) := by
  rw [dest,pair_side]
  exact (same_names q (J.below m) f (J.mem m)
    ((F.up m).trans_eq (J.root m).symm)).symm

omit [Nonempty ι] in
theorem low (q : g.Due A P) (s : Stable F P d) (m : u ∈ F.nodes) (a : Bool)
    (l : tier (side a (J.dest P u)).2 < d) : u.grade P a < d := by
  rw [dest,pair_side,score q] at l
  have t := s _ (J.mem m) a l
  rw [J.root m] at t
  exact (ordered P a (F.up m)).trans_lt t

variable [Fintype α] [Fintype ι]

theorem stays (q : g.Due A P) (s : Stable F P d)
    (m : u ∈ F.nodes) (n : v ∈ F.nodes) (e : J.dest P u = J.dest P v)
    (l : u ≤ v) (a : Bool)
    (h : gap (g.light P d (side a (J.dest P v))) u.level v.level) :
    u.name P a = v.name P a := by
  apply (identity q l a).mpr
  refine le_antisymm (ordered P a l) (le_of_not_gt ?_)
  intro p
  have x := tracks_grade (J.seen q m) a P
  rw [e] at x
  have y := tracks_grade (J.seen q n) a P
  have z : g.Good P (side a (J.dest P v)) := by
    rw [dest,pair_side]; exact own q _ _
  obtain ⟨r,w,l1,l2⟩ := g.changed P z (x.trans_lt (p.trans_eq y.symm))
    (fun t => y.trans_lt (J.low q s n a t))
  rcases h with b | b
  · omega
  · exact b _ w ((min_le_left _ _).trans l1.le) (l2.trans (le_max_right ..))

theorem other (q : g.Due A P) (s : Stable F P d) (f : F.Uniform (grade P a))
    (m : T ⊆ J.prior P) (r : ∀ u ∈ T, J.dest P u = z)
    (h : freeOn T level (g.light P d (side (!a) z))) :
    (T.image (pair P)).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro x mx y my
  obtain ⟨u,i,rfl⟩ := mem_image.mp mx
  obtain ⟨v,j,rfl⟩ := mem_image.mp my
  have x := ((J.before P).mp (m i)).1
  have y := ((J.before P).mp (m j)).1
  have e := (r u i).trans (r v j).symm
  have left := (J.pinned q f x).trans ((congrArg (side a) e).trans (J.pinned q f y).symm)
  have right : u.name P (!a) = v.name P (!a) := by
    have l := J.seen q x
    rw [e] at l
    rcases le_total u.level v.level with t|t
    · exact J.stays q s x y e (comparable l (J.seen q y) t) _ (by rw [r _ j]; exact h _ i _ j)
    · exact (J.stays q s y x e.symm (comparable (J.seen q y) l t) _ (by
        rw [r _ i]; exact h _ j _ i)).symm
  cases a
  · exact Prod.ext left right
  · exact Prod.ext right left

end Fork.Route

end
end Voronoi.Endpoint
