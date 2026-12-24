import Voronoi.Departure.Select

/-!
# Forcing a gap when an earlier neighbor is visible at large width
-/

namespace Voronoi.Departure

open Finset Exponent Axial Reach
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j l y z : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f : Frame R3} {L : ι → Site R3} {Z : ι → R3} {G F : ι → ι → Prop}
variable {n m q k p D : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {P Q : Fin n → Prop} {s t x r w A H K ε δ : ℝ} {X Y O : R3}

open Book
variable {B : Book ι n} {u v o : Fin n} {U : ι → ι → ℝ}

def testSize := patternFormat.count+3

namespace Book

theorem Valid.different (g : B.Valid) (many : testSize ≤ n) (cb : B.Up c b)
    (ac : ∀ u, B.order u a ≤ B.order u c)
    (bd : ∀ u, B.order u b ≤ B.order u d) : B.route.label a ≠ B.route.label d := by
  intro eq
  obtain ⟨u,h⟩ := some_step (g.regular cb.first cb.last cb.labels)
    (by unfold testSize at many; omega)
  have p := (h (cb.le _) _ (g.sample u)).pos
  rw [view_sub,sub_pos] at p
  exact p.not_ge ((bd u).trans ((g.order_eq eq u).ge.trans (ac u)))

/-- The gap used for an edge cb with a reference ab. If the width
on cd reached the distance from the anchor on c to b, the anchor
on c would control the intervening loser at each outer edge. -/
theorem Valid.path (g : B.Valid) (many : testSize ≤ n)
    (ab : B.Up a b) (cb : B.Up c b) (cd : B.Up c d) (na : a ≠ c) (nb : b ≠ d)
    (ref : ∀ u, B.order u a ≤ B.order u c ∧ B.len c b ≤ B.width u a b)
    (test : ∀ u, B.order u b ≤ B.order u d ∧ B.height c b ≤ B.width u c d) : False := by
  have ac := B.route.target (B.route.flip ab.allowed) (B.route.flip cb.allowed) na
  have bd := B.route.target cb.allowed cd.allowed nb
  have ad := g.different many cb (a:=a) (d:=d) (fun u => (ref u).1) (fun u => (test u).1)
  let O := B.Z c
  have h : Contest patternFormat B.lo B.hi B.f
      (B.shifted O a) (B.shifted O b) (B.shifted O c) (B.shifted O d)
      B.η (1000*tolerance) := by
    refine ⟨⟨g.spans,g.room⟩,g.pos,g.small.trans Valid.cap_limit,
      fun k => g.view_before O ab.first ab.last ab.labels (ab.le k),
      fun k => g.view_before O ab.first cb.first ac (ref k).1,
      fun k => g.view_before O cb.first cb.last cb.labels (cb.le k),
      fun k => g.view_before O cb.last cd.last bd (test k).1,
      fun k => g.view_before O cd.first cd.last cd.labels (cd.le k),?_,?_⟩
    · intro k
      have v := ab.visit k
      refine v.point g ab.first ab.last cb.first cd.last ac.symm cb.labels ad.symm bd.symm ?_ ?_
      · have d := v.size
        have s := (ref k).2
        rw [len,dist_eq_norm,norm_sub_rev] at d
        rw [len,dist_eq_norm] at s
        unfold O
        linarith only [v.pos,d,s,norm_sub_le_norm_sub_add_norm_sub (B.Z c) (B.Z b) (B.Z a)]
      · exact (g.anchor cb.first O).trans (by simpa only [O,sub_self,norm_zero] using v.pos.le)
    · intro k
      have v := cd.visit k
      refine v.point g cd.first cd.last cb.last ab.first cb.labels.symm bd ac ad ?_ ?_
      · unfold O
        rw [sub_self,norm_zero]
        linarith only [v.pos]
      · have r := (test k).2
        rw [Book.height,offset,g.base cb.first] at r
        simpa only [O,shifted,Site.inUnits,inv_one,one_smul] using r
  obtain ⟨_,_,_,_,sc⟩ := tuned.scales
  exact h.impossible sc ((Nat.le_add_right _ _).trans many)

end Book

end
end Voronoi.Departure
