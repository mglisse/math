import Voronoi.Exposure.PassageDraw

/-!
# At most four lines suffice for a horizontal test
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow

variable {α : Type} {d q b n m k h : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}
open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}
variable {D : S.label → Site R3} {P : Plan S.L b h} {Z : Fin b → R3}

theorem checks (roles : RoleGraph S F r r') (paths : Paths n)
    (up : Active S P.f.U) (ord : ∀ ⦃t u⦄, t < u → H t < L u)
    (chosen : ∀ ⦃i j⦄, F i j → ∃ w, Chosen P s L H i j w) :
    Reach.Checks P.scene F (miss d n + miss d n) := by
  intro i j a c e f
  let V : Finset S.label := {i,j,a,c}
  have cap : V.card ≤ 4 := (card_insert_le _ _).trans
    (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right card_le_two _)) _)
  have both {k l} (g : F k l) (x) (hx : x ∈ V) :
      S.color x = S.color k ∨ S.color x = S.color l := by
    simp only [V,Finset.mem_insert,Finset.mem_singleton] at hx
    rw [(roles.color g).1,(roles.color g).2]
    rcases hx with rfl|rfl|rfl|rfl
    · exact .inl (roles.color e).1
    · exact .inr (roles.color e).2
    · exact .inl (roles.color f).1
    · exact .inr (roles.color f).2
  obtain ⟨w,z⟩ := chosen e
  obtain ⟨v,z'⟩ := chosen f
  obtain ⟨Y,⟨rank,t,u⟩,g⟩ := realize ((ranks P up).and ((fits z V up).and (fits z' V up)))
  have l := draw g z rank t (by simp [V]) (by simp [V]) paths cap (both e) ord
  have p := draw g z' rank u (by simp [V]) (by simp [V]) paths cap (both f) ord
  refine (l.and p).imp ?_
  rintro t ⟨⟨A,hA⟩,B,hB⟩
  have keep := rank.2 t
  constructor
  · intro l m r
    have x := P.lt.mp l
    have y := P.lt.mp m
    have z := P.lt.mp r
    rw [hA a B.mem.left x (y.trans z),hA c B.mem.right (x.trans y) z]
    exact LinearSlice.inside g.skew A B (keep _ _ x) (keep _ _ y) (keep _ _ z)
  · intro l m r
    have x := P.lt.mp l
    have y := P.lt.mp m
    have z := P.lt.mp r
    rw [hA a B.mem.left x y,hB j A.mem.right y z]
    exact LinearSlice.across g.skew A B (keep _ _ x) (keep _ _ y) (keep _ _ z)

end Flow

end
end Voronoi.Exposure
