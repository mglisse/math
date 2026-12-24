import Voronoi.Interleave.Cost
import Voronoi.Alternation
import Voronoi.Exposure.PassageReserve

/-!
# The wall estimate with exceptional layers and arbitrary logarithmic depth
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow.Iterated

variable {how : WalkTest.Method}
variable {α : Type} {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

open Log

theorem finish (roles : RoleGraph S F r r') (codes : Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (big : Alternation.layers how (cost d m) J ≤ b)
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Ready S G s i j W (L t) (H t)) :
    Sparse univ F q (Alternation.planes how b J h) := by
  obtain ⟨Y,g⟩ := perturb S G s L H
  let v (e : Sweep.Edges F) := e.val.1
  let w (e : Sweep.Edges F) := e.val.2
  have simple : Function.Injective (fun e => (v e,w e)) :=
    fun _ _ g => Subtype.ext g
  choose x obs using fun t (e : Sweep.Edges F) => pass e.property t
  have card : (Fintype.card (Sweep.Edges F))^2 ≤ 2^h := by
    refine le_trans (Nat.pow_le_pow_left (Fintype.card_subtype_le _) 2) ?_
    rw [Fintype.card_prod,← sq,← pow_mul]
    exact size
  have colors : ∀ e, S.color (v e) = r ∧ S.color (w e) = r' := fun e => roles.color e.property
  have a := Alternation.track_bound (how:=how) (r:=J) (layer (v:=v) (w:=w) (x:=x) g simple obs) card
    (by rwa [Fintype.card_fin] : Alternation.layers how (cost d m) J ≤ Fintype.card (Fin b))
    (fun _ small => steps g codes simple colors ord obs small)
  rw [Fintype.card_fin] at a
  exact a.sparse (side:=fun i => S.color i = r)
    (fun _ _ f => ⟨(roles.color f).1,fun t => roles.diff (t.symm.trans (roles.color f).2)⟩)
    (fun i j e => ⟨⟨(i,j),e⟩,mem_univ _,rfl,rfl⟩)

def poles (how : WalkTest.Method) (d m J : ℕ) := Fintype.card Bool * Alternation.layers how (cost d m) J + 1

def sideCost (how : WalkTest.Method) (d m J h : ℕ) :=
  (Fintype.card Bool)^(poles how d m J) * Alternation.planes how (Alternation.layers how (cost d m) J+1) J h

theorem side_bound (how : WalkTest.Method) (d m J : ℕ) : Agreement.Bound J (sideCost how d m (J+1)) := by
  have p := Alternation.cost_bound how (Alternation.layers how (cost d m) (J+1)+1) J
  exact (Agreement.Bound.const _).mul (p.add p)

theorem one (roles : RoleGraph S F r r') (codes : Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h)
    {L H : Fin (poles how d m J+1) → ℝ}
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃x y⦄, F x y → ∀ t, ∃ W, Across S M s x y W (L t) (H t)) :
    Sparse univ F q (sideCost how d m J h) := by
  by_cases used : ∃ x y, F x y
  case neg => exact Sparse.empty fun _ _ g => used ⟨_,_,g⟩
  obtain ⟨i,j,f⟩ := used
  obtain ⟨_,early⟩ := pass f 0
  obtain ⟨R,test⟩ := reserve early
  let C := fun (r : Bool) (t : Fin (poles how d m J)) x y =>
    ∃ W, Ready S (R r) s x y W (L t.succ) (H t.succ)
  refine Sparse.steps (m:=Alternation.layers how (cost d m) J) C (Nat.lt_succ_self _) ?_ ?_
  · intro x y g t
    obtain ⟨W,p⟩ := pass g t.succ
    obtain ⟨r,h⟩ := test p (ord (Fin.succ_pos t))
    exact ⟨r,W,h⟩
  · intro a t
    exact finish (how:=how) (J:=J) (G:=R a) (s:=s) (L:=fun i => L (t i).succ) (H:=fun i => H (t i).succ)
      ⟨roles.diff,fun _ _ g => roles.color g.1⟩ codes size (Nat.le_succ _)
      (fun _ _ lt => ord (Fin.succ_lt_succ_iff.mpr (t.strictMono lt))) (fun _ _ g => g.2)

end Flow.Iterated

end
end Voronoi.Exposure
