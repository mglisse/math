import Voronoi.MovingPairs.Graph
import Voronoi.Exposure.PassageReserve

/-!
# Applying the separator bound to a single perturbed layout
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow.Single

variable {α : Type} {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

variable {n₀ m₀ : ℕ}
open MovingPairs (Options)

open Log

def panels (n₀ d m J : ℕ) := MovingCuts.layers (Options n₀) (cost d m) J

def planes (n₀ m₀ d m b J : ℕ) :=
  MovingCuts.cost (Options n₀) b (cost d m) J m₀ +
  MovingCuts.cost (Options n₀) b (cost d m) J m₀

theorem finish (supply : PlaneCuts.Supply n₀ m₀) (roles : RoleGraph S F r r') (codes : Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (cap : 2^h ≤ Towers.tower J)
    (big : panels n₀ d m J ≤ b)
    (ord : ∀ ⦃i j⦄, i < j → H i < L j)
    (pass : ∀ ⦃i j⦄, F i j → ∀ t, ∃ W, Ready S G s i j W (L t) (H t)) :
    Sparse univ F q (planes n₀ m₀ d m b J) := by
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
  have a := MovingCuts.track_bound (r:=J) (G:=G) (A:=Y.1) (s:=s) (H:=H)
    (R:=layer (v:=v) (w:=w) (x:=x) g simple obs) supply
    ⟨fun _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩ card cap
    (by rw [Fintype.card_fin]; exact big : MovingCuts.layers (Options n₀) (cost d m) J ≤ Fintype.card (Fin b))
    (fun _ small => steps g codes simple colors ord obs small)
  rw [Fintype.card_fin] at a
  exact a.sparse (side:=fun i => S.color i = r)
    (fun _ _ f => ⟨(roles.color f).1,fun t => roles.diff (t.symm.trans (roles.color f).2)⟩)
    (fun i j e => ⟨⟨(i,j),e⟩,mem_univ _,rfl,rfl⟩)

end Flow.Single

end
end Voronoi.Exposure
