import Voronoi.WideRows.Select

/-!
# A position with a local test for all large diameters
-/

namespace Voronoi.WideRows

open Finset Exponent Exponent.Count Exponent.Nearest Compression ContactOrder LocalKeys TurnKeys GraphCopies PlaneCopies Tier RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {T : Rows S.label Z n} {U N O P Q : R3} {σ : Bool → Bool}
variable {I I' : Finset S.label} {l l' : S.label}
variable {p : Finset S.label → R3 × ℝ} {w : Finset S.label → ℝ} {Y : Z → R3}
variable {B η ε C : ℝ} {T' : CoreTable.Table S Z n}

theorem check (d L : ℕ) :
    ∃ G : ℝ, 1 ≤ G ∧ ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
      ∀ h (S : Sample R3 (some d)), Guard.Wide C S →
        ShortTest S S.d h L (x h) (y h) G := by
  obtain ⟨ε,cfg,r⟩ := RadialMoves.estimate
  obtain ⟨a,b,t,v,e⟩ := r d L
  obtain ⟨k,u,g⟩ := mesh C
  let G := max 2 (16000/ε)
  have pg : 2 ≤ G := le_max_left ..
  have s : 16000 ≤ ε*G := (div_le_iff₀' cfg).mp (le_max_right ..)
  have f : Rate .height 0 (fun h => length k (a h)) :=
    ((Rate.const k).mul ((Rate.const 2).mul (t.add (.const 1)))).add (.const 1)
  have j : Rate .height 1 (fun h => cost k (a h) (b h)) :=
    ((f.exp 2).mul (.const k)).mul v
  exact ⟨G,by linarith only [pg],_,_,f,j,fun h _ p => select g p (e h) pg s⟩

theorem position_of (d L : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ x y, Rate .height 0 x ∧ Rate .height 1 y ∧
      ∀ h (S : Sample R3 (some d)), Guard.Wide C S →
        ∃ p, RadialKeys.Keys S S.d 1 (4000/1) p ∧ Test S.M p h L (x h) (y h) K := by
  obtain ⟨G,g,x,y,a,b,v⟩ := check (C:=C) d L
  obtain ⟨K,l,f,t,r,s,u⟩ := RadialKeys.estimate d L one_pos le_rfl g a b
  exact ⟨K,l,f,t,r,s,fun h S p => u h S S.d (fun _ _ => le_rfl) (v h S p)⟩

end
end Voronoi.WideRows
