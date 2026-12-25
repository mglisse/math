import Voronoi.TipRows.Agree

/-!
# Labeling three unit directions
-/

namespace Voronoi.TipRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps PinnedRows TipView
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {s : Fin m ↪o Fin n}

abbrev Code (k : ℕ) := (Bool → Fin k) × Fin k

variable (u : LocalTilt.Net k (ξ/4))

def tag (T : Table S Z n) (l i : Fin n) (e : Z) : Code k :=
  (fun a => u.code (S.L (T.label e a)).u,u.code (heading T l i e))

theorem lines (pos : 0 < ξ) (c : Code k) (v : ∀ e ∈ E, tag u T l i e = c) :
    MixedLists.Lines T E ξ := by
  intro a e m z r
  refine (u.close _ _ (S.L _).unit (S.L _).unit ?_).trans (by linarith only [pos])
  exact congrFun (congrArg Prod.fst ((v e m).trans (v z r).symm)) a

theorem near (p : PinnedRows.Fan T V E L Y K G) (m : e ∈ E) (lt : i < l)
    (c : Code k) (v : tag u T l i e = c) :
    ‖heading T l i e-u.axis c.2‖ ≤ ξ/4 := by
  have t := u.near (heading T l i e) (Frame.dir_unit (p.positive m lt))
  rw [norm_sub_rev]
  exact (congrArg Prod.snd v : u.code (heading T l i e) = c.2) ▸ t

theorem spaced (v : LocalLists.Spaced s i l) (f : Fin b ↪o Fin m) :
    LocalLists.Spaced (f.trans s) i l :=
  ⟨fun _ => v.start _,fun _ _ lt => v.middle (f.strictMono lt),fun _ => v.finish _⟩

end
end Voronoi.TipRows
