import Voronoi.RadialMoves.Reverse

/-!
# Two motion codes and a normal code
-/

namespace Voronoi.RadialMoves

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps Tier
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}

abbrev Code (k : ℕ) := Fin k × Fin k × Fin k

def tag (u : LocalTilt.Net k (ε/16)) (T : Table S Z n) (Y : Z → R3) (e : Z) (i : Fin n) :
    Code k :=
  (u.code (dir T Y i e false),u.code (dir T Y i e true),u.code (normalAt T i e))

theorem fixed (u : LocalTilt.Net k (ε/16)) (cfg : Narrow C ε)
    (p : Moves T V E L Y ε) (key : Code k)
    (r : ∀ e ∈ E, ∀ i, tag u T Y e i = key) (m : x ∈ E) (i : Fin n) :
    Pair T E Y ε (dir T Y i x) ∧ Cap T E := by
  refine ⟨⟨p.unit m i,?_⟩,?_⟩
  · intro e l j a
    apply u.close _ _ (p.unit l _ _) (p.unit m _ _)
    have h := (r e l j).trans (r x m i).symm
    cases a
    · exact congrArg Prod.fst h
    exact congrArg (fun z => z.2.1) h
  intro e l j z s t
  have v := p.outer _ l j
  have w := p.outer _ s t
  refine (u.close _ _ (norm_normal v.mem v.left) (norm_normal w.mem w.left)
    (congrArg (fun z => z.2.2) ((r e l j).trans (r _ s t).symm))).trans ?_
  linarith only [cfg.cap]

end
end Voronoi.RadialMoves
