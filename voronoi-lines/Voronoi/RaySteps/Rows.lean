import Voronoi.RaySteps.Contact

/-!
# Putting rising observations under one sloping ceiling
-/

namespace Voronoi.RaySteps

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n} {r s : Fin (S.k+2)}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}

theorem ray {δ : ℝ} (p : OppositeRays.Approx U (P-O) δ ε) (x : 10^6*ε ≤ 1) :
    OutwardRows.Ray U O P δ :=
  ⟨p.pos,by linarith only [p.near,mul_le_mul_of_nonneg_right x p.pos.le,p.pos]⟩

theorem Rays.local_of (p : Rays T V E L U w ε)
    (hi : High T E f.N) (eq : f.e = U) (x : ∀ i, 0 < (t i).val)
    (g : OpposedRows.Gaps (T.pick t) V E) :
    OutwardRows.Local (T.pick t) V E f := by
  intro a e m z l same i j lt o
  have v := p.approx _ _ m _ l same _ _ (t.strictMono lt) o
  have left : OutwardRows.Ray f.e (contact T (t i) e o) (contact T (t j) z false)
      (w (t j) z false) := by
    rw [eq]
    exact ray (v false) p.tiny
  have right : OutwardRows.Ray (-f.e) (contact T (t i) e o) (contact T (t j) z true)
      (w (t j) z true) := by
    rw [eq]
    exact ray (v true) p.tiny
  have k := p.outer _ l (t j)
  exact OutwardRows.step left right (p.start m (x i) o hi) (upper p.toSeen m _ _ f)
    (OutwardRows.normal_height (f:=f) k.mem k.left (hi z l (t j))).1
    (g _ _ m _ l same i j lt) (p.short l (x j) _) (p.short l (x j) _)

end
end Voronoi.RaySteps
