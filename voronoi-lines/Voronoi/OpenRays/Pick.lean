import Voronoi.OpenRays.View

/-!
# A single reserved contact gives the common origin
-/

namespace Voronoi.OpenRays

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression Towers LocalLists StationWalks ContactOrder OppositeRays RaySteps TiltedLevel CenterSlice
open scoped Classical
noncomputable section

variable {d n m b h L J k : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F H W : Finset Z} {V : Bool → Z → β} {e x y z v : Z}
variable {a a' o : Bool} {K G D A c η : ℝ} {i j : Fin n}
variable {T : Table S Z n} {U N O P Q B : R3} {t : Fin b ↪o Fin n} {σ : Bool → Bool}
variable {f : Frame R3} {I I' : Finset S.label} {l l' : S.label}
variable {ε c₀ : ℝ} {w : Fin n → Z → Bool → ℝ}
variable {C δ : ℝ} {Y : Z → R3} {W₀ : R3}
variable {r s : Fin (S.k+2)}

open BeamRows

def Ready (T : Table S Z n) (V : Bool → Z → β) (E : Finset Z) (f : Frame R3)
    (w : Fin n → Z → Bool → ℝ) :=
  ∀ ⦃x y⦄, Walk V E x 4 y → ∀ ⦃i j⦄, i < j →
    let O := contact T i x false
    let P := contact T j y false
    let Q := contact T j y true
    let X := S.X (T.X j y)
    Beam f O X P ∧ Beam (turn f) O X Q ∧
    larger f O P Q ≤ 4*chordSize T j y ∧ min (w j y false) (w j y true)/2 < smaller f O P Q ∧
    100000*chordSize T i x ≤ min (w j y false) (w j y true)

theorem Ready.sub (p : Ready T V E f w) (s : F ⊆ E) : Ready T V F f w :=
  fun _ _ g => p (g.sub s)

theorem pick (p : Rays T V E L U w ε) (hi : High T E f.N) (eq : f.e = U)
    (many : StationWalks.span b 4 ≤ n) :
    ∃ t : Fin b ↪o Fin n, Ready (T.pick t) V E f (w ∘ t) := by
  obtain ⟨t,a,h⟩ := StationWalks.sample many
  refine ⟨t,?_⟩
  intro x y g i j l
  have v := h l
  have w' (o) := walk p g (i:=t i) (j:=t j) (by omega) o
  have e := (w' false).1
  have b := (w' true).1
  rw [←eq] at e b
  have m := p.outer _ g.last (t j)
  have z := (OutwardRows.normal_height (f:=f) m.mem m.left (hi _ g.last (t j))).1
  obtain ⟨r,s,u,d⟩ := view (f:=f) e b z (p.short g.last (a j) false) (p.short g.last (a j) true)
  have q := max_le (scale p g.last (a j) false) (scale p g.last (a j) true)
  refine ⟨r,s,?_,d,le_min (w' false).2 (w' true).2⟩
  exact u.trans (by change 2*max _ _ ≤ 4*chordSize T (t j) y; linarith only [q])

end
end Voronoi.OpenRays
