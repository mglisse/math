import Voronoi.AnchorRows.Swap

/-!
# Either endpoint may remain close
-/

namespace Voronoi.AnchorRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → ℝ} {tag : Breadth.Keys S q} {j₀ : Fin q}

theorem series (p : Series T V E L w Y G) : Series (swap T) (flip V) E L w Y G :=
  ⟨⟨bounded p.copies,fun _ l => (p.core _ l).symm,fun _ l i => (p.outer _ l i).symm⟩,
    p.high,p.start,p.near,fun a => p.close (!a),fun a => p.later (!a)⟩

def Stays (T : Table S Z n) (w : Finset S.label → ℝ) (Y : Z → R3) (G : ℝ)
    (e : Z) (i : Fin n) (a : Bool) :=
  ∀ j, G*‖contact T i e a-Y e‖ ≤ w (T.X j e)

def Trapped (T : Table S Z n) (E : Finset Z) (w : Finset S.label → ℝ) (Y : Z → R3) (G : ℝ) :=
  ∀ e ∈ E, ∀ i, ∃ a : Bool, Stays T w Y G e i a

def Same (T : Table S Z n) (w : Finset S.label → ℝ) (Y : Z → R3) (G : ℝ)
    (tag : Breadth.Keys S q) (e : Z) (i : Fin n) (c : Bool × Fin q) :=
  Stays T w Y G e i c.1 ∧ tag (T.X i e) (T.label e c.1) = c.2

theorem supply (p : Trapped T E w Y G) (tag : Breadth.Keys S q) (m : e ∈ E) (i) :
    ∃ c, Same T w Y G tag e i c := by
  obtain ⟨a,u⟩ := p _ m i
  exact ⟨(a,tag (T.X i e) (T.label e a)),u,rfl⟩

theorem pick {i' : Fin b} {c' : Bool × Fin q} (u : Same T w Y G tag e (t i') c') :
    Same (T.pick t) w Y G tag e i' c' :=
  ⟨fun _ => u.1 _,u.2⟩

end
end Voronoi.AnchorRows
