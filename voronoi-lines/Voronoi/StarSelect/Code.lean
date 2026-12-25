import Voronoi.StarSelect.Link

/-!
# Choosing codes independently on all edges
-/

namespace Voronoi.StarSelect

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps RadialKeys AnchorRows
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {γ : Type} {name : S.label → S.label → γ} {g : Chords.RayGrid}
variable {T' : Table S Z (n+1)} {l₀ : ℕ} {O₀ : β → R3}
variable {T₀ : Table S Z (PinnedRadii.count g n+1)} {m₀ : PinnedRadii.Color g n}

theorem code (b₀ : StarInputs.Setup S c B A K R D ε)
    (p : Series T₀ V E L S.d Y H) (h : Wide H R ε) (o : Origins T₀ V E H O₀)
    (r : Ready T₀ E c B ε) :
    ∃ f : Z → PinnedRadii.Color g n, ∀ e ∈ E, Coded g n T₀ O₀ V c B e (f e) := by
  have one (e : Z) : ∃ a : PinnedRadii.Color g n, e ∈ E → Coded g n T₀ O₀ V c B e a := by
    by_cases m : e ∈ E
    · obtain ⟨a,u⟩ := (input p h o r m).code (g:=g) (n:=n) (b₀.shift _)
      exact ⟨a,fun _ => u⟩
    exact ⟨⟨fun _ => ⟨0,Nat.succ_pos _⟩,none,g.cell 0⟩,fun v => (m v).elim⟩
  choose f t using one
  exact ⟨f,t⟩

def take (m : PinnedRadii.Color g n) (i : Fin n) : Fin (PinnedRadii.count g n+1) :=
  (PinnedRadii.takeRow m i).succ

theorem Coded.mono (p : Coded g n T₀ O₀ V c B e m₀) : StrictMono (take m₀) :=
  fun _ _ h => Fin.succ_lt_succ_iff.mpr (PinnedRadii.Coded.mono p h)

theorem Rise.pick (p : Rise T V E) (s : F ⊆ E) (t : Fin b ↪o Fin n) :
    Rise (T.pick t) V F :=
  fun _ m _ u a _ _ lt => p _ (s m) _ (s u) a _ _ (t.strictMono lt)

end
end Voronoi.StarSelect
