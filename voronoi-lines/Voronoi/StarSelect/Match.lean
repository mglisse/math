import Voronoi.StarSelect.Code

/-!
# One common subsequence with increasing radii at every first vertex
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

theorem match_edges (b₀ : StarInputs.Setup S c B A K R D ε) (k₀ : StarInputs.Keys S name K)
    (p : Series T₀ V E L S.d Y H) (h : Wide H R ε) (o : Origins T₀ V E H O₀)
    (r : Ready T₀ E c B ε) (sync : Synced name V E T₀.l)
    (sub : F ⊆ E) (ne : F.Nonempty) (fit : ∀ e ∈ F, Coded g n T₀ O₀ V c B e m₀) :
    ∃ t : Fin n ↪o Fin (PinnedRadii.count g n+1), Rise (T₀.pick t) V F := by
  obtain ⟨x,m⟩ := ne
  let t := OrderEmbedding.ofStrictMono _ (fit _ m).mono
  exact ⟨t,fun _ u _ l a _ _ lt => radii b₀ k₀ p h o r sync
    (sub u) (sub l) a (fit _ u) (fit _ l) lt⟩

theorem select (b₀ : StarInputs.Setup S c B A K R D ε) (k₀ : StarInputs.Keys S name K)
    (p : Series T₀ V E L S.d Y H) (h : Wide H R ε)
    (r : Ready T₀ E c B ε) (sync : Synced name V E T₀.l) (pin : Pin T₀ E Y H)
    (test : ∀ F ⊆ E, ∀ t : Fin n ↪o Fin (PinnedRadii.count g n+1),
      Rise (T₀.pick t) V F → ThinAt V F J) :
    ThinAt V E (J*Fintype.card (PinnedRadii.Color g n)) := by
  obtain ⟨O,v⟩ := origins p pin h.high
  obtain ⟨f,w⟩ := code b₀ p h v r
  apply ThinCodes.finite f
  intro F s ne a
  obtain ⟨x,m⟩ := ne
  have fit (e) (u : e ∈ F) : Coded g n T₀ O V c B e (f x) := by
    rw [a _ m _ u]
    exact w _ (s u)
  obtain ⟨t,z⟩ := match_edges b₀ k₀ p h v r sync s ⟨x,m⟩ fit
  exact test _ s t z

end
end Voronoi.StarSelect
