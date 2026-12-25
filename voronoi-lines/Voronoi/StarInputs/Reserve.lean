import Voronoi.StarInputs.Prepare

/-!
# All tests on a chosen edge use one translated origin
-/

namespace Voronoi.StarInputs

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder Breadth Paths Bundle Chords Copies PinnedRadii
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N X Y U V W O : R3} {a d r s c θ τ ε δ σ h t A B C D E H K M R : ℝ}
variable {n q : ℕ} {β : Type} {name : S.label → S.label → β}
variable {I J : Fin n → Finset S.label} {g : RayGrid}
variable {I' J' : Fin (PinnedRadii.count g n) → Finset S.label} {m₀ : PinnedRadii.Color g n}

theorem Input.prepared {W : Fin (n+1) → Finset S.label}
    (p : Input S c B R ε x y k W) (b : Setup S c B A K R D ε) :
    Prepared S c B A K R x y W := by
  obtain ⟨T,v⟩ := p.limit (Nat.succ_pos n)
  refine b.limits.reserve (limit:=fun _ => T) b.gap.toRoom ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ _ ⟨rfl,rfl⟩
    exact p.hit
  · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ i j h
    exact p.grow i j h
  · rintro _ _ ⟨rfl,rfl⟩ i
    exact (p.ready i T (v i).2).1 (v i).1
  · rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ i
    exact p.base b (p.start i)
  · rintro _ _ ⟨rfl,rfl⟩
    exact p.tiny b
  rintro _ _ _ _ ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ i j
  exact p.close b p i j

theorem Input.code (p : Input S c B R ε x y k I') (b : Setup S c B A K R D ε) :
    ∃ m₀, Coded g n S c B x y I' m₀ :=
  PinnedRadii.encode g (p.prepared b)

end
end Voronoi.StarInputs
