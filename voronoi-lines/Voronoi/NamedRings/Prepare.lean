import Voronoi.NamedRings.Combined

/-!
# Positions in the original sample realizing the radius band
-/

namespace Voronoi.NamedRings

open Finset Exponent Exponent.Count Exponent.Nearest Endpoint ContactOrder Compression Mount LocalKeys LocalMount
open scoped Classical
noncomputable section

variable {d n m b h L J k D : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F : Finset Z} {V : Bool → Z → β} {e z : Z}
variable {a o : Bool} {K G : ℝ} {i j : Fin n} {t : Fin b ↪o Fin n}
variable {U : Type} [MetricSpace U] {p : Base S U}
variable {A : Sheet S Z n}
variable {κ : Type} {π₀ : κ → S.label} {name : S.label → S.label → κ}
variable {f : Finset S.label → Finset κ}
variable [LinearOrder κ] [Fintype κ]

omit [LinearOrder κ] [Fintype κ]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem prepare (s : 0 ≤ K) (w : NamedKeys.Places name S.M (Guard.band S) Y h L n J K) :
    ∃ p : Base S Y, NamedKeys.Check name S.M p.key h L n J K := by
  obtain ⟨v,t,r⟩ := w
  obtain ⟨c,y⟩ := Mount.numbers v
  obtain ⟨p,hp⟩ := Ribbon.plan (S:=S) (c:=c)
    (fun i a j b d => r i a j b ((y _ _).mpr d))
  obtain ⟨R,l⟩ := p.unit_exists
  obtain ⟨u,test,eq,sep⟩ := NamedKeys.prepare t s R
  exact ⟨⟨p,u,fun i j => by rw [hp,eq,y],R,l,sep⟩,test⟩

end
end Voronoi.NamedRings
