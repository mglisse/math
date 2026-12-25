import Voronoi.TopTurns.Relay

/-!
# A sequence of turns on incident edges
-/

namespace Voronoi.TopTurns

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars NodeRows TopRows TopWalk
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {w : Finset S.label → S.label → S.label → ℝ}
variable {D₁ a₀ t₁ : Finset S.label → ℝ} {P₀ : Stations.Data S.label} {τ : Bool}

variable (p : Fixed T V E L D₁ w Y c ε η R H a₀ t₁ P₀ τ)
include p

theorem front (a : c ≤ δ) (l : 2*G ≤ H)
    (g : ∀ i, 5 < (t i).val) (s : ∀ ⦃i j⦄, i < j → (t i).val+5+1 < (t j).val) :
    Front (T.pick t) V E L t₁ (Angular.axes P₀.frame τ) G δ := by
  have v := p.ready.board
  have r := v.thin
  rw [p.ready.length] at r
  refine ⟨p.toSeen.pick t,axes_caps v.caps τ,r,fun _ m => start (T:=T) p m,?_,?_,
    fun _ _ m _ u eq i j o => p.near_core m u eq (t i) (by exact Nat.lt_of_succ_lt (g j)) o l,
    fun _ m i _ lt => radius (T:=T) p m (Nat.lt_of_succ_lt (g i)) (t.strictMono lt),?_⟩
  · intro e m i j
    have x := p.outer _ m (t i)
    have y := p.outer _ m (t j)
    exact (v.cap _ x.mem _ x.left _ y.mem _ y.left).trans a
  · intro e m
    have x := p.core _ m
    exact (v.aligned _ x.mem _ x.right _ x.mem _ x.left).trans a
  intro e m z u h i j lt
  have w := s lt
  let k : Fin n := ⟨(t i).val+1,by omega⟩
  exact relay (T:=T) (l:=k) (j:=t j) p m u h (Nat.lt_of_succ_lt (g i)) (Nat.lt_succ_self _)
    (by change (t i).val+1 < (t j).val; omega)

end
end Voronoi.TopTurns
