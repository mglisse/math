import Voronoi.StationStars.Stages

/-!
# Only one failing second label per first vertex
-/

namespace Voronoi.StationStars

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {f : Frame R3} {s : ℝ} {w : Finset S.label → ℝ}
variable {T₈ : Table S Z 8} {R₀ : Fin 8 → Set ℝ}

theorem Stage.single (p : Stage T₈ V E L f s R₀) (m : e ∈ E) (u : z ∈ E)
    (eq : V false e = V false z) (v : Bad T₈ V E f e) (h : Bad T₈ V E f z) :
    (T₈.l e).2 = (T₈.l z).2 := by
  let r (i : Fin 4) : Fin 8 := ⟨i.val+1,by omega⟩
  have a := p.outer _ m 5
  refine Stations.unique p.caps (p.caps.near _ a.mem _ a.left) (fun i => R₀ (r i))
    (fun _ _ lt => p.order (show r _ < r _ from Fin.mk_lt_mk.mpr (Nat.add_lt_add_right lt 1)))
    (fun i => p.trial m m rfl v _ ?_ ?_) (fun i => p.trial u m eq.symm h _ ?_ ?_)
  all_goals simp only [r,Fin.lt_def]; norm_num <;> omega

/-- Translation preserves the readings, hence also the two comparisons
that define a failure. -/
def move (T : Table S Z n) (O : R3) : Table (S.inUnits O one_pos) Z n :=
  ⟨T.l,T.C,T.X⟩

theorem read_move (T : Table S Z n) (O : R3) (f : Frame R3) (i e) :
    read (move T O) f i e = read T f i e := by
  unfold read Stations.value
  rw [Guard.normal_shift]
  rfl

theorem Bad.move (p : Bad T₈ V E f e) (O : R3) :
    Bad (StationStars.move T₈ O) V E f e := by
  obtain ⟨x,m,h,v⟩ := p
  refine ⟨x,m,h,?_⟩
  rwa [read_move,read_move]

end
end Voronoi.StationStars
