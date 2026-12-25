import Voronoi.StationRows.Join

/-!
# Using the first contact to orient the turn
-/

namespace Voronoi.StationRows

open Finset Exponent Exponent.Count Exponent.Nearest CoreTable GraphCopies PlaneCopies Compression ContactOrder RaySteps Stations StationStars
open scoped Classical
noncomputable section

variable {d n m b h L J k q : ℕ} {S : Sample R3 (some d)}
variable {Z β : Type} {E F W : Finset Z} {V : Bool → Z → β} {e x y z u v : Z}
variable {a a' o : Bool} {K G D A c M H R : ℝ} {i j l l' : Fin n} {t : Fin b ↪o Fin n}
variable {T : Table S Z n} {Y : Z → R3} {U N O P Q : R3} {σ : Bool → Bool}
variable {B η ε C μ δ ξ : ℝ} {I I' : Finset S.label} {r r' : S.label}
variable {P₀ : Stations.Data S.label} {τ ρ : Bool}
variable {t₀ : Fin b → Fin n} {J₀ : ℕ}

namespace Window

variable (q₀ : Window T V E L P₀ Y c ε η R H τ)
include q₀

theorem start (m : e ∈ E) : T.D e ≤ S.r (T.C e) := by
  have p := q₀.core _ m
  have t := q₀.board.cap _ p.mem _ p.right _ p.mem _ p.left
  have r := S.positive_r _ p.mem
  rw [Table.D,ShiftAngles.chord,dist_eq_norm,← Breadth.same_station p.mem]
  exact mul_le_of_le_one_right r.le (t.trans (by linarith only [q₀.board.setup.tiny]))

theorem near (m : e ∈ E) (u : z ∈ E) (h : V a e = V a z) (i j o) (l : 2*G ≤ H) :
    G*dist (contact T i e false) (T.Q z o) ≤ P₀.length (T.X j e) := by
  have p := q₀.pin (one (a:=false) m m rfl) i j
  have q := q₀.base (one u m h.symm) j o
  have r := mul_le_mul_of_nonneg_left (dist_triangle_right (contact T i e false)
    (T.Q z o) (Y e)) q₀.positive.le
  linarith only [p,q,r,q₀.board.first _ (q₀.outer _ m j).mem,mul_le_mul_of_nonneg_right l
    (dist_nonneg (x:=contact T i e false) (y:=T.Q z o))]

theorem front (a : c ≤ δ) (l : 2*G ≤ H) :
    Front T V E L P₀.length (Angular.axes P₀.frame τ) G δ := by
  have p := q₀.board
  refine ⟨q₀.toSeen,axes_caps p.caps τ,p.thin,fun _ m => q₀.start m,?_,?_,
    fun _ _ m _ u eq i j o => q₀.near m u eq i j o l,
    fun _ m _ _ lt => (q₀.left m m rfl lt).radius p,?_⟩
  · intro e m i j
    have x := q₀.outer _ m i
    have y := q₀.outer _ m j
    exact (p.cap _ x.mem _ x.left _ y.mem _ y.left).trans a
  · intro e m
    have x := q₀.core _ m
    exact (p.aligned _ x.mem _ x.right _ x.mem _ x.left).trans a
  intro e m z u h i j lt
  have eq : (T.l z).1 = (T.l e).1 := q₀.copies.fixed false u m h.symm
  rw [eq]
  exact ((q₀.left m u h lt).turn p).move (q₀.outer _ m i).mem

end Window

end
end Voronoi.StationRows
