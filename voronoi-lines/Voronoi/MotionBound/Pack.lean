import Voronoi.MotionBound.Reserve
import Voronoi.Exposure.PassageScales

/-!
# The two travel directions for arbitrary input
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow.Single

variable {α : Type} {d q b n m k h J : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}

variable {n₀ m₀ : ℕ}
open MovingPairs (Options)
open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}

def length (n₀ d n m J : ℕ) := StraightSlice.horizontal d n J + (poles n₀ d m J+1)

def bill (n₀ m₀ d n m k J : ℕ) := Fintype.card (Fin k × Bool) *
  (StraightSlice.orderCost d n J (length n₀ d n m J) + sideCost n₀ m₀ d m J)

theorem pack {g : Fin k → R3} (ax : Axes k g) (active : ∀ i, Active S (g i))
    (supply : PlaneCuts.Supply n₀ m₀) (roles : RoleGraph S F r r') (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h)
    (top : 2^h ≤ Towers.tower J)
    {L R : Fin (length n₀ d n m J) → ℝ} (v : Scales L R)
    (occ : ∀ ⦃i j⦄, F i j → Range S s L R i j) :
    Sparse univ F q (bill n₀ m₀ d n m k J) := by
  let dir (i : S.label) := aimed (s i) (S.L i)
  let T (c : Fin k × Bool) i j := F i j ∧ PointsTo (g c.1) (dir i) ∧
    (if c.2 then PointsTo (g c.1) (dir j) else PointsTo (-(g c.1)) (dir j))
  refine Sparse.finite T le_rfl ?_ ?_
  · intro i j w
    obtain ⟨k,l,r|r⟩ := ax.2 _ _ (norm_aimed (s i) (S.L i)) (norm_aimed (s j) (S.L j))
    · exact ⟨(k,true),w,l,r⟩
    · exact ⟨(k,false),w,l,r⟩
  rintro ⟨i,a⟩
  cases a
  · let t := Reach.takeFirst (Nat.le_add_left (poles n₀ d m J+1) (StraightSlice.horizontal d n J))
    refine Sparse.grow ?_ (Nat.le_add_left _ _)
    refine one (J:=J) (M:=⟨g i,0⟩) (s:=s)
      (L:=lo L ∘ t) (H:=hi R ∘ t) supply ⟨roles.diff,fun _ _ z => roles.color z.1⟩ codes size top
      (fun _ _ e => gaps v (t.strictMono e)) ?_
    exact fun _ _ z u => (occ z.1).straddles v (ax.1 _) z.2.1 z.2.2 (t u)
  · choose B p apart using fun t => gap (active i) (v.large t)
    refine Sparse.grow ?_ (Nat.le_add_right _ _)
    refine StraightSlice.vertical (J:=J) (s:=s) ⟨roles.diff,fun _ _ z => roles.color z.1⟩
      (ax.1 i) (active i) paths size top (Nat.le_add_right _ _)
      (gaps v) (increasing v p) apart ?_
    exact fun _ _ z => (occ z.1).both v p (ax.1 _) z.2.1 z.2.2

end Flow.Single

end
end Voronoi.Exposure
