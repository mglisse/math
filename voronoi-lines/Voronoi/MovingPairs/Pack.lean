import Voronoi.MovingPairs.Reserve
import Voronoi.LinearSlice.Scales

/-!
# Every edge has one of the two kinds of travel
-/

namespace Voronoi.MovingPairs

open Finset LinearSlice Exponent Nearest LiftedSlice Log.Wall Reach Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h J : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}
variable {n₀ m₀ : ℕ}

def length (n₀ n m J : ℕ) := horizontal n J + (poles n₀ m J+1)

def bill (n₀ m₀ n m d J : ℕ) := Fintype.card (Fin d × Bool) *
  (orderCost n J (length n₀ n m J) + sideCost n₀ m₀ m J)

variable [Fintype α] [DecidableEq α]

theorem pack {d : ℕ} {g : Fin d → R3} (ax : Axes d g)
    (supply : PlaneCuts.Supply n₀ m₀) (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h)
    (cap : 2^h ≤ Towers.tower J)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    {L R : Fin (length n₀ n m J) → ℝ} (v : Scales L R)
    (occ : ∀ ⦃i j⦄, F i j → Range A V s L R i j) :
    Sparse univ F q (bill n₀ m₀ n m d J) := by
  let dir (i : α) := aimed (s i) (A i)
  let T (c : Fin d × Bool) i j := F i j ∧ PointsTo (g c.1) (dir i) ∧
    (if c.2 then PointsTo (g c.1) (dir j) else PointsTo (-(g c.1)) (dir j))
  refine Sparse.finite T le_rfl ?_ ?_
  · intro i j w
    obtain ⟨k,l,r|r⟩ := ax.2 _ _ (norm_aimed (s i) (A i)) (norm_aimed (s j) (A j))
    · exact ⟨(k,true),w,l,r⟩
    · exact ⟨(k,false),w,l,r⟩
  rintro ⟨i,a⟩
  cases a
  · let t := Reach.takeFirst (Nat.le_add_left (poles n₀ m J+1) (horizontal n J))
    refine Sparse.grow ?_ (Nat.le_add_left _ _)
    refine one (J:=J) (Z:=⟨g i,0⟩) (V:=V) (s:=s)
      (L:=squared L ∘ t) (H:=squared R ∘ t) supply Frame.euclidean codes sk size cap
      (fun _ _ z => lr z.1) (fun _ _ e => v.gap (t.strictMono e)) ?_
    exact fun _ _ z u => (occ z.1).straddles v (ax.1 _) z.2.1 z.2.2 (t u)
  · refine Sparse.grow ?_ (Nat.le_add_right _ _)
    refine vertical (J:=J) (L:=squared L) (R:=squared R) (V:=V) (s:=s) (ax.1 i) paths sk size cap (Nat.le_add_right _ _)
      (fun _ _ z => lr z.1) v.strict ?_
    exact fun _ _ z => (occ z.1).both v (ax.1 _) z.2.1 z.2.2

end
end Voronoi.MovingPairs
