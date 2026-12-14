import Voronoi.LinearSlice.Scales

/-!
# Both orientations of the common direction
-/

namespace Voronoi.LinearSlice

open Exponent Nearest LiftedSlice Log.Wall Reach Finset Exponent.Count Short
open scoped Classical
noncomputable section

variable {α β : Type} {b n m k q l h : ℕ}
variable {X Y P Q U W D : R3} {p a z H r t : ℝ} {M : Site R3}
variable {A : α → Site R3} {V : Finset α} {s : α → Bool} {i j c d : α}
variable {f : View}
variable {F T : α → α → Prop} {left : α → Prop} {L R B : Fin b → ℝ}

def length (n m : ℕ) := horizontal n m + (Log.Sweep.poles m+1)

def bill (n m d h : ℕ) := Fintype.card (Fin d × Bool) *
  (orderCost n m (length n m) h + Log.Sweep.sideCost m h)

theorem bill_slow (n m d : ℕ) : Slow (bill n m d) :=
  (Slow.const _).mul (((Slow.const _).mul (slow n m)).add (PlaneCost.side m))

variable [Fintype α] [DecidableEq α]

theorem pack {d : ℕ} {g : Fin d → R3} (ax : Axes d g)
    (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (sk : Skew A) (size : (Fintype.card α)^4 ≤ 2^h)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    {L R : Fin (length n m) → ℝ} (v : Scales L R)
    (occ : ∀ ⦃i j⦄, F i j → Range A V s L R i j) :
    Sparse univ F q (bill n m d h) := by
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
  · let t := Reach.takeFirst (Nat.le_add_left (Log.Sweep.poles m+1) (horizontal n m))
    refine Sparse.grow ?_ (Nat.le_add_left _ _)
    refine Log.Sweep.one (M:=⟨g i,0⟩) (V:=V) (s:=s)
      (L:=squared L ∘ t) (H:=squared R ∘ t) Frame.euclidean codes sk size
      (fun _ _ z => lr z.1) (fun _ _ e => v.gap (t.strictMono e)) ?_
    exact fun _ _ z u => (occ z.1).straddles v (ax.1 _) z.2.1 z.2.2 (t u)
  · refine Sparse.grow ?_ (Nat.le_add_right _ _)
    refine vertical (V:=V) (s:=s) (ax.1 i) paths codes sk size (Nat.le_add_right _ _)
      (fun _ _ z => lr z.1) v.gap v.strict ?_
    exact fun _ _ z => (occ z.1).both v (ax.1 _) z.2.1 z.2.2

end
end Voronoi.LinearSlice
