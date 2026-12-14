import Voronoi.Exposure.PassageScales

/-!
# One of finitely many directions works for both moving feet
-/

namespace Voronoi.Exposure

open Finset Set Filter Exponent Exponent.Nearest Exponent.LiftedSlice Exponent.Count
open scoped Classical Topology
noncomputable section

namespace Flow

variable {α : Type} {d q b n m k h : ℕ} {S : Sample R3 (some d)}
variable {W V T : Finset S.label} {i j a c : S.label} {Y : Layout S} {X U : R3}
variable {s : S.label → Bool} {F : S.label → S.label → Prop} {r r' : Fin (S.k+2)}
variable {G : Log.Gate R3} {M : Log.Wall R3} {l u p z : ℝ} {L H : Fin b → ℝ}
open LinearSlice Log.Wall
variable {f : View} {B R : Fin b → ℝ} {w : Fin b → Finset S.label} {t : Fin b}

def length (d n m : ℕ) := horizontal d n m + (poles d m+1)

def bill (d n m k h : ℕ) := Fintype.card (Fin k × Bool) *
  (orderCost d n m (length d n m) h + sideCost d m h)

theorem bill_slow (d n m k : ℕ) : Short.Slow (bill d n m k) :=
  (Short.Slow.const _).mul (((Short.Slow.const _).mul (cheap d n m)).add (slow d m))

theorem pack {g : Fin k → R3} (ax : Axes k g) (active : ∀ i, Active S (g i))
    (roles : RoleGraph S F r r') (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h)
    {L R : Fin (length d n m) → ℝ} (v : Scales L R)
    (occ : ∀ ⦃i j⦄, F i j → Range S s L R i j) :
    Sparse univ F q (bill d n m k h) := by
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
  · let t := Reach.takeFirst (Nat.le_add_left (poles d m+1) (horizontal d n m))
    refine Sparse.grow ?_ (Nat.le_add_left _ _)
    refine one (M:=⟨g i,0⟩) (s:=s)
      (L:=lo L ∘ t) (H:=hi R ∘ t) ⟨roles.diff,fun _ _ z => roles.color z.1⟩ codes size
      (fun _ _ e => gaps v (t.strictMono e)) ?_
    exact fun _ _ z u => (occ z.1).straddles v (ax.1 _) z.2.1 z.2.2 (t u)
  · choose B p apart using fun t => gap (active i) (v.large t)
    refine Sparse.grow ?_ (Nat.le_add_right _ _)
    refine vertical (s:=s) ⟨roles.diff,fun _ _ z => roles.color z.1⟩
      (ax.1 i) (active i) paths codes size (Nat.le_add_right _ _)
      (gaps v) (increasing v p) apart ?_
    exact fun _ _ z => (occ z.1).both v p (ax.1 _) z.2.1 z.2.2

end Flow

end
end Voronoi.Exposure
