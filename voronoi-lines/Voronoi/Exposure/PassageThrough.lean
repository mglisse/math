import Voronoi.Exposure.PassageChecks

/-!
# Counting the original ordered pairs using the two tests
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
variable {D : S.label → Site R3} {P : Plan S.L b h} {Z : Fin b → R3}

theorem through (roles : RoleGraph S F r r') (codes : Log.Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u)
    (chosen : ∀ ⦃i j⦄, F i j → ∃ w, Chosen P s L H i j w) :
    Reach.Through P.scene F (poles d m+1) (sideCost d m h) q := by
  intro t T sub a c
  have pos : 0 < Fin.last (poles d m + 1 + 1) := Nat.succ_pos _
  obtain ⟨U,u⟩ := P.wall (t.strictMono pos)
    (fun _ _ v => (chosen (sub v)).choose_spec.fly) a c
  refine one (s:=s) (M:=U) (L:=L ∘ Plan.mid t) (H:=H ∘ Plan.mid t)
    ⟨roles.diff,fun _ _ g => roles.color (sub g)⟩ codes size
    (fun _ _ z => ord (Plan.mid_strict t z)) ?_
  intro x y g r
  obtain ⟨w,z⟩ := chosen (sub g)
  refine ⟨w (Plan.mid t r),z.pass _,?_⟩
  have p := u g (t.strictMono (show (0:Fin _) < r.succ.castSucc from
    Nat.succ_pos _)) (t.strictMono (Fin.castSucc_lt_last _))
  rw [z.same] at p
  exact p

def need (d n m : ℕ) := Reach.layers (poles d m+1) (miss d n + miss d n)

def price (d n m h : ℕ) :=
  Reach.price (poles d m+1) (miss d n + miss d n) (sideCost d m h) h

theorem cheap (d n m : ℕ) : Short.Slow (price d n m) := Reach.cheap _ _ (slow d m)

theorem count (roles : RoleGraph S F r r') (paths : Paths n) (codes : Log.Gate.Codes R3 m)
    (size : (Fintype.card S.label)^4 ≤ 2^h) (many : need d n m ≤ b) (up : Active S P.f.U)
    (ord : ∀ ⦃t u⦄, t < u → H t < L u)
    (chosen : ∀ ⦃i j⦄, F i j → ∃ w, Chosen P s L H i j w)
    (inc : ∀ ⦃i j⦄, F i j → ∀ t, P.x t i < P.x t j) :
    Sparse univ F q (price d n m h) := by
  refine Reach.count (left:=fun i => S.color i = r) (checks roles paths up ord chosen)
    (through roles codes size ord chosen) P.straight many ?_ (fun _ _ g t => P.lt.mpr (inc g t))
  exact fun _ _ g => ⟨(roles.color g).1,fun e => roles.diff (e.symm.trans (roles.color g).2)⟩

end Flow

end
end Voronoi.Exposure
