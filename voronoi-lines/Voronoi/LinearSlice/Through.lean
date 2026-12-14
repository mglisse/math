import Voronoi.LinearSlice.Scene
import Voronoi.Log.Sweep

/-!
# Two rank cuts give one separating plane throughout the intervening bands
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

namespace Plan

variable [Fintype α] {p : Plan A b h}

theorem separate (p : Plan A b h) {t : Fin b} (r : Across (p.scene t) T) :
    ∃ c : ℝ, ∀ ⦃i j⦄, T i j →
      Log.Split.Across false (p.x t i) c (p.x t j) := by
  obtain ⟨c,w⟩ := Log.Split.finish (V:=univ) (f:=p.x t) (F:=T)
    (fun _ _ _ => ⟨mem_univ _,mem_univ _⟩)
    (fun _ _ _ _ x y => p.lt.mp (r x y))
  exact ⟨c,fun i j e => w e⟩

theorem wall (p : Plan A b h) {a z : Fin b} (lt : a < z)
    (pass : ∀ ⦃i j⦄, T i j → Flight p.f A i j (p.X i j) p.H)
    (first : Across (p.scene a) T) (last : Across (p.scene z) T) :
    ∃ U : Log.Wall R3, ∀ ⦃i j⦄, T i j → ∀ ⦃t⦄, a < t → t < z →
      U.Splits ((A i).foot (p.X i j t)) ((A j).foot (p.X i j t)) := by
  obtain ⟨c,r⟩ := p.separate first
  obtain ⟨d,l⟩ := p.separate last
  refine ⟨tilted p.f.U p.f.W false (p.H a) (p.H z) c d,?_⟩
  intro i j g t at' tz
  have v := pass g
  have m := v.hi at'
  have n := v.lo t
  exact tilt v.first v.last (p.inc lt).ne
    (Set.mem_uIcc.mpr (.inl ⟨m.1.le,n.1.le.trans (p.inc tz).le⟩))
    (Set.mem_uIcc.mpr (.inl ⟨m.2.le,n.2.le.trans (p.inc tz).le⟩)) (r g) (l g)

def mid (t : Fin (n+2) ↪o Fin b) (i : Fin n) : Fin b := t i.succ.castSucc

theorem mid_strict (t : Fin (n+2) ↪o Fin b) : StrictMono (mid t) :=
  fun _ _ e => t.strictMono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.succ_lt_succ_iff.mpr e))

variable [DecidableEq α]

theorem through (p : Plan A b h) (codes : Log.Gate.Codes R3 m) (sk : Skew A)
    (size : (Fintype.card α)^4 ≤ 2^h)
    (lr : ∀ ⦃i j⦄, F i j → left i ∧ ¬left j)
    (gaps : ∀ ⦃a z⦄, a < z → R a < L z)
    (pass : ∀ ⦃i j⦄, F i j → p.Works V s i j)
    (occ : ∀ ⦃i j⦄, F i j → ∀ t, Log.Occurs A V s i j (p.X i j t) (L t) (R t)) :
    Through p.scene F (Log.Sweep.poles m+1) (Log.Sweep.sideCost m h) q := by
  intro t T sub a c
  have d : 0 < Fin.last (Log.Sweep.poles m + 1 + 1) := Nat.succ_pos _
  obtain ⟨U,u⟩ := p.wall (t.strictMono d) (fun _ _ v => (pass (sub v)).flight) a c
  refine Log.Sweep.one (s:=s) (V:=V) (M:=U) (L:=L ∘ mid t) (H:=R ∘ mid t)
    Frame.euclidean codes sk size (fun _ _ e => lr (sub e))
    (fun _ _ z => gaps (mid_strict t z)) ?_
  intro x y g r
  exact ⟨_,occ (sub g) _,u g (t.strictMono (show (0:Fin _) < r.succ.castSucc from
    Nat.succ_pos _)) (t.strictMono (Fin.castSucc_lt_last _))⟩

end Plan

end
end Voronoi.LinearSlice
