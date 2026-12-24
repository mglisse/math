import Voronoi.Compression.Increments

/-!
# There is a monotone half of the width sequence
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

variable {c : Stamp h}

theorem Rich.preceding (u : Rich V h M c) (x : stamp h p e = c) (t : i < h)
    (b : high p a (i+1) e) : high p (!a) i e :=
  (u.different x t.le).resolve_left (fun v => b.side (u.alternate x t v))

theorem Rich.rise (u : Rich V h M c) (x : stamp h p e = c) (t : i+2 ≤ h)
    (le : width p i e ≤ width p (i+1) e) :
    width p (i+1) e ≤ width p (i+2) e := by
  obtain ⟨a,b⟩ : ∃ a, high p a (i+1) e := by
    rcases u.different (a:=false) x (show i+1 ≤ h by omega) with z|z
    · exact ⟨_,z⟩
    · exact ⟨_,z⟩
  obtain ⟨S,T,P,q,w,s,v⟩ := u a
  obtain ⟨d,f,g,l⟩ := w.walk
  have t₀ : i < h := by omega
  have t₁ : i+1 < h := t
  have hi {z} (m : z ∈ S) : high q a (i+1) z := ((imitate x (v z m)).sign t₀).mp b
  have after {z} (m : z ∈ S) := u.alternate (v z m) t₁ (hi m)
  have prior {z} (m : z ∈ S) := u.preceding (v z m) t₀ (hi m)
  have y := first_increment s l t₁ (after l.first) (after l.middle) (hi l.last)
  have z := last_increment s l t₀ (hi l.first) (prior l.middle) (prior l.last)
  have r := ((imitate x (v _ l.last)).rise t₀.le).mp le
  apply ((imitate x (v _ l.first)).rise t₁.le).mpr
  omega

theorem Rich.rising (u : Rich V h M c) (x : stamp h p e = c) (l : i ≤ j) (t : j < h)
    (le : width p i e ≤ width p (i+1) e) : width p j e ≤ width p (j+1) e := by
  induction j, l using Nat.le_induction with
  | base => exact le
  | succ j _ ih => exact u.rise x t (ih (by omega))

def Uphill (α : Type) (h : ℕ) (c : Stamp h) :=
  ∀ ⦃p : Track α⦄ ⦃e⦄, stamp h p e = c → ∀ ⦃i⦄, i < h → width p i e ≤ width p (i+1) e

theorem uphill (x : stamp h p e = c) (t : ∀ i, i < h → width p i e ≤ width p (i+1) e) :
    Uphill α h c :=
  fun _ _ z _ l => ((imitate x z).rise l.le).mp (t _ l)

theorem half {d : Palette H} (u : Plentiful V H M d) (pos : 0 < H) :
    Uphill α H d.2.1 ∨ Uphill α H d.2.2 := by
  obtain ⟨S,T,P,p,w,s,v⟩ := u false
  obtain ⟨f,m,_⟩ := w.pair
  have y := w.sub m
  have x : stamp (2*H) p f = d.1 := congrArg Prod.fst (v _ y)
  by_cases a : width p H f ≤ width p (H+1) f
  · have z : stamp H (suffix H p) f = d.2.1 := congrArg (fun c : Palette H => c.2.1) (v _ y)
    refine .inl (uphill z ?_)
    exact fun i l => u.full.rising (p:=p) x (Nat.le_add_right H i) (by omega) a
  · have z : stamp H (back H M p) f = d.2.2 := congrArg (fun c : Palette H => c.2.2) (v _ y)
    refine .inr (uphill z ?_)
    intro i l
    rw [back_width s y l.le,back_width s y l]
    refine le_of_not_ge (fun q => a ?_)
    rw [show H-i = H-(i+1)+1 by omega] at q
    exact u.full.rising x (Nat.sub_le ..) (by omega) q

end
end Voronoi.Compression
