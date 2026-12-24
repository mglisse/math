import Voronoi.Compression.Valley

/-!
# Rapid growth on the monotone half

No sorting is needed. Divide the new widths by the least old width.
If growth is slow then at most 65 different quotients are available.
-/

namespace Voronoi.Compression

open Finset Log Log.Cut Log.Cut.Overlap
open scoped Classical
noncomputable section

variable {α β ι : Type} {k r n b t h H M i j l d m : ℕ}
variable {V : Bool → α → β} {E F S T : Finset α}
variable {P : α → α → Prop} {a : Bool} {e f g x y z : α}
variable {p q : Track α}

theorem crowded (u : Hub V S P a T) (x y : α → ℕ)
    (pos : ∀ e ∈ T, 0 < x e) (slow : ∀ e ∈ T, y e ≤ 64*x e)
    (ord : ∀ f ∈ T, ∀ g ∈ T, P f g → x g < x f ∧ y f + x g < y g) : False := by
  obtain ⟨z,m,d⟩ := exists_min_image T x (card_pos.mp (by rw [u.size]; decide))
  have s := pos z m
  have upper (f) (b : f ∈ T) : y f ≤ 64*x z := by
    rcases eq_or_ne f z with rfl|e
    · exact slow _ m
    rcases u.total b m e with l|l
    · have h := (ord _ b _ m l).2
      have := slow _ m
      omega
    exact ((d f b).not_gt (ord _ m _ b l).1).elim
  have step (f) (b : f ∈ T) (g) (t : g ∈ T) (l : P f g) : y f / x z < y g / x z := by
    have r := (ord _ b _ t l).2
    have b := d g t
    rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,← Nat.add_div_right _ s]
    exact Nat.div_le_div_right (by omega)
  have size : T.card ≤ (range 65).card := by
    refine card_le_card_of_injOn (fun e => y e / x z) ?_ ?_
    · intro e b
      exact mem_range.mpr ((Nat.div_lt_iff_lt_mul s).mpr (by have := upper e b; omega))
    · intro e b f t eq
      by_contra ne
      rcases u.total b t ne with l|l
      · exact (step e b f t l).ne eq
      · exact (step f t e b l).ne eq.symm
  rw [card_range,u.size] at size
  omega

variable {c : Stamp h}

theorem separated (u : Rich V h M c) (up : Uphill α h c) (z : Hub V S P a T)
    (s : Rules V S P p h M) (d : ∀ e ∈ S, stamp h p e = c)
    (t : i+2 ≤ h) (b : ∀ e ∈ S, high p a i e)
    (x : f ∈ T) (y : g ∈ T) (r : P f g) :
    width p i g < width p i f ∧
      width p (i+1) f + width p i g < width p (i+1) g := by
  have t₀ : i < h := by omega
  have t₁ : i+1 < h := t
  obtain ⟨e,l⟩ := z.front x y r
  have next {v} (m : v ∈ S) := u.alternate (d _ m) t₀ (b _ m)
  have more := u.alternate (d _ l.first) t₁ (next l.first)
  rw [Bool.not_not] at more
  constructor
  · have c₁ := s.order l.middle l.last (!a) (by simpa using l.two) l.finish i t₀.le
    have c₂ := s.same l.middle l.last _ l.two i t₀.le
    have g₁ := (b _ l.middle).gap
    have g₂ := (b _ l.last).gap
    omega
  · have d₁ := first_increment s l t₀ (next l.first) (next l.middle) (b _ l.last)
    have d₂ := last_increment s l t₁ more (next l.middle) (next l.last)
    have d₃ := up (d _ l.first) t₁
    omega

theorem Rich.fast (u : Rich V h M c) (up : Uphill α h c) (x : stamp h p e = c)
    (t : i+2 ≤ h) : 64 * width p i e < width p (i+1) e := by
  have t₀ : i ≤ h := by omega
  obtain ⟨a,b⟩ : ∃ a, high p a i e := by
    rcases u.different (a:=false) x t₀ with z|z
    · exact ⟨_,z⟩
    · exact ⟨_,z⟩
  obtain ⟨S,T,P,q,w,s,v⟩ := u a
  have same (z) (m : z ∈ S) : high q a i z := ((imitate x (v z m)).sign t₀).mp b
  by_contra bad
  refine crowded w (width q i) (width q (i+1)) (fun _ m => (same _ (w.sub m)).pos)
    (fun z m => le_of_not_gt (mt ((imitate x (v z (w.sub m))).rapid t₀).mpr bad)) ?_
  exact fun _ m _ n l => separated u up w s v t same m n l

end
end Voronoi.Compression
