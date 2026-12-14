import Voronoi.Arbitrary.Normal

/-!
# Which features must be counted at the listed points?
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

theorem Rich.different (h : Rich L T x) : ¬ Common L T x := by
  intro u
  have n := h.three
  have e := repeat_single L T x
  rw [u.repeated (by omega)] at e
  have m := h.1
  omega

variable [Fintype α]

def Good (L : α → Site R3) (x : R3) :=
  Rich L (winners L x) x ∧ Continues L (winners L x) x

theorem Good.mixed (h : Good L x) (q : Listed L x) : Mixed L x := by
  rcases q with b|z|m
  · exact False.elim (b.2 h.2)
  · exact False.elim (h.1.different z.common)
  · exact m

theorem Good.price (h : Good L x) : weight L x = loadAt L x :=
  if_neg (fun b => b.2 h.2)

theorem Listed.price (q : Listed L x) (h : ¬ Good L x) : mult L x ≤ 3 * weight L x := by
  unfold weight
  split_ifs with b
  · omega
  · exact (q.resolve_left b).poor fun r => b ⟨r,fun g => h ⟨r,g⟩⟩

namespace Cell

variable {C : Cell L}

structure Charged (C : Cell L) (x : R3) : Prop where
  many : 2 ≤ C.labels.card
  reached : x ∈ closure C.part
  listed : Listed L x
  wanted : Good L x → C.labels ≠ winners L x ∧ ∃ i ∈ C.labels, i ∈ repeated L x

theorem Charged.subset (q : Charged C x) : C.labels ⊆ winners L x :=
  (C.weak_at q.reached).subset (exact_winners _ _)

theorem charge_zero (size : 2 ≤ C.labels.card) (m : x ∈ closure C.part)
    (h : Common L (winners L x) x) : ∃ z, Charged C z := by
  have ne : C.labels.Nonempty := card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := ne
  have sub := (C.weak_at m).subset (exact_winners _ _)
  let p := (L i).foot x
  have q (j) (hj : j ∈ winners L x) : (L j).foot x = p := h j hj i (sub hi)
  have f (j) (hj : j ∈ winners L x) : (L j).foot p = p := by
    rw [← q j hj,foot_self]
  have o : Normal L (winners L x) (p-x) := by
    intro j hj
    rw [← q j hj,← neg_sub,inner_neg_right]
    exact neg_eq_zero.mpr ((L j).residual_orth _)
  have w : Weak L (winners L x) p := fun j hj k => on_wins (f j hj) (L k)
  have b : p ∈ closure C.part := by
    have e := approaches m (show C.labels.Nonempty from ⟨i,hi⟩) o (exact_winners _ _)
      (by rw [add_sub_cancel]; exact w)
    rwa [add_sub_cancel] at e
  have u := w.subset (exact_winners _ _)
  have z : ZeroTie L p :=
    ⟨size.trans (Finset.card_le_card (sub.trans u)),i,u (sub hi),foot_self _ _⟩
  exact ⟨p,size,b,.inr (.inl z),fun g => False.elim (g.1.different z.common)⟩

theorem no_charge_at (size : 2 ≤ C.labels.card) (big : 3 ≤ C.support.card)
    (free : ¬ ∃ x, Charged C x) (q : Top C T x) :
    Rich L T x ∧ Continues L T x ∧ (C.labels ≠ T → C.labels ⊆ singles L T x) := by
  have e := winners_eq q.wins
  have n := big.trans (q.largest _ _ C.top.reached C.top.wins)
  rw [← e] at n ⊢
  have diff : ¬ Common L (winners L x) x := fun h => free (charge_zero size q.reached h)
  have g : Good L x := by
    by_contra ng
    have l : Listed L x := by
      by_contra f
      have u := (unlisted f n).resolve_left diff
      exact ng ⟨rich_of_sep u.1 n,u.2⟩
    exact free ⟨x,size,q.reached,l,fun s => False.elim (ng s)⟩
  refine ⟨g.1,g.2,?_⟩
  intro d i hi
  by_contra r
  have m : i ∈ repeated L x := mem_sdiff.mpr ⟨e.symm ▸ q.subset hi,r⟩
  have l : Listed L x := .inr (.inr ⟨diff,i,m⟩)
  exact free ⟨x,size,q.reached,l,fun _ => ⟨d,i,hi,m⟩⟩

theorem classification [Nonempty α] (C : Cell L) :
    C.labels.card = 1 ∨ (C.labels.card = 2 ∧ C.Uncut (ties L C.labels)) ∨
    C.Kept ∨ ∃ x, C.Charged x := by
  by_cases a : C.labels.card = 1
  · exact .inl a
  have p := card_pos.mpr C.win.nonempty
  have size : 2 ≤ C.labels.card := by omega
  by_cases b : C.support.card ≤ 2
  · exact .inr (.inl (exposed_pair size b))
  by_cases n : ∃ x, Charged C x
  · exact .inr (.inr (.inr n))
  have g := fun {T x} (q : Top C T x) => no_charge_at size (by omega) n q
  exact .inr (.inr (.inl ⟨size,fun _ _ q => (g q).1,fun _ _ q => (g q).2.1,
    fun _ _ q => (g q).2.2⟩))

end Cell

end Voronoi.Arbitrary
