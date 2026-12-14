import Voronoi.Arbitrary.Normal

/-!
# Moving a feature to the common foot of its labels
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

variable {C : Cell L} {A : Finset (Cell L)}

theorem projected {a b : Site R3} (f : a.foot x = p) (e : b.foot p = p)
    (w : b.score x ≤ a.score x) : b.foot x = p := by
  have g := b.power_at x (b.station p)
  change inner ℝ x (b.foot p)-‖b.foot p‖^2/2 =
    b.score x-(b.station p-b.station x)^2/2 at g
  have h := a.power x
  rw [e] at g
  rw [f] at h
  have k : (b.station p-b.station x)^2 = 0 := by
    linarith only [g,h,w,sq_nonneg (b.station p-b.station x)]
  unfold Site.foot at e ⊢
  rwa [sub_eq_zero.mp (sq_eq_zero_iff.mp k)] at e

/-- Only the labels of the feature have to share their foot. Other lines
may tie there with different feet. -/
theorem shared [Fintype α] (size : 2 ≤ C.labels.card)
    (m : x ∈ closure C.part) (q : Common L C.labels x) :
    ∃ p, ZeroTie L p ∧ p ∈ closure C.part := by
  have ne := card_pos.mp (show 0 < C.labels.card by omega)
  obtain ⟨i,hi⟩ := ne
  let p := (L i).foot x
  let T := winners L p
  have a : Exact L T p := exact_winners _ _
  have f (j) (hj : j ∈ C.labels) : (L j).foot p = p := by
    unfold p
    rw [← q j hj i hi,foot_self]
  have sub : C.labels ⊆ T := fun j hj => (a j).mpr fun k => on_wins (f _ hj) _
  have z : ZeroTie L p := ⟨size.trans (Finset.card_le_card sub),i,sub hi,f _ hi⟩
  have g (j) (hj : j ∈ T) : (L j).foot x = p :=
    projected (a:=L i) rfl (z.on hj) (C.weak_at m i hi j)
  have tied : Common L T x := fun j hj k hk => (g _ hj).trans (g _ hk).symm
  have d : Normal L T (p-x) := by
    intro j hj
    rw [← g j hj,← neg_sub,inner_neg_right]
    exact neg_eq_zero.mpr ((L j).residual_orth _)
  have b := Cell.translate_tied m ⟨i,hi⟩ d sub tied.equal (by rwa [add_sub_cancel])
  exact ⟨p,z,by rwa [add_sub_cancel] at b⟩

end Voronoi.Levels
