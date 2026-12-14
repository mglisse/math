import Voronoi.Levels.Contact

/-!
# The neighborhood where an omitted label can force contact
-/

namespace Voronoi.Levels

open Exponent Exponent.Nearest Arbitrary Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v o : R3} {t r s : ℝ} {a b d m n G : ℕ}

def Push (L : α → Site R3) (S U : Finset α) (W : Set R3) (i : α) (a : Fin 7) :=
  ∀ (V : Finset α), V ∩ S = U → i ∈ V →
  ∀ w : α → R3, (∀ j ∈ U, w j = 0) → w i = drive a →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L w t), Reached B V U W

variable [Fintype α] {W : Set R3}

/-- Pick a point of the triple curve sufficiently near the center.
There is no exclusion condition on sampled labels outside its own winning set. -/
theorem push_near (e : Exact L T x) (q : Triple L U x)
    (m : U ⊆ T) (hW : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, y ∈ ties L U → ∀ i ∈ T,
      ∃ a : Fin 7, a ≠ 0 ∧ Push L (winners L y) U W i a := by
  obtain ⟨c⟩ := q.curve
  have ne := card_pos.mp (show 0 < U.card by rw [q.card]; decide)
  obtain ⟨j,hj⟩ := ne
  obtain ⟨r,p,g⟩ := c.near (P:=fun _ y => y ∈ W)
    ((continuousAt_snd (p:=(L,x))).eventually (eventually_mem_set.mpr hW))
  have z : (0:ℝ) ∈ Set.Icc (-r) r := ⟨(neg_neg_of_pos p).le,p.le⟩
  filter_upwards [c.left,c.coords.eventually
    (eventually_mem_set.mpr (Icc_mem_nhds (neg_neg_of_pos p) p))] with y ly hy tie i hi
  obtain ⟨a,da,pos⟩ := drive_pos (q.positive e.tied m hi) one_ne_zero
  refine ⟨a,da,?_⟩
  intro V eq iv w zero wi
  have gc : ∀ᶠ B in 𝓝 L, ContinuousAt (fun D => diff D i j (c.Y D 0)) B := by
    filter_upwards [g] with B v
    exact (diff_cont i j).continuousAt.comp (f:=fun A => (A,c.Y A 0))
      (x:=B) (continuousAt_id.prodMk_nhds (v _ z).2.2.2)
  have f0 : diff L i j x = 0 := sub_eq_zero.mpr (tied_sq_iff.mp e.tied _ hi _ (m hj))
  have l := force_product (f:=fun _ => 1) continuousAt_const f0 (zero _ hj)
    (by rw [wi]; exact pos)
  have keep : ∀ᶠ B in 𝓝 L, Outside B (winners L y) (c.Y B (c.z y)) := by
    have tend : Tendsto (fun B => (B,c.Y B (c.z y))) (𝓝 L) (𝓝 (L,y)) := by
      have u := continuousAt_id.prodMk_nhds (g.self_of_nhds _ hy).2.2.2
      simp only [id_eq,ly tie] at u
      exact u
    exact tend.eventually (outside_joint (exact_winners _ _))
  filter_upwards [c.fixed zero,l,(travel_near L w).eventually gc,
    (travel_near L w).eventually (g.and keep).eventually_nhds] with t start sg cont near
  have neg : diff (travel L w t) i j (c.Y (travel L w t) 0) < 0 := by
    rw [start]
    rwa [mul_one] at sg
  filter_upwards [near,cont.tendsto.eventually_lt_const neg] with B h loss
  refine reach_contact (Y:=c.Y B) ⟨j,hj⟩ eq hy z ?_ h.2 iv hj loss
  exact fun u hu => ⟨(h.1 u hu).1,(h.1 u hu).2.1,(h.1 u hu).2.2.1⟩

def Allows (L : α → Site R3) (x y : R3) (W : Set R3) :=
  ∀ U ⊆ winners L y, Triple L U x → ∀ i ∈ winners L x,
    ∃ a : Fin 7, a ≠ 0 ∧ Push L (winners L y) U W i a

theorem winners_near (L : α → Site R3) (x : R3) :
    ∀ᶠ y in 𝓝 x, winners L y ⊆ winners L x := by
  by_cases ne : Nonempty α
  · haveI := ne
    obtain ⟨j,hj⟩ := (exact_winners L x).nonempty
    filter_upwards [outside_near (exact_winners L x)] with y h i m
    by_contra v
    exact (h j hj i v).not_ge ((exact_winners L y).win m j)
  · exact Eventually.of_forall fun _ i _ => (ne ⟨i⟩).elim

theorem allows_near (L : α → Site R3) (hW : W ∈ 𝓝 x) :
    ∀ᶠ y in 𝓝 x, Allows L x y W := by
  unfold Allows
  refine eventually_all.mpr fun U => ?_
  by_cases m : U ⊆ winners L x ∧ Triple L U x
  · filter_upwards [push_near (exact_winners _ _) m.2 m.1 hW] with y h sub _
    exact h (sub_ties (exact_winners _ _).tied sub)
  · filter_upwards [winners_near L x] with y sub a q
    exact (m ⟨a.trans sub,q⟩).elim

end Voronoi.Levels
