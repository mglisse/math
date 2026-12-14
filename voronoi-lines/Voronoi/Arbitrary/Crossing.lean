import Voronoi.Arbitrary.Drive

/-!
# Perturbing a noncontinuing tie to a quartet
-/

namespace Voronoi.Arbitrary

open Exponent Exponent.Nearest Set Filter Finset
open scoped Classical Topology

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v : R3} {t r s : ℝ} {a b d m n : ℕ}

theorem same_zero (h : x ∈ ties L T) (hi : i ∈ T) (e : (L i).residual x = 0)
    (hj : j ∈ T) : (L j).foot x = x := by
  have g := tied_sq_iff.mp h i hi j hj
  have b : (L j).residual x = 0 := by
    simpa [Site.sqDist,e] using g.symm
  exact (sub_eq_zero.mp b).symm

theorem Triple.positive (g : Triple L U x) (h : x ∈ ties L T)
    (sub : U ⊆ T) (hi : i ∈ T) : (L i).residual x ≠ 0 := by
  obtain ⟨o⟩ := order_exists g.card
  intro e
  exact g.diff _ o.left _ o.mid o.ij ((same_zero h hi e (sub o.left)).trans
    (same_zero h hi e (sub o.mid)).symm)

theorem Curve.fixed (c : Curve L U x) {w : α → R3} (h : ∀ i ∈ U, w i = 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), c.Y (travel L w t) 0 = x := by
  let f (t : ℝ) := (travel L w t,(0:ℝ))
  have g : Tendsto f (𝓝[>] 0) (𝓝 (L,0)) := (travel_near L w).prodMk_nhds tendsto_const_nhds
  have a : Tendsto (fun t => c.Y (travel L w t) 0) (𝓝[>] 0) (𝓝 x) := by
    have d := c.right.self_of_nhds.2.2.tendsto.comp g
    rw [c.start] at d
    exact d
  filter_upwards [g.eventually c.right,a.eventually c.left] with t m e
  have u : c.Y (travel L w t) 0 ∈ ties L U := by
    intro i hi j hj
    have z := m.1 i hi j hj
    change (travel L w t i).score _ = (travel L w t j).score _ at z
    rwa [travel_fixed L (h i hi),travel_fixed L (h j hj)] at z
  exact ((e u).symm.trans (congrArg (c.Y L) m.2.1)).trans c.start

theorem Curve.other (c : Curve L U x) (hh : ¬ Continues L T x) (m : U ⊆ T)
    (q : Triple L U x) (hj : j ∈ U) (p : 0 < r) :
    ∃ t ∈ Set.Icc (-r) r, ∃ i ∈ T, i ∉ U ∧ diff L i j (c.Y L t) ≠ 0 := by
  by_contra! h
  refine hh ⟨U,m,q,c.cover ?_⟩
  filter_upwards [Icc_mem_nhds (neg_neg_of_pos p) p,c.local_data] with t ht g
  have f (i) (hi : i ∈ T) : (L i).sqDist (c.Y L t) = (L j).sqDist (c.Y L t) := by
    by_cases b : i ∈ U
    · exact tied_sq_iff.mp g.1 i b j hj
    · exact sub_eq_zero.mp (h t ht i hi b)
  exact tied_sq_iff.mpr fun a ha b hb => (f a ha).trans (f b hb).symm

def Cross (L : α → Site R3) (T U : Finset α) (W : Set R3) (i : α) (a : Fin 7) :=
  ∀ w : α → R3, (∀ j ∈ U, w j = 0) → w i = drive a →
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ B in 𝓝 (travel L w t),
      ∃ y ∈ W, y ∈ ties B (insert i U) ∧ Outside B T y

theorem crossing [Fintype α] {W : Set R3} (e : Exact L T x) (hh : ¬ Continues L T x)
    (m : U ⊆ T) (q : Triple L U x) (hW : W ∈ 𝓝 x) :
    ∃ i ∈ T, i ∉ U ∧ ∃ a : Fin 7, a ≠ 0 ∧ Cross L T U W i a := by
  obtain ⟨c⟩ := q.curve
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < U.card by rw [q.card]; decide)
  obtain ⟨r,p,g⟩ := c.near (P:=fun B y => y ∈ W ∧ Outside B T y)
    (((continuousAt_snd (p:=(L,x))).eventually (eventually_mem_set.mpr hW)).and (outside_joint e))
  have z : (0:ℝ) ∈ Set.Icc (-r) r := ⟨(neg_neg_of_pos p).le,p.le⟩
  obtain ⟨s,hs,i,hi,iu,k⟩ := c.other hh m q hj p
  let f (t : ℝ) (B : α → Site R3) := diff B i j (c.Y B t)
  obtain ⟨a,da,pos⟩ := drive_pos (q.positive e.tied m hi) k
  refine ⟨i,hi,iu,a,da,?_⟩
  intro w zero wi
  have gc : ∀ᶠ B in 𝓝 L, ∀ t ∈ Set.Icc (-r) r, ContinuousAt (f t) B := by
    filter_upwards [g] with B v t ht
    exact (diff_cont i j).continuousAt.comp (f:=fun A => (A,c.Y A t))
      (x:=B) (continuousAt_id.prodMk_nhds (v t ht).2.2.2)
  have f0 : diff L i j x = 0 := sub_eq_zero.mpr (tied_sq_iff.mp e.tied _ hi _ (m hj))
  have l := force_product (gc.self_of_nhds _ hs) f0 (zero _ hj) (by rw [wi]; exact pos)
  filter_upwards [c.fixed zero,l,(travel_near L w).eventually gc,
    (travel_near L w).eventually g.eventually_nhds] with t start sg cont near
  have neg : f 0 (travel L w t) * f s (travel L w t) < 0 := by
    unfold f
    rw [start]
    exact sg
  filter_upwards [near,((cont 0 z).mul (cont s hs)).tendsto.eventually_lt_const neg] with B v b
  have C : ContinuousOn (fun u => f u B) (Set.Icc (-r) r) := by
    intro u hu
    exact ((diff_cont i j).continuousAt.comp (f:=fun t => (B,c.Y B t))
      (x:=u) (continuousAt_const.prodMk_nhds (v u hu).2.2.1)).continuousWithinAt
  obtain ⟨u,hu,zer⟩ := product_zero z hs C b
  have h := v u hu
  exact ⟨_,h.2.1.1,diff_insert h.1 hj zer,h.2.1.2⟩

end Voronoi.Arbitrary
