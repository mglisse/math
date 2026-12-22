import Voronoi.Endpoint.Tags

/-!
# Counting the chains of rank at least d
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Grid

variable [Fintype α] [Fintype ι] (g : Grid p) (P : α → Finset ι)
variable {U V Z : Finset (Tag α ι)} {v : Tag α ι}

def tags := univ.filter (g.Good P)

theorem mem_tags : v ∈ g.tags P ↔ g.Good P v := by rw [tags,mem_filter]; simp

theorem all_bins :
    (univ.filter fun t : Tag α ι => t.2 ∈ g.family P t.1).card ≤ 2 * weight P := by
  let Z := univ.biUnion fun x => (g.family P x).image (Prod.mk x)
  have s : (univ.filter fun t : Tag α ι => t.2 ∈ g.family P t.1) ⊆ Z :=
    fun t m => mem_biUnion.mpr ⟨t.1,mem_univ _,mem_image_of_mem _ (mem_filter.mp m).2⟩
  apply (card_le_card s).trans
  rw [weight,mul_sum]
  exact card_biUnion_le.trans (sum_le_sum fun x _ => card_image_le.trans (g.family_card P x))

theorem tags_card : (g.tags P).card ≤ 2*weight P :=
  (card_le_card (fun _ m => mem_filter.mpr
    ⟨mem_univ _,((g.mem_tags P).mp m).1⟩)).trans (g.all_bins P)

theorem layer (m : V ⊆ g.tags P) (r : ∀ v ∈ V, tier v.2 = t) :
    V.card * 2^t ≤ weight P := by
  let marks (v : Tag α ι) := v.2.image (Prod.mk v.1)
  have pair : (↑V : Set (Tag α ι)).PairwiseDisjoint marks := by
    intro v hv w hw d
    refine disjoint_left.mpr ?_
    intro z a b
    obtain ⟨i,l,rfl⟩ := mem_image.mp a
    obtain ⟨j,s,e⟩ := mem_image.mp b
    obtain ⟨e1,rfl⟩ := Prod.mk.inj e
    have av := (g.mem_tags P).mp (m hv)
    have aw := (g.mem_tags P).mp (m hw)
    apply d
    exact Prod.ext e1.symm (g.unique P av (e1 ▸ (show g.Last P w.1 w.2 from aw))
      ((r _ hv).trans (r _ hw).symm) ⟨_,mem_inter.mpr ⟨l,s⟩⟩)
  let T := univ.biUnion fun x => (P x).image (Prod.mk x)
  have sub : V.biUnion marks ⊆ T := by
    intro z a
    obtain ⟨v,hv,b⟩ := mem_biUnion.mp a
    obtain ⟨j,mj,rfl⟩ := mem_image.mp b
    exact mem_biUnion.mpr ⟨_,mem_univ v.1,
      mem_image_of_mem _ (g.family_sub P ((g.mem_tags P).mp (m hv)).1 mj)⟩
  refine le_trans ?_ ((card_le_card sub).trans
    (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le))))
  rw [card_biUnion pair,← smul_eq_mul,← sum_const]
  refine sum_le_sum ?_
  intro v h
  have p := ((g.family_iff P).mp ((g.mem_tags P).mp (m h)).1).1
  unfold marks
  rw [← r v h,card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)]
  exact Nat.pow_log_le_self _ (card_pos.mpr p).ne'

theorem high (m : V ⊆ g.tags P) (r : ∀ v ∈ V, t ≤ tier v.2) :
    V.card * 2^t ≤ 2*weight P := by
  induction V using Finset.strongInductionOn generalizing t with
  | _ V ih =>
    rcases V.eq_empty_or_nonempty with h|h
    · simp [h]
    obtain ⟨u,a,min⟩ := exists_min_image V (fun v => tier v.2) h
    let J := V.filter fun v => tier v.2 = tier u.2
    have s : J ⊆ V := filter_subset _ _
    have c := g.layer P (s.trans m) (t := tier u.2) (fun _ m => (mem_filter.mp m).2)
    have ne : V \ J ⊂ V := (ssubset_iff_of_subset sdiff_subset).mpr
      ⟨u,a,fun g => (mem_sdiff.mp g).2 (mem_filter.mpr ⟨a,rfl⟩)⟩
    have l : (V \ J).card * 2^(tier u.2 + 1) ≤ 2*weight P := ih _ ne (sdiff_subset.trans m) (by
      intro v mv
      obtain ⟨w,b⟩ := mem_sdiff.mp mv
      exact lt_of_le_of_ne (min v w) (fun e => b (mem_filter.mpr ⟨w,e.symm⟩)))
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2) (r u a))).trans ?_
    rw [← card_sdiff_add_card_eq_card s,add_mul]
    rw [pow_succ,← mul_assoc] at l
    omega

end Grid

end
end Voronoi.Endpoint
