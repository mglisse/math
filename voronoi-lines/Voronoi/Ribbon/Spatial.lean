import Voronoi.Ribbon.Stack

/-!
# A spatial order with radius groups at its leaves

The metric, width and inner ordering are parameters. Thus both the
stretched measurement and an enlarged ordinary diameter can use this step.
-/

namespace Voronoi.Ribbon

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {E : Type} [MetricSpace E] {T : R3 → E}
variable {w : Finset S.label → ℝ} {a b m : ℕ} {R : ℝ} {f g : ℕ → ℕ}

structure RadiusPlan (S : Sample R3 χ) (T : R3 → E) (w : Finset S.label → ℝ)
    (a b m : ℕ) (R : ℝ) (f g : ℕ → ℕ) : Prop where
  task : Tasks S T w (fun _ => True) (levels S.n) a f R
  leaf : ∀ I (u : I ⊆ S.M) (Z : R3), OneBand I w →
    (∀ i ∈ I, ∀ x ∈ i, dist (T (S.Q i x)) (T Z) ≤ 2*w i) →
    Cover (fun Y => Schedule Y b (g (levels S.n))) m (S.within I u)

theorem RadiusPlan.sub (p : RadiusPlan S T w a b m R f g) {I} (u : I ⊆ S.M) :
    RadiusPlan (S.within I u) T w a b m R f g :=
  ⟨p.task.sub u,fun _ e => p.leaf _ (e.trans u)⟩

theorem spatial_at {J : ℕ} (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (V : Motion χ) (pv : Agreement.Bound J (V.price V.need)) {Q : Sample R3 χ → Prop} (outer : Agreement.Bound J f) (inner : Agreement.Bound J g)
    (plan : ∀ (S : Sample R3 χ), Q S → ∃ T : R3 → E, ∃ w, RadiusPlan S T w a b m R f g) : Guard.Bound (χ:=χ) Q (Agreement.Bound J) := by
  let n := 2*(V.need+a)+1
  let K := 4000*max 1 R+1
  have gap : 4000*max 1 R < K := lt_add_one _
  have fee := OneBand.density ((Agreement.Bound.const (2^n)).mul (pv.add outer))
  obtain ⟨D,pck⟩ := Spatial.packing (E × ℝ) (8*K+2)
  obtain ⟨B,pack⟩ := Spatial.packing (E × ℝ) 4000
  obtain ⟨f₀,v,pay⟩ := count_cover m (costs_at (Orders.Space.need D n*(b+1)+1) _ (fee.add inner))
  have placed : Guard.Bound (χ:=χ) (fun S => ∃ T : R3 → E, ∃ w z u,
      RadiusPlan S T w a b m R f g ∧ Places S T w z u) (Agreement.Bound J) := by
    refine ⟨f₀,v,?_⟩
    rintro S ⟨T,w,z,u,p,h⟩
    letI : DecidableEq (E × ℝ) := Classical.typeDecidableEq _
    let y := reprPt T w z u
    obtain ⟨r,inj,lim⟩ := Orders.spatial S.rank_size (by unfold K; positivity : 0 < K) pck
      (b:=n) (w:=y) (M:=S.M)
      (fun _ l A => h.tally l p.task gap V (Nat.lt_succ_self _) A)
    apply pay S
    suffices c : ∀ k ∈ S.M.image (r ∘ y),
        Cover (fun Y => Schedule Y b (g (levels S.n))) m (group S (r ∘ y) k) by
      obtain ⟨e,h,w⟩ := stack (S:=S) lim c
      exact ⟨e,h,fun I s ne u => w I s ne u⟩
    intro k hk
    let Y := group S (r ∘ y) k
    obtain ⟨i,hi,eq⟩ := mem_image.mp hk
    have sub : Y.M ⊆ S.M := filter_subset _ _
    have sub₀ : Y.M ⊆ (S.piece y i).M := by
      intro j m
      obtain ⟨l,e⟩ := mem_filter.mp m
      exact mem_fiber.mpr ⟨l,inj (mem_image_of_mem _ l) (mem_image_of_mem _ hi) (e.trans eq.symm)⟩
    obtain ⟨⟨d,pos,t⟩,reach⟩ := h.leaf hi
    exact p.leaf _ sub (z (u i)) ⟨d,pos,fun _ m => t _ (sub₀ m)⟩ (fun _ m => reach _ (sub₀ m))
  refine placed.partition (B*2+1) ?_
  intro S s
  obtain ⟨T,w,p⟩ := plan S s
  obtain ⟨u,h⟩ := S.choose_role 0
  let x := fun i => S.Q i (u i)
  obtain ⟨r,d,l,z⟩ := (spacing p.task.toGauge x).group pack
  refine ⟨ℕ,d,?_,?_⟩
  · have sub : S.M.image d ⊆ range (B*2+1) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (l i hi)
    convert (card_le_card sub).trans_eq (card_range _) using 1
    congr 2
    exact Subsingleton.elim _ _
  intro i _
  have sub : (S.piece d i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  exact ⟨T,w,x,r,p.sub sub,p.task.toGauge.sub sub,z.restrict i,fun j hj => ⟨_,(h j (sub hj)).1,rfl⟩⟩

theorem spatial_radius (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    (V : Motion χ) {Q : Sample R3 χ → Prop} (outer : Slow f) (inner : Slow g)
    (plan : ∀ (S : Sample R3 χ), Q S → ∃ T : R3 → E, ∃ w, RadiusPlan S T w a b m R f g) : Guard.Bound (χ:=χ) Q := by
  exact (spatial_at E V (V.slow _).iterated outer.iterated inner.iterated plan).classical_rate

end
end Voronoi.Ribbon
