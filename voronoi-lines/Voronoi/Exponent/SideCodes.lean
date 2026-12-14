import Voronoi.Exponent.SideLeaf
import Voronoi.Exponent.LastBand

/-!
# A degree test on at most six edges
-/

namespace Voronoi.Exponent.NearFoot

open Set Finset Count Height Nearest Local
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {S : Sample E χ} {N X Y T O : E} {i j o : Finset S.label} {x y : S.label}
variable {α θ η κ ζ δ ρ ξ d t ω τ ε K : ℝ} {q n m l D : ℕ}
variable {u : Node S N} {G : TestGraph S q} {A : Annuli n κ}
variable {s : Scale E} {f g : Frame E}

namespace Batch

variable {code : E → Fin m}

theorem rays (a : Batch G u A d ρ ζ) (unit : ‖N‖ = 1) (seed : Frame E) (pn : 0 < n)
    (dir : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → code X = code Y → ‖X-Y‖ < ω/16)
    (c : Fin m) (tags : ∀ k e, code (u.ray (a.pick k e)) = c) :
    ∃ g : Frame E, g.N = N ∧ ∀ k e, ‖u.ray (a.pick k e)-g.T‖ ≤ ω/16 := by
  have norm (k e) : ‖u.ray (a.pick k e)‖ = 1 :=
    Node.ray_unit ((A.lo_pos _).trans_le (a.dist k e).1)
  let t : Fin n := ⟨0,pn⟩
  obtain ⟨g,axis,along,_⟩ := seed.with_axes unit (norm t a.base) (u.ray_flat unit _) 0
  refine ⟨g,axis,?_⟩
  intro k e
  rw [along]
  exact (dir _ _ (norm _ _).le (norm _ _).le ((tags k e).trans (tags t a.base).symm)).le

end Batch

/-- Only three edges at a large vertex and one extension of each
are needed. The extensions may use the same second large vertex. -/
theorem six_edges {W : S.label → S.label → Prop} {r h : Fin (S.k+2)} {v : ℕ}
    (roles : RoleGraph S W r h)
    (test : ∀ (G : TestGraph S q) (y : S.label),
      (∀ e, W (G.x e) (G.y e) ∧ u.cost (G.x e) ≤ ρ*u.cost y ∧
        u.cost y ≤ u.cost (G.y e)) →
      (∃ e, G.y e = y) →
      ∀ U : Finset S.label,
        (∀ x ∈ U, G.Has x y ∧ ∃ z, G.Has x z ∧ 10000000*u.cost y ≤ u.cost z) →
        U.card ≤ 2) :
    Sparse univ (Outgrown u ρ W) v 2 := by
  let L (y : S.label) := univ.filter (fun x => Outgrown u ρ W x y)
  have cap (y) : (L y).card ≤ 2 := by
    by_contra! h
    obtain ⟨U,sub,k⟩ := Finset.le_card_iff_exists_subset_card.mp h
    have ne : U.Nonempty := card_pos.mp (by omega)
    have full (x) (hx : x ∈ U) := (mem_filter.mp (sub hx)).2
    choose! f hit far using fun x hx => (full x hx).2.2
    let V := (U.image fun x => (x,y)) ∪ (U.image fun x => (x,f x))
    have valid : V.card ≤ 9*q+6 := by
      exact (Finset.card_union_le ..).trans ((Nat.add_le_add card_image_le card_image_le).trans
        (show U.card + U.card ≤ 9*q+6 by omega))
    let F (i j : S.label) := W i j ∧ u.cost i ≤ ρ*u.cost y ∧ u.cost y ≤ u.cost j
    have seen (x) (hx : x ∈ U) : (x,y) ∈ V :=
      mem_union_left _ (mem_image_of_mem (fun z => (z,y)) hx)
    have ok : ∀ e ∈ V, F e.1 e.2 := by
      intro e he
      rcases mem_union.mp he with a|a
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
        exact ⟨(full x hx).1,(full x hx).2.1,le_rfl⟩
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
        exact ⟨hit x hx,(full x hx).2.1,show u.cost y ≤ u.cost (f x) by
          linarith only [far x hx,u.cost_pos y]⟩
    obtain ⟨x,hx⟩ := ne
    obtain ⟨G,w,b⟩ := TestGraph.make (F:=F) (roles.sub fun _ _ g => g.1) V
      ⟨_,seen x hx⟩ valid ok
    obtain ⟨e,_,at_y⟩ := b _ (seen x hx)
    have bad : U.card ≤ 2 := by
      refine test G y w ⟨e,at_y⟩ U ?_
      intro a ha
      exact ⟨b _ (seen a ha),f a,b (a,f a) (mem_union_right _
        (mem_image_of_mem (fun z => (z,f z)) ha)),far a ha⟩
    omega
  have rev : Sparse univ (fun y x => Outgrown u ρ W x y) v 2 := by
    refine Sparse.one_end (side:=fun i => S.color i = h) ?_ L cap id ?_
    · intro y x g
      obtain ⟨a,b⟩ := roles.color g.1
      exact ⟨b,fun z => roles.diff (a.symm.trans z)⟩
    · exact fun _ x g => ⟨x,mem_filter.mpr ⟨mem_univ _,g⟩,rfl⟩
  exact rev.symm

end Voronoi.Exponent.NearFoot
