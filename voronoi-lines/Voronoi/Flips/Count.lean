import Voronoi.Flips.Branch
import Voronoi.Flips.Repeat
import Voronoi.Breadth.Count

/-!
# Count all the event quartets using a single transverse family
-/

namespace Voronoi.Flips

open Moving Kinetic Exponent Exponent.Nearest Arbitrary Cubics Set Filter
open scoped Classical Topology RealInnerProductSpace
noncomputable section

variable {α β τ : Type} {m n r : ℕ} {a b c d t u v w x y z R ε δ : ℝ}
variable {i j k l h : α} {A B C D o p q : Plane} {X Y V : R3}
variable {U : α → ℝ → Plane} {M : α → Poles.Motion}
variable {η : α → ℝ} {S : Finset α} {U₁ U₂ : Poles.Motion}

variable {P : ℝ × Plane}

theorem Marked.diameter (h : Marked M P S) :
    ∃ i ∈ S, ∃ j ∈ S, 0 < dist (atTime M j P.1) (atTime M i P.1) ∧
      ∀ a ∈ S, ∀ b ∈ S, dist (atTime M a P.1) (atTime M b P.1) ≤
        dist (atTime M j P.1) (atTime M i P.1) := by
  obtain ⟨x,hx,y,hy,d⟩ := Finset.one_lt_card.mp (show 1 < S.card by rw [h.size]; decide)
  let f (z : α × α) := dist (atTime M z.1 P.1) (atTime M z.2 P.1)
  obtain ⟨⟨j,i⟩,q,r⟩ := Finset.exists_max_image (S ×ˢ S) f
    ⟨(x,y),Finset.mem_product.mpr ⟨hx,hy⟩⟩
  obtain ⟨m,n⟩ := Finset.mem_product.mp q
  exact ⟨i,n,j,m,(dist_pos.mpr (h.distinct hx hy d)).trans_le
    (r (x,y) (Finset.mem_product.mpr ⟨hx,hy⟩)),
    fun a ha b hb => r (a,b) (Finset.mem_product.mpr ⟨ha,hb⟩)⟩

variable [Fintype α]

theorem Marked.eligible (h : Marked M P S) (η : α → ℝ) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Breadth.Eligible (sites M η δ) (1/2) 2 S := by
  obtain ⟨G,g,c,u⟩ := h.continueAt η
  obtain ⟨i,a,j,b,v,r⟩ := h.diameter
  have E := S.eventually_all.mpr fun k hk =>
    S.eventually_all.mpr fun l hl => wide η c g v (r k hk l hl)
  filter_upwards [u,E.filter_mono nhdsWithin_le_nhds] with δ e f
  exact ⟨h.size,_,e,i,a,j,b,f⟩

theorem simultaneous [DecidableEq α] {T : Finset (ℝ × Plane)} (f : ↥T → Finset α)
    (w : ∀ x : T, Marked M x.val (f x)) :
    ∃ L : α → Site R3, Skew L ∧ ∀ S ∈ Finset.univ.image f, Breadth.Eligible L (1/2) 2 S := by
  let η (i : α) : ℝ := ((Fintype.equivFin α i).val:ℝ)
  have e : Function.Injective η := by
    intro i j h
    apply (Fintype.equivFin α).injective
    apply Fin.ext
    unfold η at h
    exact Nat.cast_injective (R:=ℝ) h
  obtain ⟨δ,p,v⟩ := ((skew M e).and (eventually_all.mpr fun x => (w x).eligible η)).exists
  refine ⟨_,p,?_⟩
  intro S h
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp h
  exact v x

end
end Voronoi.Flips
