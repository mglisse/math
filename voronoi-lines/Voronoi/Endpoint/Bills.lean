import Voronoi.Endpoint.Links

/-!
# At a fixed tag only boundedly many transitions use any one original partner
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι] {f : Fork g A → Fork g A}

def Assign (F : Plot (Fork g A)) (P : α → Finset ι) (m : ℕ)
    (f : Fork g A → Fork g A) :=
  ∀ u ∈ F.flags (grade P) m, F.Link (grade P) u (f u)

omit [Nonempty ι] [Fintype α] [Fintype ι] in
theorem assign (F : Plot (Fork g A)) (P : α → Finset ι) (m : ℕ) :
    ∃ f, Assign F P m f := by
  choose! f a using fun u (h : u ∈ F.flags (grade P) m) => (Plot.mem_flags.mp h).2.2.2
  exact ⟨f,a⟩

omit [Fintype α] [Fintype ι] in
theorem billed (q : g.Due A P) (h : Assign F P m f) :
    ((F.flags (grade P) m).image (pair P ∘ f)).card = (F.flags (grade P) m).card := by
  refine card_image_of_injOn ?_
  intro u mu v mv e
  exact link_inj q (Plot.mem_flags.mp mu).2.2.1 (Plot.mem_flags.mp mv).2.2.1
    (h _ mu) (h _ mv) e

omit [Fintype α] in
theorem bills (k : 1 ≤ K) (pack : Packing E (8*K+2) D) (cmp : Comparable p A K)
    (q : g.Due A P) (h : Assign F P m f)
    (sub : H ⊆ (F.flags (grade P) m).image (pair P ∘ f)) : Copies H (D*2) := by
  intro a c e
  let T := H.filter fun z => side a z = c ∧ labels z = e
  have data (z) (l : z ∈ T) : ∃ u ∈ F.flags (grade P) m,
      (f u).pair P = z ∧ (f u).name P a = c := by
    obtain ⟨i,o,_⟩ := mem_filter.mp l
    obtain ⟨u,b,r⟩ := mem_image.mp (sub i)
    exact ⟨u,b,r,(pair_side _ _ _).symm.trans ((congrArg (side a) r).trans o)⟩
  rcases T.eq_empty_or_nonempty with l|l
  · exact (card_eq_zero.mpr l).trans_le (Nat.zero_le _)
  obtain ⟨z,mz⟩ := l
  obtain ⟨u,b,_,x⟩ := data _ mz
  obtain ⟨t,o⟩ := crossing q (h u b) a
  have hit (z) (m : z ∈ T) : ∃ i ∈ A (labels z), g.track z t i := by
    obtain ⟨v,n,r,w⟩ := data _ m
    have d := own_pair q (f v)
    rw [r] at d
    exact ⟨_,d.1 ▸ (f v).chosen,g.tracks d.2 (o _ _ (h v n) (w.trans x.symm)).1⟩
  have one (z) (mz : z ∈ T) (w) (mw : w ∈ T)
      (l : labels z = labels w) (r : g.square z t = g.square w t) : z = w := by
    obtain ⟨v,v1,v2,v3⟩ := data _ mz
    obtain ⟨i,i1,i2,i3⟩ := data _ mw
    obtain ⟨d,y⟩ := o _ _ (h _ v1) (v3.trans x.symm)
    obtain ⟨d',y'⟩ := o _ _ (h _ i1) (i3.trans x.symm)
    have p := own_pair q (f v)
    have k := own_pair q (f i)
    rw [v2] at p
    rw [i2] at k
    have a : v = i := by
      apply no_overlap (Plot.mem_flags.mp v1).2.2.1 (Plot.mem_flags.mp i1).2.2.1
        (h v v1) (h i i1) d y d' y'
      rw [place,place,p.1,k.1,g.at_square (g.tracks p.2 d),g.at_square (g.tracks k.2 d'),l,r]
    exact v2.symm.trans ((congrArg (pair P ∘ f) a).trans i2)
  have cost := g.copies k pack cmp hit one a c e
  rw [filter_true_of_mem (fun z hz => (mem_filter.mp hz).2)] at cost
  exact cost

end Fork

end
end Voronoi.Endpoint
