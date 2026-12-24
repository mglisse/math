import Voronoi.Offers.Count
import Voronoi.Departure.Price

/-!
# Perturb each original line just once for all its candidate points
-/

namespace Voronoi.Offers

open Finset Exponent Departure Axial Farthest
open scoped Classical
noncomputable section

variable {ι κ : Type} {V : Finset ι} {p : ι → κ} {Z : ι → R3} {r : ι → ℕ}
variable {a b d i j : ι} {x y z : κ} {L : κ → Site R3} {T : κ → R3}
variable {w : κ → κ → ι} {N Q X : R3} {ε δ ρ : ℝ} {C : Departure.Gauge}
variable {n m q : ℕ} {l u : Fin n → ℝ} {G F : κ → κ → Prop}
variable {E : Finset (κ × κ)}
open Height

open Filter Nearest
open scoped Topology

theorem Offered.persist (o : Offered V p Z L N x y (ε/2) l u)
    (d : Arbitrary.Distinct L) (ne : x ≠ y) (pos : 0 < ε) :
    ∀ᶠ S in 𝓝 L, Offered V p (projected (S ∘ p) Z) S N x y ε l u := by
  obtain ⟨T,cert,obs⟩ := o
  have keep : ∀ᶠ S in 𝓝 L, ∀ k, Across (V.image p) S (projected S T) N x y ε (l k) (u k) :=
    eventually_all.mpr fun k => (obs k).perturb d ne pos
  apply keep.mono
  intro S keep
  refine ⟨projected S T,?_,keep⟩
  intro z a
  obtain ⟨i,m,e,t⟩ := cert _ a
  refine ⟨i,m,e,?_⟩
  rw [projected,projected,Function.comp_apply,e,t]

theorem arbitrary [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (A : Departure.Net C) {l u : Fin A.steps → ℝ}
    (unit : ‖N‖ = 1) (pos : ∀ k, 0 < l k) (valid : ∀ k, l k ≤ u k)
    (gap : ∀ ⦃k j⦄, k < j → C.K*u k ≤ l j)
    (d : Arbitrary.Distinct L) (size : V.card ≤ m) (diff : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, Offered V p Z L N e.1 e.2 (C.ε/4) l u) :
    E.card ≤ 2*A.cost m * V.card := by
  rw [show C.ε/4 = C.ε/2/2 by ring] at obs
  have keep : ∀ᶠ S in 𝓝 L, ∀ e ∈ E,
      Offered V p (projected (S ∘ p) Z) S N e.1 e.2 (C.ε/2) l u :=
    E.eventually_all.mpr fun e h => (obs e h).persist d (diff e h) (half_pos C.pos)
  obtain ⟨S,h,g⟩ := mem_closure_iff_nhds.mp (generic_dense L) _ keep
  have sk := (show Generic S from g).skew
  have ang : Axes V p S := by
    intro i j _ _ ne
    have self (a : κ) : (S a).Same (S a) := ⟨rfl,.inl rfl⟩
    exact ⟨sk.different ne (self i) (self j),sk.different ne (self i) (self j).reverse⟩
  exact count A unit pos valid gap ang (fun _ _ => Arbitrary.foot_self _ _)
    (fun _ _ _ _ ne => sk.disjoint _ _ ne _ _) size diff h

end
end Voronoi.Offers
