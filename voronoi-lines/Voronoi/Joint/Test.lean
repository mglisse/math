import Voronoi.Joint.Annuli

/-!
# Testing a family through a matching of vertex copies
-/

namespace Voronoi.Joint

open Finset Timeline Endpoint Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t l k m n b C D L r h : ℕ}
variable {u : ι → ℕ} {i j w : ι}

open Exponent.Count
variable {A : γ × γ → Finset ι} {p : γ → ι → ℝ}
variable {z : Tag γ ι × Tag γ ι} {e : γ × γ} {H : Finset (Tag γ ι × Tag γ ι)}
variable {R : Annuli (b+1) 100}

namespace Family

variable {f : Family u α β} {d : α → Bool} {v : γ → α} {name : γ × γ → β}
variable {U : Finset (γ × γ)}

/-- Each row gives a matching. Thus at a fixed copy a row determines the
other endpoint, and the bound on copies of an edge still applies. -/
structure Matching (f : Family u α β) (U : Finset (γ × γ)) (v : γ → α)
    (name : γ × γ → β) : Prop where
  ports : ∀ e ∈ U, ∀ a, v (side a e) = side a (f.port (name e))
  apart : ∀ x y, (x,y) ∈ U → (y,x) ∉ U
  fixed : ∀ a, ∀ e ∈ U, ∀ w ∈ U, side a e = side a w → name e = name w → e = w

theorem Matching.copies [LinearOrder ι] (g : f.Matching U v name) (c : Copies H L)
    (sub : ∀ z ∈ H, labels z ∈ U) (a : Bool) (x : Tag γ ι) (r : β) :
    (H.filter fun z => side a z = x ∧ name (labels z) = r).card ≤ L := by
  let S := H.filter fun z => side a z = x ∧ name (labels z) = r
  rcases S.eq_empty_or_nonempty with h|⟨z,m⟩
  · exact (card_eq_zero.mpr h).trans_le (Nat.zero_le _)
  obtain ⟨hz,hx,hr⟩ := mem_filter.mp m
  refine le_trans (card_le_card ?_) (c a x (labels z))
  intro y my
  obtain ⟨hy,yx,yr⟩ := mem_filter.mp my
  refine mem_filter.mpr ⟨hy,yx,g.fixed a _ (sub y hy) _ (sub z hz) ?_ (yr.trans hr.symm)⟩
  have y0 := congrArg Prod.fst (yx.trans hx.symm)
  cases a <;> exact y0

variable [Fintype ι] [LinearOrder ι] [Fintype γ] [Nonempty ι]

theorem Matching.geometric (g : f.Matching U v name) (t : f.Test b L C)
    (m : Matches u (f.coord d ∘ v) A)
    (sub : ∀ e, (A e).Nonempty → e ∈ U)
    (used : ∀ e, ∀ i ∈ A e, f.row i = name e) :
    Geometric (f.coord d ∘ v) A L (b+1) C 100 := by
  intro H h R w
  have r (z) (hz : z ∈ H) : labels z ∈ U := by
    obtain ⟨i,im,_⟩ := (w z hz).1
    exact sub _ ⟨i,im⟩
  obtain ⟨x,mem,lt,near⟩ := probes m w
  apply t H (name ∘ labels) (v ∘ Prod.fst) ref x
  refine ⟨?_,?_,fun k e he => used _ _ (mem k e he),lt,?_⟩
  · intro e he a
    have q := g.ports _ (r e he) a
    cases a <;> exact q
  · intro a y r'
    convert g.copies h r a y r' using 4
  · intro k z hz a
    have q := near k z hz a
    have l : side a (labels z) = (side a z).1 := by cases a <;> rfl
    unfold lengthAt at q
    rw [l] at q
    exact (f.tree _).future _ le_rfl q

end Family

end
end Voronoi.Joint
