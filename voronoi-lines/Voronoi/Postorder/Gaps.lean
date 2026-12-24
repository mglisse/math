import Voronoi.Postorder.Grid

/-!
# From separated distances to tokens in the position tree
-/

namespace Voronoi.Postorder

open Finset Timeline
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {V : Finset α} {T : Finset ι} {U : Finset ℕ}
variable {r : α → ℕ} {S : α → Finset ι} {z : ι → ℕ}
variable {x y : α} {i j k l t : ι} {a b d m n h u v : ℕ}
variable {F : Finset (Finset α)} {p : α → ℕ} {A B C D : Finset α}
variable {M : α → Finset (Finset α)}
variable {β : Type} [MetricSpace β] {Z : α → β} {E : Finset (α × α)}
variable {c d f g : α} {q : α → α → ℝ}
variable {G : α → α → Prop} {W : α → α → Finset α}

/-- The two conditions needed from a graph of returns. Distances are
between the assigned points of the vertices, even when their observations
use different angular intervals. -/
structure Gaps (G : α → α → Prop) (Z : α → β) (r : α → ℕ) : Prop where
  pos : ∀ ⦃c d⦄, G c d → 0 < dist (Z c) (Z d)
  gap : ∀ ⦃c d f⦄, G c d → G c f → d ≠ f →
    dist (Z c) (Z d) ≤ dist (Z c) (Z f) → 512 * dist (Z c) (Z d) < dist (Z c) (Z f)
  stop : ∀ ⦃c d f x y g⦄, G c d → G c f → G x y → G x g →
    c ≠ x → r c ≤ r x → dist (Z c) (Z d) < dist (Z c) (Z f) →
    dist (Z x) (Z y) < dist (Z x) (Z g) → dist (Z c) (Z x) ≤ 512 * dist (Z c) (Z d) →
    dist (Z c) (Z f) ≤ 512 * dist (Z x) (Z y) → False

/-- All but the longest outgoing edge at each vertex supply a token. -/
def live (V : Finset α) (G : α → α → Prop) (Z : α → β) (c : α) : Finset α :=
  V.filter fun d => G c d ∧ ∃ f ∈ V, G c f ∧ dist (Z c) (Z d) < dist (Z c) (Z f)

def marks (V : Finset α) (G : α → α → Prop) (Z : α → β) (W : α → α → Finset α)
    (c : α) := (live V G Z c).image (W c)

def Fits (V : Finset α) (G : α → α → Prop) (Z : α → β) (F : Finset (Finset α))
    (W : α → α → Finset α) : Prop :=
  ∀ ⦃c d⦄, c ∈ V → d ∈ V → G c d → W c d ∈ F ∧ c ∈ W c d ∧ d ∈ W c d ∧
    ∀ x ∈ W c d, ∀ y ∈ W c d, dist (Z x) (Z y) ≤ 512 * dist (Z c) (Z d)

theorem Fits.small (h : Fits V G Z F W) (a : c ∈ V)
    (b : d ∈ live V G Z c) : W c d ∈ F ∧ c ∈ W c d ∧ d ∈ W c d ∧
    ∀ x ∈ W c d, ∀ y ∈ W c d, dist (Z x) (Z y) ≤ 512 * dist (Z c) (Z d) :=
  h a (mem_filter.mp b).1 (mem_filter.mp b).2.1

theorem Fits.order (h : Fits V G Z F W) (u : Gaps G Z r) (a : c ∈ V)
    (b : d ∈ live V G Z c) (e : f ∈ live V G Z c) (inc : W c d ⊆ W c f)
    (ne : d ≠ f) : dist (Z c) (Z d) < dist (Z c) (Z f) := by
  by_contra! p
  have far := u.gap (mem_filter.mp e).2.1 (mem_filter.mp b).2.1 ne.symm p
  obtain ⟨_,mc,md,_⟩ := h.small a b
  exact far.not_ge ((h.small a e).2.2.2 c (inc mc) d (inc md))

theorem Fits.tokens (h : Fits V G Z F W) (u : Gaps G Z r) :
    Tokens V F r (marks V G Z W) := by
  constructor
  · intro c a A m
    obtain ⟨d,b,rfl⟩ := mem_image.mp m
    exact (h.small a b).1
  · intro c A a m
    obtain ⟨d,b,rfl⟩ := mem_image.mp m
    exact (h.small a b).2.1
  intro c x mc mx ne e A B C m n o inc mem sub
  obtain ⟨d,hd,rfl⟩ := mem_image.mp m
  obtain ⟨f,hf,rfl⟩ := mem_image.mp n
  obtain ⟨y,hy,rfl⟩ := mem_image.mp o
  obtain ⟨_,cx,_,s⟩ := h.small mc hd
  obtain ⟨_,cm,fm,_⟩ := h.small mc hf
  have k := h.order u mc hd hf inc.1 (fun eq => inc.ne (congrArg (W c) eq))
  obtain ⟨_,mxy,g,_,mg,l⟩ := mem_filter.mp hy
  exact u.stop (mem_filter.mp hd).2.1 (mem_filter.mp hf).2.1 mxy mg
    ne e k l (s c cx x mem) ((h.small mx hy).2.2.2 c (sub cm) f (sub fm))

theorem Fits.number (h : Fits V G Z F W) (u : Gaps G Z r) (a : c ∈ V) :
    (marks V G Z W c).card = (live V G Z c).card := by
  apply card_image_of_injOn
  intro d b f e k
  by_contra ne
  exact (h.order u a b e (show W c d = W c f from k).subset ne).not_ge
    (h.order u a e b (show W c f = W c d from k.symm).subset (Ne.symm ne)).le

end
end Voronoi.Postorder
