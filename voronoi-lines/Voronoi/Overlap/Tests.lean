import Voronoi.Overlap.Fans

/-!
# Counting a family with fixed references at the vertices
-/

namespace Voronoi.Log.Cut.Overlap

open Finset Exponent Exponent.Count
open scoped Classical
noncomputable section

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}

variable {v w : α → β} {E F S T : Finset α} {i : ι} {U W : Finset ι}
variable {e f g a c : α} {z : α → ℝ} {M : ι → Measure β h}
variable {P : ι → α → α → Prop}
variable {D : Data α ι h}
variable {A B : β → Four α}

theorem probes (g : Good D v w E k) (s : F ⊆ E) (l : Spanned D E v F W A)
    (r : Spanned D E w F W B) : Probes (measure D A B) D.P v w F W (2^54*k) := by
  intro S sub small U uw big
  let T := S ∪ fans S v A ∪ fans S w B
  have st : S ⊆ T := Subset.trans subset_union_left subset_union_left
  have te : T ⊆ E :=
    union_subset (union_subset (sub.trans s) (l.sub sub)) (r.sub sub)
  have f : T.card ≤ 54 := by
    have d := card_union_le (S ∪ fans S v A) (fans S w B)
    have h := card_union_le S (fans S v A)
    have u := fans_card (S:=S) (v:=v) (A:=A)
    have t := fans_card (S:=S) (v:=w) (A:=B)
    unfold T
    omega
  obtain ⟨i,m,z,d⟩ := obtain_drawing g te f big
  have p : Drawing D w v T i z := ⟨d.lt,d.cut,d.right,d.left⟩
  refine ⟨i,m,T,z,⟨st,?_,l.braced sub st (Subset.trans subset_union_right subset_union_left)
    (uw m) d,r.braced sub st subset_union_right (uw m) p⟩,
    fun _ e _ f c => d.lt (st e) (st f) c⟩
  intro e me f mf eq
  by_contra ne
  by_cases a : D.P i e f
  · exact (d.lt (st me) (st mf) a).ne eq
  exact (d.lt (st mf) (st me) (D.tournament.flip _ ne a)).ne eq.symm

def layers (k : ℕ) := 36 * (36 * (13 * (2^54*k) + 1))

theorem enough (total : layers k ≤ b) (a : b ≤ 36*W.card) (c : W.card ≤ 36*U.card) :
    13*(2^54*k) < U.card := by
  unfold layers at total
  omega

theorem spanned_count [Fintype ι] (g : Good D v w E k) (s : SimplePair v w E)
    (sub : F ⊆ E) (l : Spanned D E v F W A) (r : Spanned D E w F W B)
    (size : 13*(2^54*k) < W.card) :
    Thin v w F (wordCost (Fintype.card ι) h) :=
  (probes g sub l r).count (restricted s sub) D.tournament size

end
end Voronoi.Log.Cut.Overlap
