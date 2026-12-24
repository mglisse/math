import Voronoi.Registers.Plan
import Voronoi.Ribbon.Stack

/-!
# Using names in the outer order only
-/

namespace Voronoi.Registers

open Finset Exponent Exponent.Count Nearest Budget Orders Timeline Endpoint ContactOrder
open scoped Classical
noncomputable section

variable {α β ι : Type} {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {z : S.label → S.label → β} {t : Finset S.label → S.label → β}
variable {L C D h b m n q k d : ℕ} {R K : ℝ} {a : Bool} {I : Finset (Finset S.label)}
variable {r : Finset S.label → ℕ} {w : ℕ → Finset S.label → ℕ} {f : ℕ → ℕ}

def Schedule (S : Sample R3 χ) (m C : ℕ) :=
  ∃ (p : Banded.Plan S) (β : Type) (z : S.label → S.label → β)
    (t : Finset S.label → S.label → β), Coherent S z t ∧ Repeats S z p.group m C

theorem costs (m : ℕ) (f : ℕ → ℕ) (s : Short.Slow f) :
    Guard.Bound (χ:=χ) (fun S => Schedule S m (f (levels S.n))) := by
  obtain ⟨l,h,u⟩ := compose χ m (Repetition.Small.costs s)
  refine ⟨l,h,?_⟩
  rintro S ⟨p,β,z,t,a,b⟩
  exact u p a b

theorem join (ok : Coherent S z t) (outer : Repeats S z r m C)
    (inner : ∀ l ∈ S.M.image r, Ribbon.Schedule (Ribbon.group S r l) n d) :
    Schedule S (m*(n+1)+1) (C+d) := by
  unfold Ribbon.Schedule at inner
  choose! w a b using inner
  obtain ⟨p,rp⟩ := Ribbon.plan (Ribbon.together_band a)
  refine ⟨p,β,z,t,ok,?_⟩
  rw [rp]
  intro E many
  rcases Ribbon.alternative (S:=S) (r:=r) (w:=w) (m:=m) (n:=n) many with u|⟨k,hk,u⟩
  · exact (outer E u).grow (Nat.le_add_right _ _)
  exact (from_cheap (b k hk E (subset_univ _) u) z).grow (Nat.le_add_left _ _)

theorem stack (ok : Coherent S z t) (outer : Repeats S z r m C)
    (inner : ∀ l ∈ S.M.image r,
      Ribbon.Cover (fun T => Ribbon.Schedule T n d) k (Ribbon.group S r l)) :
    Ribbon.Cover (fun T => Schedule T (m*(n+1)+1) (C+d)) k S :=
  Ribbon.gather (r:=r) (fun _ s => join (ok.sub s) (outer.sub s)) inner

/-- The spatial traversal can be used without choosing weights on the
names. At this stage just count the names incident to the tested pairs. -/
theorem spatial {U : Type} [MetricSpace U] {v : Finset S.label → U}
    (p : 0 < K) (pack : Spatial.Packing U (8*K+2) D)
    (tally : ∀ i ∈ S.M, ∀ a : Annuli b K, ∀ E : Finset (S.label × S.label),
      (∀ e ∈ E, a.record (occurrences S.M) v i e.1 e.2) → Rate z E L) :
    ∃ r : U → ℕ, Set.InjOn r (↑(S.M.image v) : Set U) ∧
      Repeats S z (r ∘ v) (Space.need D b) L := by
  obtain ⟨r,d,h⟩ := traversal S.M v b p pack
  refine ⟨r,d,?_⟩
  intro E m
  rcases E.eq_empty_or_nonempty with rfl|ne
  · exact Rate.empty _ _
  obtain ⟨j,hj,a,c⟩ := h E m ne
  exact tally j hj a E c

end
end Voronoi.Registers
