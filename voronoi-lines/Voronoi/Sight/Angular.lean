import Voronoi.Sight.Balls

/-!
# The two angular counts in succession
-/

namespace Voronoi.Sight

open Origins Revisits Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable {g : ι → ν} {u : ι → δ}
open Repetition
variable [Fintype α]
variable {X : Type} {V : ι → X}
variable [PseudoMetricSpace X] {y : ι → X} {ρ : ι → ℝ}
variable {x : ι → X} {A B T Y : ι → ℝ}

/-- Diameter times suffice in the exceptional case with three
distant contacts near the origin. Otherwise use the two tests
on the selected and the approximate normals. -/
def Tests (a : Trio ι α) (k : ι → κ) (f : ι → β) (h N : ℕ) (I : Finset ι) :=
  Stage a h N I ∨
    ∃ (X : Type) (_d : PseudoMetricSpace X) (y : ι → X) (ρ : ι → ℝ),
      SupplyTest I a k f y ρ h N ∧
      ∀ V : ι → X, (∀ i ∈ I, dist (V i) (y i) ≤ 2*ρ i) → Select I N (Lookup a f V h N)

def expense (N : ℕ) := firstCost N + cap N*(fee N*N)

theorem expense_small {u : ℕ → ℕ} (a : Small u) : Small (fun h => expense (u h)) :=
  (first_small a).add ((cap_small a).mul ((fee_small a).mul a))

theorem Tests.count (z : Tests a k f h N I) (p : ι → γ)
    (ok : a.Valid I) (sz : I.card ≤ 2^h) (single : a.Local I f N) :
    I.card ≤ price I a k p * expense N := by
  rcases z with z|⟨E,metric,y,ρ,test,last⟩
  · exact (z.count ok sz).trans
      (Nat.mul_le_mul (width_le ..) (Nat.le_add_right ..))
  obtain ⟨V,l,b,t⟩ := supply p test ok sz
  have large : a.width I ≤ price I a k p * cap N :=
    (width_le ..).trans (by
      have g : 1 ≤ cap N := by unfold cap; omega
      simpa using Nat.mul_le_mul_left (price I a k p) g)
  exact (lookup (last V l) ok sz t b large single).trans
    ((le_of_eq (mul_assoc ..)).trans (Nat.mul_le_mul_left _ (Nat.le_add_left ..)))

/-- The order on the approximate normals is chosen after obtaining
the list, so its color classes can differ from the first ones. -/
def Groups (I : Finset ι) (a : Trio ι α) (k : ι → κ) (f : ι → β)
    (x : ι → X) (A B T : ι → ℝ) (h N : ℕ) :=
  ∀ J ⊆ I, Room J x A B T → Select J N (Tests a k f h N)

theorem Groups.sub (z : Groups I a k f x A B T h N) (j : J ⊆ I) :
    Groups J a k f x A B T h N := fun _ s => z _ (s.trans j)

theorem angular (p : ι → γ) (z : Groups I a k f x A B T h N)
    (ok : a.Valid I) (sz : I.card ≤ 2^h) (single : a.Local I f N) :
    Angular I a k p x A B T (expense N*N) := by
  intro J j u
  rw [← mul_assoc]
  apply (z J j u).pay
  intro V v _ y
  have s := v.trans j
  exact (y.count p (ok.sub s) ((card_le_card s).trans sz) (single.sub s)).trans
    (Nat.mul_le_mul_right _ (price_sub v ..))

end
end Voronoi.Sight
