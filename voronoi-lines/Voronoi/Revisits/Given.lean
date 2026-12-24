import Voronoi.Revisits.Free

/-!
# Naming an ancestor and a descendant together
-/

namespace Voronoi.Revisits

open Fine Depot Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}
variable {R : ι → ι → Prop} {G : ι → Prop} {d t : ι → γ}
variable [PartialOrder γ] [LinearOrder τ]

/-- The extra datum k is the band in the small H case and trivial
in the large H case. It can be retained when forming the groups. -/
def Given (I : Finset ι) (a : Trio ι α) (p t : ι → γ) (k : ι → κ) (K : ℕ) :=
  (∀ c, units I (a.long c) p ≤ K) ∧
  ∃ r s : ι → γ, (∀ i ∈ I, t i ≤ r i ∧ r i ≤ p i ∧ p i ≤ s i) ∧
    units I a.short (fun i => (r i,s i,k i)) ≤ K

theorem Given.sub (u : Given I a p t k K) (z : J ⊆ I) : Given J a p t k K := by
  obtain ⟨l,r,s,g,b⟩ := u
  exact ⟨fun c => (units_sub z _ _).trans (l c),r,s,fun _ m => g _ (z m),
    (units_sub z _ _).trans b⟩

theorem Given.mono (u : Given I a p t k K) (z : K ≤ L) : Given I a p t k L := by
  obtain ⟨l,r,s,g,b⟩ := u
  exact ⟨fun c => (l c).trans z,r,s,g,b.trans z⟩

/-- Choose any one record below the coarse node for each name.
Its position works for every visit with that name. -/
theorem descendant (low : ∀ i ∈ I, p i ≤ s i) (e : ι → α × α) :
    ∃ v : ι → γ, (∀ i ∈ I, p i ≤ v i) ∧ Knows I (key I e s p) v := by
  obtain ⟨r,h,u⟩ := Tickets.first I (key I e s p) (fun _ => (0 : ℕ))
  refine ⟨fun i => s (r i),?_,?_⟩
  · intro i m
    exact shared (i:=r i) (j:=i) (e:=e) low (u i m).1 (u i m).2.1
  intro i x j y eq
  exact congrArg s (h x y eq)

variable [Fintype γ]

/-- Joint names cost the sum of the two list sizes because both
component names have contiguous occurrences in preorder. -/
theorem both (tree : Tree γ F) (ord : Traversal w)
    (base : ∀ c, units I (a.long c) p ≤ K)
    (high : ∀ i ∈ I, t i ≤ r i) (top : ∀ i ∈ I, r i ≤ p i)
    (low : ∀ i ∈ I, p i ≤ s i) (price : units I a.short r ≤ L)
    (cost : units I a.short s ≤ K) : Given I a p t (fun _ => ()) (2*K+3*L) := by
  obtain ⟨r',near,move,size⟩ := adjust tree a.short top
  obtain ⟨v,good,kn⟩ := descendant low a.short
  refine ⟨fun c => (base c).trans (by omega),r',v,
    fun i m => ⟨(high _ m).trans (move _ m),near.1 _ m,good i m⟩,?_⟩
  have b := join_cost (runs tree ord low a.short) (count_runs ord I a.short r' p)
  refine (reduce ?_).trans (b.trans (Nat.add_le_add
    ((cheap tree low a.short).trans (Nat.mul_le_mul_left _ cost))
    ((count_cost ..).trans (Nat.mul_le_mul_left _ (size.trans price)))))
  intro i m j n eq z
  have er : r' i = r' j := Lanes.nearest (i:=i) (j:=j) (r:=r') (q:=p) (e:=a.short)
    ord near m n eq (congrArg Prod.snd z)
  have ev : v i = v j := kn m n (congrArg Prod.fst z)
  exact Prod.ext er (Prod.ext ev rfl)

end
end Voronoi.Revisits
