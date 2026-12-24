import Voronoi.Depot.Remove

/-!
# The initial short list can be used inside the coarse cell
-/

namespace Voronoi.Depot

open Finset Timeline Tickets Branches Lanes
open scoped Classical
noncomputable section

variable {α β γ δ ι κ τ ν : Type}
variable {I J : Finset ι} {i j u v : ι}
variable {p q r s : ι → γ} {e : ι → α × α} {k : ι → κ}
variable {f : ι → β} {w w' : γ → τ} {a : Trio ι α}
variable {b n D K L h m F N : ℕ}

variable [PartialOrder γ] [LinearOrder τ]
variable {z : Ends I (w ∘ p) e k n D} {t : ι → γ}
variable {a₀ : Bool → ι → γ} {P : ι → Prop}
variable {d : ι → γ} {start : File I q d a.short w w' K N}

/-- A start above the coarse node is readable at any of the
other two initial records. Otherwise it is itself in the segment. -/
theorem first_offer (tree : Tree γ F) (ord : Walks w w')
    (g : File I q d e w w' K N) (hi : ∀ i ∈ I, p i ≤ q i) (lo : ∀ i ∈ I, q i ≤ d i) :
    Supply I e p d (fun i => ¬ p i ≤ g.cell i) (2*K) (N+N) := by
  apply give _ g.both g.size g.bound
  intro i m
  have serve (h : ¬ p i ≤ g.cell i) :
      Send g.both (g.cell i) (p i) (d i) (e i) := by
    have head := (tree.chain (g.last lo m) ((hi i m).trans (lo i m))).resolve_right h
    exact ⟨head,(g.high ord m (fun u => h ((hi _ m).trans u))).2⟩
  refine ⟨g.cell i,mem_image_of_mem (fun j => (e j,g.cell j)) m,?_,serve⟩
  exact (em (p i ≤ g.cell i)).elim (fun h => .inl ⟨h,g.last lo m⟩) (fun h => .inr (serve h))

theorem start_inside (tree : Tree γ F) (ord : Walks w w')
    (valid : a.Valid I) (start : File I q d a.short w w' K N)
    (hi : ∀ i ∈ I, p i ≤ q i) (lo : ∀ i ∈ I, q i ≤ d i)
    (cost : ∀ c, units I (a.long c) (a₀ c) ≤ K)
    (listed : ∀ c, ∀ i ∈ I, p i ≤ a₀ c i)
    (inside : ∀ c, ∀ i ∈ I, a₀ c i ≤ d i) :
    ∃ J ⊆ I, I.card ≤ K*(4*(3*(N+N))) + J.card ∧
      ∀ i ∈ J, p i ≤ start.cell i := by
  have f (c) := (stored (u₀:=a₀ c) (fun i m => ⟨listed c _ m,inside c _ m⟩)
    (a.long c)).mono Subset.rfl (A:=fun _ => False) (fun _ _ => id) (cost c) le_rfl
  obtain ⟨J,s,c,h⟩ := thin valid (fun _ _ => fun _ _ u v => tree.chain u v)
    (fun i m => (hi _ m).trans (lo _ m)) (first_offer tree ord start hi lo)
      (f false) (f true)
  exact ⟨J,s,c.trans_eq (by ring),fun _ m => not_not.mp (h _ m).1⟩

/-- Combine the short list just constructed on J with the high starts
on its complement. The wide path need only be served once. -/
theorem complete (low : Supply J e t q P n D)
    (nl : units I e r ≤ K)
    (outside : ∀ i ∈ I, i ∉ J → t i ≤ r i ∧ r i ≤ q i) :
    Supply I e t q (fun _ => False) (n+K) (D+0) := by
  have u := stored (I:=I \ J) (p:=t) (q:=q) (u₀:=r)
    (fun i m => outside i (mem_sdiff.mp m).1 (mem_sdiff.mp m).2) e
  obtain ⟨A,x,l,a⟩ := low
  obtain ⟨B,y,r,b⟩ := u
  obtain ⟨R,g,h,f,d⟩ := merge l r
  refine ⟨R,d.trans (Nat.add_le_add x (y.trans ((units_sub sdiff_subset _ _).trans nl))),f,?_⟩
  intro i m
  refine ⟨?_,False.elim⟩
  by_cases z : i ∈ J
  · exact g.access (a _ z).1
  exact h.access (b _ (mem_sdiff.mpr ⟨m,z⟩)).1

end
end Voronoi.Depot
