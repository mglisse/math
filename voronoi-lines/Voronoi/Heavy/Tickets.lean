import Voronoi.Heavy.Past

/-!
# Counting the paths on which an edge can still be new
-/

namespace Voronoi.Heavy

open Finset Timeline Repetition
open scoped Classical
noncomputable section

variable {α γ κ : Type} [Fintype α] [Fintype γ] [PartialOrder γ]
variable {v w s t : γ} {A : Finset γ} {x y : α} {e : α × α}
variable {E G : γ → Finset (α × α)} {V : γ → Finset α}
variable {U : Finset κ} {p : κ → α × α} {L : κ → Finset γ}
variable {b h D : ℕ}

/-- Each ticket covers one edge along a chain. A given edge may have
several tickets, and their chains need not be disjoint or comparable. -/
structure Cover (E : γ → Finset (α × α)) (U : Finset κ)
    (p : κ → α × α) (L : κ → Finset γ) : Prop where
  cover : ∀ v, ∀ e ∈ E v, ∃ t ∈ U, v ∈ L t ∧ p t = e
  hit : ∀ t ∈ U, ∀ v ∈ L t, p t ∈ E v
  chain : ∀ t ∈ U, ∀ v ∈ L t, ∀ w ∈ L t, v ≤ w ∨ w ≤ v

def spent (τ : Forest γ) (E : γ → Finset (α × α)) (b : ℕ) (e : α × α) (A : Finset γ) :=
  univ.filter fun s => ∃ v ∈ A, e ∈ rest E b v ∧ τ.top v = s

omit [Fintype α] in
theorem Cover.early (c : Cover E U p L) {i : κ} (m : i ∈ U)
    (a : v ∈ L i) (g : p i ∈ rest E b v) :
    depth v ∈ stale b ((L i).image depth) := by
  apply mem_filter.mpr
  refine ⟨mem_image_of_mem depth a,lt_of_le_of_lt (card_le_card ?_) (mem_filter.mp g).2⟩
  intro r mr
  obtain ⟨u,l,d,x⟩ := mem_bands.mp mr
  obtain ⟨w,z,rfl⟩ := mem_image.mp l
  have cmp : w ≤ v := (c.chain i m w z v a).resolve_right (fun k => d.not_ge (depth_mono k))
  exact mem_bands.mpr ⟨_,mem_past.mpr ⟨w,cmp,c.hit i m w z,rfl⟩,d,x⟩

omit [Fintype α] in
theorem Cover.spent_bound (c : Cover E U p L) (τ : Forest γ)
    (size : Fintype.card γ ≤ 2^h) (b : ℕ) {i : κ} (m : i ∈ U) :
    (spent τ E b (p i) (L i)).card ≤ (bits h + 1)^b := by
  let W := spent τ E b (p i) (L i)
  choose r a using fun s : W => (mem_filter.mp s.property).2
  have high : ∀ t ∈ (L i).image depth, t ≤ h := by
    intro t l
    obtain ⟨w,_,rfl⟩ := mem_image.mp l
    exact depth_high size w
  rw [← card_attach]
  refine le_trans (card_le_card_of_injOn (fun s => depth (r s)) ?_ ?_) (stale_size b high)
  · exact fun s _ => c.early m (a s).1 (a s).2.1
  intro s _ t _ g
  apply Subtype.ext
  rw [← (a s).2.2,← (a t).2.2]
  rcases c.chain i m _ (a s).1 _ (a t).1 with l|l
  · exact τ.same l g
  exact (τ.same l g.symm).symm

omit [Fintype α] in
theorem Cover.visits (c : Cover E U p L) (τ : Forest γ)
    (size : Fintype.card γ ≤ 2^h) (b : ℕ) :
    ∑ s, ((τ.path s).biUnion (rest E b)).card ≤ (bits h + 1)^b * U.card := by
  have sub (s : γ) : (τ.path s).biUnion (rest E b) ⊆
      (U.filter fun i => s ∈ spent τ E b (p i) (L i)).image p := by
    intro e g
    obtain ⟨v,a,r⟩ := mem_biUnion.mp g
    obtain ⟨i,m,l,rfl⟩ := c.cover _ _ (mem_filter.mp r).1
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨m,mem_filter.mpr
      ⟨mem_univ _,v,l,r,(mem_filter.mp a).2⟩⟩,rfl⟩
  refine le_trans (sum_le_sum fun s _ => (card_le_card (sub s)).trans card_image_le) ?_
  simp_rw [card_filter]
  rw [sum_comm]
  have z := sum_le_sum (s:=U) (fun i m => c.spent_bound τ size b (i:=i) m)
  rw [sum_const,smul_eq_mul,mul_comm U.card] at z
  exact le_trans (sum_le_sum fun i _ => by
    rw [← card_filter]; exact card_le_card fun _ h => (mem_filter.mp h).2) z

end
end Voronoi.Heavy
