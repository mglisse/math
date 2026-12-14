import Voronoi.Exposure.Graph
import Voronoi.Log.Blocks
import Voronoi.Log.Common

/-!
# Allowing perturbations and failed tests in disjoint outer blocks
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

open Count Log Log.Panel
variable {d q n b m D k : ℕ} {S : Sample R3 (some d)} {G : TestGraph S q}
variable {Y : Layout S} {safe : Safety S} {W V : Finset S.label} {i j : S.label}
variable {δ ξ K H M R : ℝ} {N X O P Q T : R3} {L U : Fin n → ℝ}

/-- Only use the sites of the moved test for the common orders.
All conditions on the input graph retain their original meaning. -/
theorem Good.panel {α : Type} (g : Good Y safe) {C : TestGraph S q → Prop}
    (p : Panel (fun B => ∃ G, C G ∧ g.move G = B) α k) : Panel C α k := by
  obtain ⟨P,Q,h⟩ := p
  exact ⟨P,Q,fun G c => h _ ⟨G,c,rfl⟩⟩

namespace Outer

structure Margin (L U : Fin n → ℝ) (δ : ℝ) : Prop where
  pos : 0 < δ
  apart : ∀ ⦃i j⦄, i < j → U i+δ < L j-δ

theorem margin (apart : ∀ ⦃i j⦄, i < j → U i < L j) : ∃ δ, Margin L U δ := by
  have g : ∀ᶠ δ in 𝓝 (0:ℝ), ∀ i j, i < j → U i+δ < L j-δ := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have a : Continuous (fun t => U i+t) := continuous_const.add continuous_id
      have b : Continuous (fun t => L j-t) := continuous_const.sub continuous_id
      have u := a.continuousAt (x:=0)
      have v := b.continuousAt (x:=0)
      filter_upwards [u.eventually_lt v (by simpa using apart h)] with t l _
      exact l
    · exact Eventually.of_forall fun _ f => (h f).elim
  have h : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨δ,p,u⟩ := (h.and (g.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨δ,p,fun _ _ => u _ _⟩

def row (f : Finset S.label → ℝ) (L U : Fin n → ℝ) (k : Fin n) (W : Finset S.label) :=
  f W ∈ Icc (L k) (U k)

/-- Enlarge the spans only for the input witnesses. Use the original
intervals for all subsequent calculations. -/
theorem Margin.blocks (a : Margin L U δ) (G : TestGraph S q) (f : Finset S.label → ℝ)
    {P : G.edge → ℝ → Prop} (cuts : FewCuts G.edges P m)
    (hits : ∀ k, Clear S (labels G) (row (S:=S) f L U k) → ∀ e,
      ∃ t ∈ Icc (L k-δ) (U k+δ), P e t)
    (V : Finset (Fin n)) (bad : ∀ k ∈ V, ¬ ∀ t ∈ Icc (L k) (U k), ∀ e ∈ G.edges, P e t) :
    V.card ≤ m+loss d (cap q) := by
  let Z := row (S:=S) f L U
  have disj : ∀ ⦃t u W⦄, Z t W → Z u W → t = u := by
    intro t u W h g
    apply le_antisymm
    · exact le_of_not_gt fun e => by linarith only [a.apart e,a.pos,g.2,h.1]
    · exact le_of_not_gt fun e => by linarith only [a.apart e,a.pos,h.2,g.1]
  let ok (t : Fin n) := Clear S (labels G) (Z t)
  have f : (V.filter fun t => ¬ ok t).card ≤ loss d (cap q) :=
    (Finset.card_le_card (filter_subset_filter (fun t => ¬ ok t) (subset_univ V))).trans (clear disj (labels_size G))
  rw [← card_filter_add_card_filter_not (s:=V) ok]
  refine Nat.add_le_add ?_ f
  by_contra! h
  have s : Spans (V.filter ok) (fun k => L k-δ) (fun k => U k+δ) m :=
    Spans.of_ordered h fun _ _ _ _ g => a.apart g
  obtain ⟨i,hi,u⟩ := s.interval (A:=L) (B:=U)
    (fun _ _ => Icc_subset_Icc (sub_le_self _ a.pos.le) (le_add_of_nonneg_right a.pos.le))
    cuts (fun k hk e _ => hits k (mem_filter.mp hk).2 e)
  exact bad i (mem_filter.mp hi).1 u

theorem near {f : Layout S → ℝ} {l u : ℝ} (p : 0 < δ)
    (c : ContinuousAt f (start S)) (a : f (start S) ∈ Icc l u) :
    ∀ᶠ Y in 𝓝 (start S), f Y ∈ Icc (l-δ) (u+δ) := by
  filter_upwards [c.eventually_const_lt ((sub_lt_self _ p).trans_le a.1),
    c.eventually_lt_const (a.2.trans_lt (lt_add_of_pos_right _ p))] with Y l u
  exact ⟨l.le,u.le⟩

end Outer

end
end Voronoi.Exposure
