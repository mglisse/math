import Voronoi.Exposure.Simultaneous
import Voronoi.Reach.Basic

/-!
# A uniform bound on the number of failed steps of any test
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Reach

variable {S : Sample R3 (some d)} {W T U V : Finset S.label} {i j k l : S.label}
variable {Y : Layout S} {h : S.Hit W i j}
variable {ι : Type} [Fintype ι] {band : ι → Finset S.label → Prop}

/-- Count ordered pairs for convenience. The bound is used only
on small tests of size independent of the total number of labels. -/
def loss (d s : ℕ) := s^2*checkPrice d s

theorem check_mono (d : ℕ) (u : a ≤ b) : checkPrice d a ≤ checkPrice d b :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left u _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) u))

/-- The same center cannot cost two steps on a fixed pair. -/
theorem one_pair (apart : ∀ ⦃t u W⦄, band t W → band u W → t = u)
    (i j : S.label) (Z : Finset R3) :
    Usually Z.card (fun t => ∀ W, band t W → S.Hit W i j → S.X W ∉ Z) := by
  let R (t : ι) (W) := band t W ∧ S.Hit W i j ∧ S.X W ∈ Z
  have g : ∀ t, ∃ W, (¬ ∀ W, band t W → S.Hit W i j → S.X W ∉ Z) → R t W := by
    intro t
    by_cases h : ∀ W, band t W → S.Hit W i j → S.X W ∉ Z
    · exact ⟨∅,fun q => (q h).elim⟩
    · have h' := h
      push Not at h'
      obtain ⟨W,a,b,c⟩ := h'
      exact ⟨W,fun _ => ⟨a,b,c⟩⟩
  choose f h using g
  unfold Usually
  generalize hp : (fun t => ∀ W, band t W → S.Hit W i j → S.X W ∉ Z) = P
  have h : ∀ t, ¬ P t → R t (f t) := by rw [← hp]; exact h
  apply Finset.card_le_card_of_injOn (fun t => S.X (f t))
  · exact fun t m => (h t (mem_filter.mp m).2).2.2
  · intro t mt u mu eq
    obtain ⟨s,a,_⟩ := h t (mem_filter.mp mt).2
    obtain ⟨r,b,_⟩ := h u (mem_filter.mp mu).2
    have q : Recorded d S.L S.M S.X S.color := S.s.checks
    have e := q.once _ a.mem _ b.mem eq _ a.left _ a.right a.ne b.left b.right
    exact apart (e ▸ s) r

def Clear (S : Sample R3 (some d)) (V : Finset S.label)
    (B : Finset S.label → Prop) : Prop :=
  ∀ W, B W → ∀ i j, S.Hit W i j → i ∈ V → j ∈ V →
    (∀ l ∈ V, S.color l = S.color i ∨ S.color l = S.color j) → Available S W i j V

theorem clear (apart : ∀ ⦃t u W⦄, band t W → band u W → t = u) (size : V.card ≤ n) :
    Usually (loss d n) (fun t => Clear S V (band t)) := by
  have h : Recorded d S.L S.M S.X S.color := S.s.checks
  obtain ⟨Z,cap,u⟩ := h.tests V
  have g : (V ×ˢ V).card ≤ n^2 := by rw [card_product,sq]; exact Nat.mul_le_mul size size
  have k := Usually.all (P:=fun a t => ∀ W, band t W → S.Hit W a.1 a.2 → S.X W ∉ Z)
    g (fun a _ => one_pair apart a.1 a.2 Z)
  refine le_trans (Usually.imp k (Q:=fun t => Clear S V (band t)) ?_)
    (Nat.mul_le_mul_left _ (cap.trans (check_mono _ size)))
  intro t keep W b i j hit a c roles
  have out := keep (i,j) (mem_product.mpr ⟨a,c⟩) W b hit
  exact ⟨hit,u W hit.mem out i hit.left j hit.right hit.ne a c roles⟩

theorem suborder {P : Fin b → Prop} (p : Usually n P) (enough : m+n ≤ b) :
    ∃ t : Fin m ↪o Fin b, ∀ i, P (t i) := by
  have q : m ≤ (univ.filter P).card := by
    have e := card_filter_add_card_filter_not (s:=univ) P
    rw [card_univ,Fintype.card_fin] at e
    unfold Usually at p
    omega
  obtain ⟨U,sub,eq⟩ := le_card_iff_exists_subset_card.mp q
  exact ⟨U.orderEmbOfFin eq,fun k =>
    (mem_filter.mp (sub (orderEmbOfFin_mem U eq k))).2⟩

end
end Voronoi.Exposure
