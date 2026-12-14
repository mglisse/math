import Voronoi.Germ
import Voronoi.Short.All
import Voronoi.Short.Diagrams

/-!
# Paying for recorded quartets with the same allowance as generic features
-/

namespace Voronoi.Exposure

open Finset Exponent Exponent.Nearest Set Filter
open scoped Classical Topology
noncomputable section

variable {α : Type} {L B : α → Site R3} {S T U V : Finset α}
variable {i j k l : α} {x y z p v w e : R3} {t r s : ℝ} {a b d m n G : ℕ}

open Exponent.Count Exponent.Budget Short Orders Germ

theorem data [Fintype α] {M : Finset (Finset α)} {X : Finset α → R3} {c : α → Fin 4}
    (h : Tested L M X c) : Nonempty (Colored L M 2 (some Germ.limit)) := by
  have one (W : Finset α) :
      ∃ r d, W ∈ M → Mark L W (X W) r d (some Germ.limit) := by
    by_cases m : W ∈ M
    · obtain ⟨r,d,t⟩ := Leads.mark (χ:=some Germ.limit) (h.weak W m) (h.sep W m)
        (by rw [h.size W m]; decide)
      exact ⟨r,d,fun _ => t⟩
    · exact ⟨0,0,fun a => (m a).elim⟩
  choose r d g using one
  refine ⟨X,r,d,c,h.size,g,h.colors,h.sep,h.once,?_⟩
  intro V
  obtain ⟨Z,m,u⟩ := h.tests V
  refine ⟨Z,m,?_⟩
  intro W w out i a j b ne p q colors
  obtain ⟨v,t,f⟩ := u W w out i a j b ne p q colors
  refine ⟨v,t,?_⟩
  intro k mk ki kj eq
  apply f k _ ki kj
  exact mem_inter.mpr ⟨mk,(exact_winners _ _ k).mpr fun l => (h.weak W w _ a l).trans_eq eq.symm⟩

theorem record_envelope (done : Feasible (χ:=some Germ.limit) a (fun _ _ => True)) :
    ∃ B : ℕ → ℕ, Slow B ∧ ∀ n k : ℕ, (∀ h ≤ levels n, B h ≤ k) →
      TestCost n (k*(levels n)^a) := by
  obtain ⟨H,f,slow,p,t⟩ := done
  refine ⟨_,(Slow.const H).mul slow.fee,?_⟩
  intro n k u α _ _ hn sm L distinct M X c w
  obtain ⟨r⟩ := data w
  let S : Sample R3 (some Germ.limit) := ⟨α,hn,L,distinct,2,by decide,le_rfl,M,r⟩
  let l := levels S.n
  have b := (t l S rfl trivial).count (p l) S.small S.s.size
  have le : l ≤ levels n :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.pow_le_pow_left sm 4))
  have sub : (support M).card ≤ (Fintype.card α)^2 :=
    (support_bound (M:=M) (fun W _ => subset_univ W)).trans_eq (by rw [card_univ])
  refine b.trans ?_
  calc
    _ ≤ (Fintype.card α)^2 * (H*l^a*fee (f l)) := Nat.mul_le_mul_right _ sub
    _ = H*fee (f l)*l^a*(Fintype.card α)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul (u l le) (Nat.pow_le_pow_left le a))

theorem record_cost (done : Feasible (χ:=some Germ.limit) a (fun _ _ => True)) :
    ∃ B : ℕ → ℕ, Rate.Expo B ∧ ∀ j, 1 ≤ j →
      ∀ n s : ℕ, 1 ≤ s → levels n ≤ s^j → TestCost n (B j*s*(levels n)^a) := by
  obtain ⟨f,h,cost⟩ := record_envelope done
  obtain ⟨B,A,g⟩ := h.family
  refine ⟨B,A,?_⟩
  intro j pos n s ps u
  exact cost n _ fun t l => g j pos _ s ps (l.trans u)

theorem family
    (generic : Feasible (χ:=none) a (fun _ _ => True))
    (tested : Feasible (χ:=some Germ.limit) a (fun _ _ => True)) :
    ∃ C : ℕ → ℕ, Rate.Expo C ∧ ∀ j, 1 ≤ j → 1 ≤ C j ∧
    ∀ ε : ℝ, 0 < ε → 1 ≤ ε*j → ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        pricePower (C j) a ε * (L.card:ℝ)^2 * (1+Real.log (L.card:ℝ))^((a:ℝ)+ε) := by
  obtain ⟨B,e,gen⟩ := generic_family generic
  obtain ⟨D,l,test⟩ := record_cost tested
  obtain ⟨k,p,t⟩ := Germ.transfer
  refine ⟨_,(Rate.Expo.const k).mul (e.max l),?_⟩
  intro j pj
  obtain ⟨pB,g⟩ := gen j pj
  have f := test j pj
  let H := max (B j) (D j)
  have pH : 1 ≤ H := pB.trans (le_max_left _ _)
  refine ⟨Nat.mul_pos p pH,?_⟩
  intro ε pos u L ne dim
  have h := Finset.card_pos.mpr ne
  have bound (s : ℕ) (ps : 1 ≤ s) (l : levels L.card ≤ s^j) :=
    t L ne dim _ (allowance_pos pH ps a _)
      (fun x y M r => (g _ s ps l x y M r).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _)))))
      (fun x y F d M X c w => (f _ s ps l x y F d M X c w).trans (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _)))))
  obtain ⟨s,ps,l,_⟩ := cover_power pos u (levels_pos L.card)
  obtain ⟨fd,fm,fi,_⟩ := bound s ps l
  refine ⟨fd,fm,fi,?_⟩
  rw [← Nat.cast_add,← Nat.cast_add]
  apply Short.convert h pos u
  intro s ps l
  exact (bound s ps l).2.2.2.trans_eq (by ring)

theorem combined
    (generic : Feasible (χ:=none) a (fun _ _ => True))
    (tested : Feasible (χ:=some Germ.limit) a (fun _ _ => True)) {ε : ℝ} (pos : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : Finset (AffineSubspace ℝ R3), L.Nonempty →
    (∀ i ∈ L, Module.finrank ℝ i.direction = 1) →
    (lineDiagram L).Finite ∧ (lineMemberships L).Finite ∧ (lineIncidences L).Finite ∧
      ((lineDiagram L).ncard : ℝ) + (lineMemberships L).ncard + (lineIncidences L).ncard ≤
        C * (L.card:ℝ)^2 * (1+Real.log (L.card:ℝ))^((a:ℝ)+ε) := by
  obtain ⟨j,pj,u⟩ := choose_power pos
  obtain ⟨C,_,w⟩ := family generic tested
  obtain ⟨p,g⟩ := w j pj
  exact ⟨_,price_pos p a ε,g ε pos u⟩

end
end Voronoi.Exposure
