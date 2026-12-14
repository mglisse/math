import Voronoi.Log.Annuli
import Voronoi.Rate.Growth
import Voronoi.Exponent.GeometricTests

/-!
# A polynomial budget for a fixed number of payments
-/

namespace Voronoi.Log

open Finset Exponent Exponent.Count
open scoped Classical

variable {α β γ ι κ : Type} {s t r d n m k b h q : ℕ}
open Nearest Budget Rate

variable {P Q W : ℕ → Sample R3 → Prop} {S : Sample R3}
variable {f g l : ℕ → ℕ} {u a L B : ℕ} {K δ : ℝ}

/-- A common upper bound for depth, number of graph codes per
label, and branching. Only paid steps can have a choice of children. -/
def Funds (S : Sample R3) (q b u : ℕ) :=
  HasProgram univ (occurrences S.M) q u u u 1 b

/-- The number of payments is an absolute constant. The remaining
bounds are polynomial in the number of binary levels. In particular
none of the bounds depend on the excluded graph parameter q. -/
def Feasible (P : ℕ → Sample R3 → Prop) : Prop :=
  ∃ (b : ℕ) (f : ℕ → ℕ), Poly f ∧
    ∀ q S, P q S → Funds S q b (f (levels S.n))

theorem Funds.grow (s : Funds S q b u) (more : b ≤ k) (wide : u ≤ a) : Funds S q k a :=
  HasProgram.grow s wide wide wide le_rfl more

namespace Feasible

theorem at_rep (w : ∀ T, P q T → Funds T q b (f (levels T.n))) (h : Represents (P q) S) :
    Funds S q b (f (levels S.n)) := by
  obtain ⟨L,sk,s,v⟩ := h
  exact w { S with L := L, sites := sk, s := s } v

theorem normalize (s : Feasible Q) (sub : ∀ q S, P q S → Represents (Q q) S) :
    Feasible P := by
  obtain ⟨b,f,p,w⟩ := s
  exact ⟨b,f,p,fun q S t => at_rep (w q) (sub q S t)⟩

theorem mono (s : Feasible Q) (sub : ∀ q S, P q S → Q q S) :
    Feasible P := s.normalize (fun q S h => represents (sub q S h))

theorem either (s : Feasible P) (t : Feasible Q) :
    Feasible (fun q S => P q S ∨ Q q S) := by
  obtain ⟨b,f,p,w⟩ := s
  obtain ⟨c,g,r,z⟩ := t
  refine ⟨b+c,_,p.add r,?_⟩
  rintro q S (a|a)
  · exact (w q S a).grow (Nat.le_add_right _ _) (Nat.le_add_right _ _)
  · exact (z q S a).grow (Nat.le_add_left _ _) (Nat.le_add_left _ _)

theorem single (small : ∀ q S, P q S → ∀ i ∈ S.M, ∀ j ∈ S.M, j = i) : Feasible P := by
  refine ⟨0,_,Poly.const 1,?_⟩
  intro q S p
  rcases S.M.eq_empty_or_nonempty with h|⟨i,hi⟩
  · exact HasProgram.empty fun _ _ z => by
      have m := (mem_occurrences.mp z).1
      simp [h] at m
  exact HasProgram.single (S.cap i hi) (small q S p i hi)

section Split

variable {A : α × α → Finset ι} {V : Finset α}

noncomputable def send (z : ι → β) (M : Finset ι) (few : (M.image z).card ≤ B) :
    Stage (Program.partition z) M 1 B 1 1 where
  stop _ := 1
  paid _ _ := True
  depth _ _ := le_rfl
  cost _ _ := by simp [Step.remaining]
  next := by
    intro t _
    refine ⟨∅,(M.image z).image some,by simp,card_image_le.trans few,?_⟩
    intro i hi move _
    have : t = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ move)
    subst t
    exact .inr ⟨mem_image_of_mem _ (mem_image_of_mem _ hi),trivial⟩

noncomputable def split [DecidableEq α] (z : ι → β) (V : Finset α) (q : ℕ)
    (small : ∀ e, ((A e).image z).card ≤ B) :
    Program V A (Program.partition z) Empty q 1 0 B 1 1 where
  route e := send z (A e) (small e)
  G _ c := c.elim
  available _ _ := ∅
  classes := ⟨fun _ c => c.elim,fun _ c => c.elim,by simp,fun _ c => c.elim⟩
  listed _ _ _ a := (lt_irrefl 1 a).elim

end Split

theorem partition (next : Feasible Q) (cost : Poly l)
    (splitter : ∀ q S, P q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ l (levels S.n) ∧ ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) :
    Feasible P := by
  obtain ⟨b,f,p,w⟩ := next
  refine ⟨1+b,_,((Poly.const 1).add p).add cost,?_⟩
  intro q S h
  obtain ⟨β,z,small,t⟩ := splitter q S h
  let v := f (levels S.n)
  let a := 1+v+l (levels S.n)
  have bd (e) : ((occurrences S.M e).image z).card ≤ a :=
    (card_le_card (image_mono z (filter_subset _ _))).trans (small.trans (Nat.le_add_left _ _))
  have va : v ≤ a := by unfold a; omega
  have r := split z univ q bd
  have eq (i) (_ : i ∈ S.M) (j) (_ : j ∈ S.M)
      (e : (Program.partition z).node 1 i = (Program.partition z).node 1 j) :
      z i = z j := Option.some.inj e
  have plan (i) (hi : i ∈ S.M) :
      HasProgram univ (occurrences (fiber S.M z i)) q v v a 1 b :=
    HasProgram.grow (at_rep (w q) (t i hi)) le_rfl le_rfl va le_rfl le_rfl
  exact (HasProgram.marks r z eq plan).grow (Nat.le_add_right _ _)
    (by simpa using va) le_rfl le_rfl le_rfl

theorem fixed_partition (next : Feasible Q) (cost : ℕ)
    (splitter : ∀ q S, P q S → ∃ (β : Type) (z : Finset S.label → β),
      (S.M.image z).card ≤ cost ∧ ∀ i ∈ S.M, Represents (Q q) (S.piece z i)) :
    Feasible P := next.partition (Poly.const cost) splitter

theorem dichotomy (yes : Feasible Q) (no : Feasible W)
    (test : ∀ q S, P q S → ∃ z : Finset S.label → Bool,
      ∀ i ∈ S.M, Q q (S.piece z i) ∨ W q (S.piece z i)) : Feasible P := by
  refine (yes.either no).fixed_partition 2 ?_
  intro q S h
  obtain ⟨z,t⟩ := test q S h
  exact ⟨Bool,z,(card_le_univ _).trans (by decide),fun i hi => represents (t i hi)⟩

end Feasible

end Voronoi.Log
