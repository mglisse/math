import Voronoi.Anchors.Axis

/-!
# An early occurrence suffices for the angular test
-/

namespace Voronoi.Anchors

open Finset Exponent Exponent.Count Nearest Budget Orders Short Polar
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {x y : S.label}
variable {k m b n h D r q l : ℕ} {K R H c C δ M ε s η : ℝ} {N : R3}
variable {L B : ℝ} {a : Finset S.label → ℝ}

/-- At a given mark, every previously visible label has a small foot.
The earlier mark is allowed to be different for different labels. -/
def Early (δ K : ℝ) (N : R3) (S : Sample R3 χ) (j : Finset S.label) :=
  ∀ i ∈ S.M, K*β S N i < β S N j → ∀ x ∈ i, x ∈ j → ‖S.Q j x‖ ≤ δ*‖S.W N j‖

theorem Early.sub {U} (e : Early δ K N S j) (h : U ⊆ S.M) :
    Early δ K N (S.within U h) j := fun _ hi => e _ (h hi)

theorem angular (P : Angles χ) (L ε H : ℝ) :
    Pass (χ:=χ) (fun N S => Scene (P.atQ 0).δ ε H N S ∧ ∀ j ∈ S.M, Early (P.atQ 0).δ L N S j) := by
  let p := P.atQ 0
  refine ⟨max L p.K,p.b+1,_,P.slow,?_⟩
  rintro q S N ⟨d,early⟩ pos A
  let B := thin pos A Fin.succ (fun _ _ lt => Fin.succ_lt_succ_iff.mpr lt) (le_max_right L p.K)
  obtain ⟨a,z,h,le,sep,bands⟩ := B.bounds pos
  refine (P.bound q S N d.vertical a z h le (fun _ _ lt => (sep lt).le)).mono ?_
  intro x y g t
  obtain ⟨i,hi,e⟩ := g 0
  obtain ⟨j,hj,f⟩ := g t.succ
  refine ⟨j,⟨f,d.alt f.mem,pos j f.mem,d.cap f.mem,?_⟩,bands t j hj⟩
  have v := (mul_le_mul_of_nonneg_right (le_max_left L p.K) (pos i e.mem).le).trans_lt
    (A.gaps (Fin.succ_pos t) i hi j hj)
  intro w hw
  exact early j f.mem i e.mem v w (e.mem_of hw) (f.mem_of hw)

theorem Pass.divide {P Q W : R3 → Sample R3 χ → Prop} (yes : Pass Q) (no : Pass W)
    (test : ∀ N S, P N S → ∃ z : Finset S.label → Bool,
      ∀ i ∈ S.M, Q N (S.piece z i) ∨ W N (S.piece z i)) : Pass P :=
  (yes.either no).partition Bool test

end
end Voronoi.Anchors
