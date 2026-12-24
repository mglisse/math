import Voronoi.Envelope.Tests

/-!
# Local identity of two endpoint relations on a comparison interval
-/

namespace Voronoi.Envelope

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {α : Type} {S : Finset α} {a b c k x : α}
variable {d e t u v w z l h : ℝ} {M T : Finset ℝ} {m n p q r s : ℕ}
variable {C : Sheet} {P Q : Obstacle} {L : α → Obstacle}

open RealAlgebra RealAlgebra.Context

theorem clear_box (nt : t ∉ M) :
    ∃ a b, a < t ∧ t < b ∧ ∀ x ∈ Set.Icc a b, x ∉ M := by
  obtain ⟨l,h,u,v,_,_,w⟩ := stops nt (sub_one_lt t) (lt_add_one t)
  obtain ⟨a,x,y⟩ := exists_between u
  obtain ⟨b,i,j⟩ := exists_between v
  exact ⟨a,b,y,i,fun _ m => w _ ⟨x.trans_le m.1,m.2.trans_lt j⟩⟩

theorem persist {F : ℝ → Prop} (f : ConstantOff F M) (l : t ∉ M) (p : F t) :
    ∀ᶠ u in 𝓝 t, F u := by
  obtain ⟨a,b,x,y,w⟩ := clear_box l
  exact (eventually_mem_set.mpr (Icc_mem_nhds x y)).mono fun u hu =>
    f w _ ⟨x.le,y.le⟩ _ hu p

def Same (P Q : Obstacle) (d t : ℝ) :=
  ∀ᶠ v in 𝓝 t, P.endAt d v = Q.endAt d v

theorem Same.refl (P : Obstacle) (d t : ℝ) : Same P P d t :=
  Eventually.of_forall fun _ => rfl

theorem Same.symm (p : Same P Q d t) : Same Q P d t := by
  exact Eventually.mono p fun _ m => m.symm

theorem Same.trans {R : Obstacle} (p : Same P Q d t) (r : Same Q R d t) : Same P R d t := by
  exact Eventually.mono (Eventually.and p r) fun _ m => m.1.trans m.2

theorem Same.now (p : Same P Q d t) : P.endAt d t = Q.endAt d t := p.self_of_nhds

theorem match_interval {D E : Finset ℝ} (g : ConstantOff (P.ok Q d) D)
    (h : ConstantOff (Q.ok P d) E)
    (cut : ∀ z ∈ Set.uIcc t u, z ∉ D ∪ E)
    (a : P.ok Q d t) (b : Q.ok P d u) :
    Same P Q d t ∧ Same P Q d u := by
  have p (z) (l : z ∈ Set.uIcc t u) : Same P Q d z := by
    have i : ∀ x ∈ Set.uIcc t u, x ∉ D :=
      fun x m v => cut x m (mem_union_left _ v)
    have j : ∀ x ∈ Set.uIcc t u, x ∉ E :=
      fun x m v => cut x m (mem_union_right _ v)
    have c := persist g (i z l) (g i _ Set.left_mem_uIcc _ l a)
    have r := persist h (j z l) (h j _ Set.right_mem_uIcc _ l b)
    exact (c.and r).mono fun _ m => Accepts.matching m.1 m.2
  exact ⟨p _ Set.left_mem_uIcc,p _ Set.right_mem_uIcc⟩

end
end Voronoi.Envelope
