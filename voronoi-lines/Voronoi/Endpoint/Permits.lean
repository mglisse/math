import Voronoi.Endpoint.History

/-!
# Recording a common list of depth cuts on a transition
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}
variable {d h b m R : ℕ} {u v w y' : Fork g A} {F G : Plot (Fork g A)}
variable {S' T : Finset (Fork g A)} {z z' : Tag α ι × Tag α ι} {c : Tag α ι}
variable {H : Finset (Tag α ι × Tag α ι)}

namespace Fork

variable [Nonempty ι] [Fintype α] [Fintype ι]

def choices (g : Grid p) (P : α → Finset ι) (d h b : ℕ) (c : Tag α ι) :=
  Cuts.words h b (proposals g P d c)

def Fits (g : Grid p) (A : α × α → Finset ι) (z : Tag α ι × Tag α ι)
    (w : Fin b → ℕ) :=
  ∃ x : Fin b → ℕ, (∀ i, x i ∈ g.levels ∧ g.mark A z (x i) ∧
    Timeline.index g.levels (x i) ≤ w i) ∧
    ∀ i j, i < j → w i < Timeline.index g.levels (x j)

theorem Ready.permit (m : Ready F P d u z)
    (a : 2*Cuts.need b ≤ F.count (grade P) u) (size : g.levels.card ≤ 2^h) :
    ∃ w ∈ choices g P d h b z.1, w ∈ choices g P d h b z.2 ∧ Fits g A z w := by
  obtain ⟨f,x,y⟩ := m.intervals a
  have p (i) (l : i < Cuts.need b) : (f i).lo ∈ proposals g P d z.1 ∧
      (f i).hi ∈ proposals g P d z.2 ∧ (f i).hi < 2^h := by
    obtain ⟨a,c,_⟩ := (y _ l).1
    refine ⟨a,c,?_⟩
    obtain ⟨t,t1,e⟩ := mem_image.mp c
    exact e.symm.trans_lt ((index_lt (g.light_valid P d _ t1)).trans_le size)
  obtain ⟨w,a1,a2,v,k,l⟩ := Cuts.word f x p
  choose t tm r e using fun i => (y (v i) (k i).1).1.2.2
  exact ⟨w,a1,a2,t,fun i => ⟨tm i,r i,(e i).trans_le (k i).2⟩,
    fun i j h => (l i j h).trans_eq (e j).symm⟩

theorem shared (test : g.Test A L b C) (m : Copies H L) (w : Fin b → ℕ)
    (h : ∀ z ∈ H, Fits g A z w) :
    Cheap H C := by
  choose x v t using fun z : H => h z z.2
  apply test H m
  refine ⟨fun i z => x z i,fun i z => (v z i).2.1,?_⟩
  intro i j l e f
  apply (index_strict g.levels).lt_iff_lt (v e i).1 (v f j).1 |>.mp
  exact (v e i).2.2.trans_lt (t f i j l)

theorem choices_size (g : Grid p) (P : α → Finset ι) (d h b : ℕ) (c : Tag α ι) :
    (choices g P d h b c).card ≤ (g.light P d c).card^b*((Repetition.bits h+1)*6)^b :=
  (Cuts.words_size _ _ _).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left card_image_le _))

end Fork

end
end Voronoi.Endpoint
