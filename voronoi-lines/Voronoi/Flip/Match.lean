import Voronoi.Incline.Perturb

/-!
# Separated crossings in a family of affine functions
-/

namespace Voronoi.Flip

open Finset Filter Exponent
open scoped Classical Topology
noncomputable section

variable {ι : Type} {a b : ι → ℝ} {i j k : ι} {E : Finset (ι × ι)}
variable {m n : ℕ} {f : Frame R3} {X Y Z : R3}
variable {s t x y r w A H F B D U R M ε δ θ η ρ σ α β τ γ : ℝ}

/-- Two affine functions agree at a negative argument. The separation
from all the others greatly exceeds the difference of the intercepts. -/
structure Hit (ε : ℝ) (a b : ι → ℝ) (i j : ι) (x w : ℝ) : Prop where
  neg : x < 0
  pos : 0 < w
  rise : a i < a j
  small : 100*(a j-a i) < ε*w
  eq : a i+x*b i = a j+x*b j
  gap : ∀ k, k ≠ i → k ≠ j → 10*w < |a k+x*b k-(a i+x*b i)|

def bits (a : ι → ℝ) (s : ℝ) (i : ι × Bool) : ℝ := a i.1 + if i.2 then s else 0

def copy (d : Bool) (p : ι × ι) := ((p.1,d),(p.2,d))

def change (i : ι) := ((i,false),(i,true))

def edges [Fintype ι] (E : Finset (ι × ι)) :=
  (E.image (copy false) ∪ E.image (copy true)) ∪ univ.image change

theorem edges_card [Fintype ι] :
    (edges E).card = 2*E.card + Fintype.card ι := by
  have inj (d) : Function.Injective (copy (ι:=ι) d) := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    simp [copy]
  have nj : Function.Injective (change (ι:=ι)) := by intro i j; simp [change]
  have g : Disjoint (E.image (copy false)) (E.image (copy true)) := by
    simp [Finset.disjoint_left,copy]
  have f : Disjoint (E.image (copy false) ∪ E.image (copy true))
      (univ.image (change (ι:=ι))) := by
    rw [disjoint_union_left]
    simp [Finset.disjoint_left,copy,change]
  rw [edges,card_union_of_disjoint f,card_union_of_disjoint g,
    card_image_of_injective _ (inj false),card_image_of_injective _ (inj true),
    card_image_of_injective _ nj,card_univ,two_mul]

theorem durable {g h : ℝ → ℝ} (gc : ContinuousAt g 0) (hc : ContinuousAt h 0)
    (lt : g 0 < |h 0|) : ∀ᶠ s in 𝓝[>] (0:ℝ), g s < |h s| :=
  (gc.eventually_lt hc.abs lt).filter_mono nhdsWithin_le_nhds

theorem bits_injective [Fintype ι] (inj : Function.Injective a) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), Function.Injective (bits a s) := by
  unfold Function.Injective
  refine eventually_all.mpr fun ⟨i,d⟩ => eventually_all.mpr fun ⟨j,e⟩ => ?_
  by_cases eq : i = j
  · subst j
    filter_upwards [self_mem_nhdsWithin] with s h
    change 0 < s at h
    cases d <;> cases e <;> simp [bits,h.ne']
  have ne := inj.ne eq
  have cp (k) : ContinuousAt (fun s => bits a s k) 0 := by
    unfold bits
    split <;> fun_prop
  filter_upwards [durable (g:=fun _ => 0) continuousAt_const ((cp (i,d)).sub (cp (j,e)))
    (by simpa [bits] using abs_pos.mpr (sub_ne_zero.mpr ne))] with s l
  exact fun eq' => (sub_ne_zero.mp (abs_pos.mp l) eq').elim

end
end Voronoi.Flip
