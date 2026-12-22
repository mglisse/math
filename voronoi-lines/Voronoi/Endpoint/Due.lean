import Voronoi.Endpoint.Moments

/-!
# Turning local price events back into indices of marks
-/

namespace Voronoi.Endpoint

open Finset Timeline Rounding Log Exponent.Spatial Orders.Space
open scoped Classical
noncomputable section

variable {α ι : Type} [LinearOrder ι]
variable {A B : α × α → Finset ι} {φ : α → ι → ι} {P : α → Finset ι}
variable {E : Type} [MetricSpace E] {S : Finset E} {p : α → ι → E}
variable {k n C D t s r u L : ℕ} {K : ℝ} {x y : α} {i j l : ι}
variable {g : Grid p} {a : Bool} {e : α × α}

namespace Grid

variable (g : Grid p)

def Due (g : Grid p) (A : α × α → Finset ι) (P : α → Finset ι) :=
  ∀ e a, ∀ i ∈ A e, ∀ j ∈ A e, g.time (side a e) i < g.time (side a e) j →
    ∃ l ∈ P (side a e), g.time (side a e) i ≤ g.time (side a e) l ∧
      g.time (side a e) l ≤ g.time (side a e) j

theorem credit [Fintype α] (c : LocalCharge g.time A P) :
    ∃ Q, g.Due A Q ∧ weight Q = weight P := by
  let Q := fun x => (P x).image (g.clock x).symm
  refine ⟨Q,?_,sum_congr rfl fun x _ => card_image_of_injective _ (g.clock x).symm.injective⟩
  intro e a i m j n d
  have sep : Separated ((A e).image (g.time (side a e))) (P (side a e)) := by
    cases a with
    | false => exact (c e).1
    | true => exact (c e).2
  obtain ⟨l,r,s,t⟩ := sep _ (mem_image_of_mem _ m) _ (mem_image_of_mem _ n) d
  exact ⟨_,mem_image_of_mem (g.clock (side a e)).symm r,by
    simp only [time,Equiv.apply_symm_apply]; exact ⟨s,t⟩⟩

theorem event (c : g.Due A P) (m : i ∈ A e) (n : j ∈ A e) (d : i ≠ j) (a : Bool)
    (s : g.center (side a e) t i = g.center (side a e) t j) :
    (g.bin P (side a e) t i).Nonempty := by
  have v : g.time (side a e) i ≠ g.time (side a e) j :=
    fun h => d ((g.clock _).injective h)
  rcases lt_or_gt_of_ne v with h | h
  · obtain ⟨l,b,q,r⟩ := c e a i m j n h
    exact ⟨l,(g.member P).mpr ⟨b,(g.between _ _ _ _ q r t s).symm⟩⟩
  · obtain ⟨l,b,q,r⟩ := c e a j n i m h
    exact ⟨l,(g.member P).mpr ⟨b,(g.between _ _ _ _ q r t s.symm).symm.trans s.symm⟩⟩

theorem active (c : g.Due A P) (v : Fork g A) (a : Bool) :
    (g.bin P (side a v.edge) v.level v.key).Nonempty := by
  obtain ⟨j,b,l⟩ := v.divides
  have ne : v.key ≠ j := by
    intro w
    have z := g.joint_le.mpr (show g.duo v.edge 0 v.key =
      g.duo v.edge 0 j by rw [w])
    exact v.pos.not_ge (l.symm.trans_le z)
  exact g.event c v.chosen b ne a (g.project (g.joint_le.mp l.le) a)

end Grid

end
end Voronoi.Endpoint
