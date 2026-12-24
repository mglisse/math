import Voronoi.Schedules.Level

/-!
# The copies active along any branch form a forest
-/

namespace Voronoi.Schedules

open Finset
open scoped Classical
noncomputable section

variable {A F : Type} {m i j t : ℕ}
variable {p : Plan A F m}
variable [AddCommGroup A] {u v w : Copy A F} {z : A × F}
variable {ξ : Words A F} {B D : Finset (Copy A F)}

theorem branch [Fintype A] [Fintype F] {R : Copy A F → Prop}
    (a : ∀ v w, R v → R w → ∀ z, p.last z < p.first (base v) →
       p.last z < p.first (base w) → word v z = word w z) :
    Forest (fun u v => mates p.lift u v ∧ R v) := by
  intro B D n l r
  have act (v) (h : v ∈ D) : R v := by
    obtain ⟨_,_,_,_,_,k,_⟩ := r v h
    exact k.2
  obtain ⟨w,h,mx⟩ := exists_max_image D (fun v => p.first (base v)) n
  have g : ∀ v ∈ D, along p (word w) v :=
    fun v s z t => a _ _ (act v s) (act w h) z t (t.trans_le (mx v s))
  obtain ⟨z,x,y⟩ := first_letter n g
  exact project_core (B:=B) (fun u m => (l u m).mono fun _ _ e => e.1)
    (fun v m => (r v m).mono fun _ _ e => e.1) x y

end
end Voronoi.Schedules
