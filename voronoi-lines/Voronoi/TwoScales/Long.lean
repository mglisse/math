import Voronoi.TwoScales.Short

/-!
# The test at the upper end of a path
-/

namespace Voronoi.TwoScales

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n} {L₀ : Finset S.label → S.label → S.label → ℝ} {e : Bool}

open Chords

def Long (S : Sample R3 χ) (c B η : ℝ) (i : Finset S.label) (x y : S.label) :=
  ∀ O, Useful (S.inUnits O one_pos) c B η i x y

theorem Pinned.schedule (u : Pinned S O G (fun i _ _ => S.d i) W₀ R e)
    {f : Fin q → Fin n} (s : StrictMono f) :
    Schedule (S.inUnits O one_pos) G (Chords.pass W₀ f) R := by
  constructor
  · intro x y g t
    have z := u.hit g (f t)
    exact ⟨z.mem,z.left,z.right,z.ne⟩
  intro x y a b g k t c lt
  rw [moved_d,moved_d]
  exact u.grow g k (s lt)

theorem Pinned.located (u : Pinned S O G (fun i _ _ => S.d i) W₀ R e)
    (f : Fin q → Fin n) : Schedule.Located (S.inUnits O one_pos) G (Chords.pass W₀ f) := by
  intro x y g t z y₀
  rw [Sample.shift,moved_d]
  exact (u.near g (f t) z y₀).trans (mul_le_mul_of_nonneg_right (by norm_num)
    (S.positive_d _ (u.hit g (f t)).mem).le)

theorem long_test (V : Motion χ) (p : Parameters P c B A J r) (g : Limits c (P.atQ 0).δ B S)
    (rr : r ≤ R) (pe : 0 < η) (le : η ≤ c^2/10000) (step : 20100 < η*R)
    (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name J (slope S)) (vol : Locked S name J (volume S))
    (h : ∀ ⦃i x y⦄, S.Hit i x y → F x y → Long S c B η i x y)
    (enough : p.size V ≤ m) :
    Test S π₀ name F (fun i _ _ => S.d i) R m (p.cost V (levels S.n)) := by
  intro G sub O n W₀ e size u
  let T := S.inUnits O one_pos
  have l : Locked T name J (slope T) :=
    fun _ _ _ _ _ e f => lock ⟨e.mem,e.left,e.right,e.ne⟩ ⟨f.mem,f.left,f.right,f.ne⟩
  have v : Locked T name J (volume T) := by
    unfold T
    rw [volume_shift]
    exact fun _ _ _ _ _ e f => vol ⟨e.mem,e.left,e.right,e.ne⟩ ⟨f.mem,f.left,f.right,f.ne⟩
  let f : Fin (p.size V) → Fin n := part (enough.trans size)
  exact p.table_price (S:=T) (π₀:=π₀) (name:=name) (F:=G) (W₀:=Chords.pass W₀ f)
    V (u.located f) (g.shift O) (u.schedule (mono_part (enough.trans size))) rr pe le step
    (fun _ _ z t => h (u.hit z (f t)) (sub z) O) left l v

end
end Voronoi.TwoScales
