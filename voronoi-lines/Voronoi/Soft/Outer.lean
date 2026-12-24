import Voronoi.Soft.Fixed

/-!
# Testing the upper endpoints at separated diameters
-/

namespace Voronoi.Soft

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths Copies SpatialTree
open Chords
variable {β : Type} [Fintype β] {π₀ : β → S.label} {name : S.label → S.label → β}
variable {W₀ : Chords.Table S n}

open TwoScales

def Outer (S : Sample R3 χ) (c B ε : ℝ) (i : Finset S.label) (x y : S.label) :=
  ∀ O, UsefulAt (S.inUnits O one_pos) c B ε i x y

theorem long_test (V : Motion χ) (p : Parameters P c B A J r) (g : Limits c (P.atQ 0).δ B S)
    (rr : r ≤ R) (pe : 0 < η) (le : η ≤ c^2/10000) (step : 20100 < η*R)
    (left : ∀ x y, π₀ (name x y) = x)
    (lock : Locked S name J (slope S)) (vol : Locked S name J (volume S))
    (h : ∀ ⦃i x y⦄, S.Hit i x y → F x y → Outer S c B η i x y)
    (pr : 1 ≤ R) (enough : rows V (p.size V) ≤ m) :
    Test S π₀ name F (fun i _ _ => S.d i) R m (price V (p.cost V) (levels S.n)) := by
  intro G sub O n W₀ e size u
  let T := S.inUnits O one_pos
  have l : Locked T name J (slope T) :=
    fun _ _ _ _ _ e f => lock ⟨e.mem,e.left,e.right,e.ne⟩ ⟨f.mem,f.left,f.right,f.ne⟩
  have v : Locked T name J (volume T) := by
    unfold T
    rw [volume_shift]
    exact fun _ _ _ _ _ e f => vol ⟨e.mem,e.left,e.right,e.ne⟩ ⟨f.mem,f.left,f.right,f.ne⟩
  let f : Fin (rows V (p.size V)) → Fin n := part (enough.trans size)
  have z : Schedule T G (Chords.pass W₀ f) R := u.schedule (mono_part (enough.trans size))
  have a : Schedule.Located T G (Chords.pass W₀ f) := u.located f
  have cap : η ≤ 1 := by linarith only [le,pow_le_one₀ p.room.pc.le p.room.cap (n:=2)]
  refine blocks (S:=T) V (f:=p.cost V) z a pr pe cap step ?_
  intro F sub₀ w sm D z₀ near
  exact fixed p V (S:=T) (fun _ _ h t => a (sub₀ h) (w t)) (g.shift O)
    ((z.shrink rr).take sub₀ sm) le z₀ near
    (fun _ _ b t => h (u.hit (sub₀ b) (f (w t))) (sub (sub₀ b)) O) left l v

end
end Voronoi.Soft
