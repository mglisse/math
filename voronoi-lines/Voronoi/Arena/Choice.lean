import Voronoi.Arena.Four
import Voronoi.ContactOrder.Weak

/-!
# One common order on the original labels
-/

namespace Voronoi.Arena

open Finset Exponent Exponent.Nearest Departure
open scoped Classical
noncomputable section

variable {f : Frame R3} {A B t r s δ K M α θ : ℝ} {O X Y N P Q : R3}
variable {ι : Type} {L L' : ι → Site R3} {a b c d i j : ι}
variable {I V : Finset ι} {u v w : Site R3}
variable {n m k h : ℕ} {l z : Fin n → ℝ} {e : Fin m ↪o Fin n} {p q : Fin n}

variable {χ : Option ℕ} {S : Sample R3 χ} {a b c d : S.label}
variable {V W : Finset S.label} {Ω : Finset R3}
variable {F : Fin n → S.label → ℝ}

structure Advice (S : Sample R3 χ) (f : Frame R3) (l z : Fin n → ℝ)
    (Ω : Finset R3) (F : Fin n → S.label → ℝ) : Prop where
  windows : Axial.Windows patternFormat l z
  affine : AngularCount.AffineOrder F
  order : ∀ k i j, F k i ≤ F k j → Axial.stat f S.L l k i ≤ Axial.stat f S.L l k j
  four : ∀ {m} (e : Fin m ↪o Fin n), count χ ≤ m → ∀ O ∈ Ω, ∀ {a b c d},
    Path S f (l ∘ e) (z ∘ e) O (F ∘ e) a b c d → False

theorem advice (S : Sample R3 (some h)) (f : Frame R3)
    (Ω : Finset R3) (x : Axial.Windows patternFormat l z) :
    ∃ F, Advice S f l z Ω F := by
  obtain ⟨Y,v,y⟩ := supply S f Ω x
  exact ⟨Axial.stat f Y.1 l,x,x.affine ..,v.panel.order,
    fun e t _ o => (v.sub e).four y o (x.sub e) t⟩

theorem choice (S : Sample R3 χ) (f : Frame R3) (Ω : Finset R3)
    (x : Axial.Windows patternFormat l z) : ∃ F, Advice S f l z Ω F := by
  cases χ with
  | some d => exact advice S f Ω x
  | none =>
    obtain ⟨F,u⟩ := advice (ContactOrder.recorded S) f Ω x
    refine ⟨F,x,u.affine,u.order,?_⟩
    intro m e t O y a b c d w
    apply u.four e t O y (a:=a) (b:=b) (c:=c) (d:=d)
    refine ⟨w.ac,w.bd,w.first,w.last,w.colors,w.cap,w.order,?_,?_⟩
    · intro k
      obtain ⟨W,h,v⟩ := w.left k
      exact ⟨W,⟨h.mem,h.left,h.right,h.ne⟩,v⟩
    intro k
    obtain ⟨W,h,v⟩ := w.right k
    exact ⟨W,⟨h.mem,h.left,h.right,h.ne⟩,v⟩

end
end Voronoi.Arena
