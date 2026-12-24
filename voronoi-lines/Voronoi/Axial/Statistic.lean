import Voronoi.Axial.Alternation
import Voronoi.Axial.Density

/-!
# A common order of the labels and its restrictions
-/

namespace Voronoi.Axial

open Exponent AngularCount
open scoped Classical
noncomputable section

open Set
variable {ι : Type} {a b c d i j : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L : ι → Site R3}
variable {O P Q u v w X Y : R3}
variable {x y s t r R D H J K M A B C α β γ ε η θ τ σ δ ρ : ℝ}
variable {F : Format} {n m : ℕ} {l₀ z₀ : Fin n → ℝ}

def stat (f : Frame R3) (L : ι → Site R3) (l₀ : Fin n → ℝ) (k : Fin n) (i : ι) :=
  view f (4*l₀ k) (L i).u

theorem Windows.sub (I : Windows F l₀ z₀) (e : Fin m ↪o Fin n) :
    Windows F (l₀ ∘ e) (z₀ ∘ e) :=
  ⟨⟨fun _ => I.pos _,fun _ => I.size _,fun _ => I.wide _,fun _ => I.margin _,
    fun _ _ lt => I.gap (e.strictMono lt)⟩,fun _ => I.room _⟩

theorem Windows.affine (I : Windows F l₀ z₀) (f : Frame R3) (L : ι → Site R3) :
    AffineOrder (stat f L l₀) := by
  intro i j k l r a b u v
  unfold stat view at u v ⊢
  rcases le_total (inner ℝ (L a).u f.T) (inner ℝ (L b).u f.T) with e|e
  · linarith only [u,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (I.order.monotone l))]
  · linarith only [v,mul_le_mul_of_nonneg_left e (sub_nonneg.mpr (I.order.monotone r))]

theorem Windows.separates (I : Windows F l₀ z₀) (T : Settings F δ)
    (many : F.count ≤ n) (ne : (L a).u ≠ (L b).u)
    (na : ‖(L a).u-f.e‖ ≤ δ) (nb : ‖(L b).u-f.e‖ ≤ δ)
    (ta : ∀ k, |inner ℝ (L a).u f.N| ≤ δ*(4*l₀ k))
    (tb : ∀ k, |inner ℝ (L b).u f.N| ≤ δ*(4*l₀ k)) :
    ¬ ∀ k, stat f L l₀ k a = stat f L l₀ k b := by
  have two : 2 ≤ n := by unfold Format.count at many; omega
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  intro eq
  have gap (k) : view f (4*l₀ k) ((L a).u-(L b).u) = 0 := by
    rw [view_sub,sub_eq_zero]
    exact eq k
  have bad (k : Fin n) : ¬∀ t ∈ Icc (l₀ k) (z₀ k), f.Stable ((L a).u-(L b).u) t := by
    intro ok
    have pos : 0 < 4*l₀ k := by linarith only [I.pos k]
    have w : Angular.Window δ (4*l₀ k) 0 :=
      ⟨T.pos.le,T.tiny.trans (by norm_num [tol]),pos,by linarith only [pos,I.size k],
        by rw [abs_zero]; exact (mul_pos T.pos pos).le⟩
    have st := ok (4*l₀ k)
      ⟨by linarith only [I.pos k],by linarith only [I.pos k,I.margin k]⟩
    exact Angular.distinct (i:=L a) (j:=L b) ⟨na,ta k⟩ ⟨nb,tb k⟩ w st ne
      (by rw [← view_eq]; exact gap k)
  have diff : i ≠ j := by intro e; exact zero_ne_one (congrArg Fin.val e)
  exact diff (I.toSpans.unique (bad i) (bad j))

end
end Voronoi.Axial
