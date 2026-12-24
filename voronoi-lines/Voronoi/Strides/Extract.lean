import Voronoi.Strides.Branch

/-!
# One row to set the origin for the others
-/

namespace Voronoi.Strides

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse
open scoped Classical
noncomputable section

variable {S : Sample R3} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open ContactOrder hiding value
open Stations
variable {b : Frame R3} {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
variable {ι κ₀ : Type} [PartialOrder ι]
variable {E₀ : ι → Finset (S.label × S.label)} {p q w : ι}

namespace Branch

variable {F₀ : Finset (S.label × S.label)} [Fintype ι]

theorem root (r : Fin (n+1) → F₀ → ι) (ne : F₀.Nonempty)
    (chain : ∀ i e f, r i e ≤ r i f ∨ r i f ≤ r i e) :
    ∃ e₀, ∀ e, r (Fin.last n) e₀ ≤ r (Fin.last n) e := by
  let l := Fin.last n
  obtain ⟨e,h⟩ := ne
  obtain ⟨f,_,b⟩ := exists_min_image (univ : Finset F₀) (fun u => Heavy.stamp (r l u))
    ⟨⟨e,h⟩,mem_univ _⟩
  refine ⟨f,fun u => ?_⟩
  rcases chain l f u with w|w
  · exact w
  exact (w.eq_or_lt.resolve_right
    (fun j => (Heavy.stamp_strict j).not_ge (b u (mem_univ _)))).symm.le

def rev (i : Fin n) : Fin (n+1) := i.rev.castSucc

theorem reverse : StrictAnti (rev (n:=n)) :=
  fun _ _ h => Fin.castSucc_lt_castSucc_iff.mpr (Fin.rev_lt_rev.mpr h)

variable (a₀ : Branch S ε t E₀)
include a₀
omit [Fintype ι] in
theorem extract (r : Fin (n+1) → F₀ → ι)
    (h : ∀ i e, e.val ∈ E₀ (r i e))
    (l : ∀ i j, i < j → ∀ e f, r i e < r j f)
    (e₀ : F₀) (b : ∀ e, r (Fin.last n) e₀ ≤ r (Fin.last n) e) :
    ∃ (O : R3) (s : ℝ) (A₀ : Fin n → S.label → S.label → Finset S.label),
    Rows (S.inUnits O one_pos) s ε t (fun x y => (x,y) ∈ F₀) A₀ := by
  let p := r (Fin.last n) e₀
  let O := a₀.center p
  let Y := S.inUnits O one_pos
  let loc (i : Fin n) (x y : S.label) :=
    if e : (x,y) ∈ F₀ then r (rev i) ⟨(x,y),e⟩ else p
  have act (i : Fin n) {x y} (e : (x,y) ∈ F₀) : (x,y) ∈ E₀ (loc i x y) := by
    unfold loc
    rw [dif_pos e]
    exact h _ ⟨(x,y),e⟩
  have lt {i j : Fin n} (m : i < j) {x y u v} (e : (x,y) ∈ F₀) (f : (u,v) ∈ F₀) :
      loc j u v < loc i x y := by
    unfold loc
    rw [dif_pos e,dif_pos f]
    exact l _ _ (reverse m) _ _
  have top (i : Fin n) {x y} (e : (x,y) ∈ F₀) : loc i x y < p := by
    unfold loc
    rw [dif_pos e]
    exact l _ _ (Fin.castSucc_lt_last _) _ _
  refine ⟨O,2*a₀.scale p,fun i x y => a₀.obs (loc i x y) x y,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨side,u⟩ := a₀.sides
    exact ⟨side,fun _ _ e => u (h (Fin.last n) ⟨_,e⟩)⟩
  · intro i x y e
    have m := a₀.hit (act i e)
    exact ⟨m.mem,m.left,m.right,m.ne⟩
  · intro i x y e
    rw [Bundle.translated_foot,Bundle.translated_foot]
    let f : F₀ := ⟨(x,y),e⟩
    exact a₀.near (b f) ((top i e).trans_le (b f)) (h _ f) (act i e)
  · exact fun i _ _ e => a₀.small (top i e) (act i e)
  · exact fun _ _ m _ _ e => (a₀.jump (lt m e e) (act _ e) (act _ e)).translate O
  intro i j m x y u v e f
  have s (a) : Y.d a = S.d a := div_one _
  rw [s]
  exact a₀.gap (lt m e f) (top i e) (act i e) (act j f)

end Branch

end
end Voronoi.Strides
