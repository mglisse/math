import Voronoi.Paths.Gap

/-!
# Paying for a move to a neighboring mark
-/

namespace Voronoi.Paths

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}
variable {tag : Keys S n} {axis : Fin n → R3}
variable {C₀ : Finset (Finset S.label × S.label)} {p₀ p₁ p₂ : Finset S.label × S.label}

namespace Allowance
variable (p : Allowance S K δ a t)
include p

theorem cost (mk : k ∈ S.M) (mj : j ∈ S.M) (e : Guard.band S j = Guard.band S k)
    (l : K*S.d j ≤ S.d k) (hx : x ∈ j) (hy : y ∈ j) :
    128*a k*S.r k*‖normal S j y-normal S j x‖ ≤ δ*S.d k := by
  have r := within_band mk mj e.symm
  have pd := S.positive_d _ mj
  have b : S.r k*‖normal S j y-normal S j x‖ ≤ 2*S.d j := by
    refine (mul_le_mul_of_nonneg_right r (norm_nonneg _)).trans ?_
    rw [mul_assoc,same_station mj]
    exact mul_le_mul_of_nonneg_left (Aspect.span mj hy hx) (by norm_num)
  linarith only [mul_le_mul_of_nonneg_left b (p.pa _ mk).le,
    mul_le_mul_of_nonneg_right (p.unit mj mk l) pd.le,p.tiny mj mk l,pd]

theorem move_aim (mk : k ∈ S.M) (e : Link S K δ t k i j)
    (path : Route S C₀ (k,z) (a k) A) (ix : (i,x) ∈ C₀) (hx' : x ∈ j)
    (norm : 128*S.r k*‖normal S j x-normal S i x‖ ≤ δ*t k) (my : y ∈ j) :
    32*a k*S.r k*‖normal S j y-normal S k z‖ ≤ (A+δ)*S.d k := by
  have w : 32*a k*S.r k*‖normal S i x-normal S k z‖ ≤ A*S.d k := path.normal (i,x) ix
  have n : ‖normal S j y-normal S k z‖ ≤
      ‖normal S j y-normal S j x‖+‖normal S j x-normal S i x‖+‖normal S i x-normal S k z‖ := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub (normal S j y) (normal S j x) (normal S i x),
      norm_sub_le_norm_sub_add_norm_sub (normal S j y) (normal S i x) (normal S k z)]
  have b := p.pa _ mk
  have d := S.positive_d _ mk
  have r := S.positive_r _ mk
  have c := mul_le_mul_of_nonneg_left norm b.le
  rw [mul_left_comm (a k) δ,mul_comm (a k) (t k),← p.size _ mk] at c
  linarith only [w,p.cost mk e.last e.band e.small hx' my,c,
    mul_le_mul_of_nonneg_left n (by positivity : 0 ≤ a k*S.r k),mul_pos p.pd d]

theorem move (mk : k ∈ S.M) (e : Link S K δ t k i j)
    (path : Route S C₀ (k,z) (a k) A)
    (x : S.label) (ix : (i,x) ∈ C₀) (hx' : x ∈ j)
    (low : 2*‖S.Q j x-S.Q i x‖ ≤ δ*S.d k)
    (norm : 128*S.r k*‖normal S j x-normal S i x‖ ≤ δ*t k)
    (step : ∀ ⦃y C⦄, (j,x) ∈ C → y ∈ j →
      Span S C (a k) (δ/2*S.d k) (S.Q j x) (S.Q j y)) :
    ∃ C, Route S C (k,z) (a k) (A+δ) ∧ ∀ y ∈ j, (j,y) ∈ C := by
  let C := C₀ ∪ j.image (fun u => (j,u))
  have sub : C₀ ⊆ C := subset_union_left
  have all (y) (my : y ∈ j) : (j,y) ∈ C :=
    mem_union_right _ (mem_image_of_mem _ my)
  have old := path.more (p.pa _ mk) (le_add_of_nonneg_right p.pd.le)
  refine ⟨C,⟨sub path.start,?_,?_,?_,?_⟩,all⟩
  · intro l ml
    rcases mem_union.mp ml with h|h
    · exact path.ok _ h
    obtain ⟨y,my,rfl⟩ := mem_image.mp h
    exact ⟨e.last,my⟩
  · intro l ml
    rcases mem_union.mp ml with h|h
    · exact path.band _ h
    obtain ⟨y,my,rfl⟩ := mem_image.mp h
    exact e.band
  · intro l ml
    rcases mem_union.mp ml with h|h
    · exact old.normal _ h
    obtain ⟨y,my,rfl⟩ := mem_image.mp h
    exact p.move_aim mk e path ix hx' norm my
  intro l ml
  rcases mem_union.mp ml with h|h
  · exact (old.span _ h).enlarge sub
  obtain ⟨y,my,rfl⟩ := mem_image.mp h
  have a₀ := (path.span (i,x) ix).enlarge sub
  have a₁ := Span.same (j:=j) (d:=δ/2*S.d k) (p.pa _ mk) (sub ix) (by linarith only [low])
  have a₂ := step (all _ hx') my
  exact ((a₀.add a₁).add a₂).more (p.pa _ mk) (by dsimp; linarith only [])

end Allowance

end
end Voronoi.Paths
