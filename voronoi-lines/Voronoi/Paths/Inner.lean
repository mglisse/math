import Voronoi.Paths.Outer

/-!
# The order by radius band inside a spatial group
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
variable {root : Finset S.label → Finset S.label}
variable {x' y' : S.label}

open Ribbon (Schedule)

namespace Plan
variable (p : Plan S K c ε η J a t w tag axis)
include p

theorem radius (d : Scales.Run (χ:=χ) c ε η J n m f)
    (short : ∀ i ∈ S.M, S.d i ≤ (η/100000)*w i)
    (band : ∀ i ∈ S.M, w i ∈ Set.Icc B (2*B))
    (size : ∀ i ∈ S.M, ∀ x ∈ i, ‖S.Q i x‖ ≤ (ε/100000)*B) :
    Schedule S (m+1) (Orders.density (f (levels S.n))) := by
  let r := Timeline.index (S.M.image (Guard.band S)) ∘ Guard.band S
  have g := Timeline.index_strict (S.M.image (Guard.band S))
  refine ⟨r,fun _ l _ a => g.injOn (mem_image_of_mem _ l) (mem_image_of_mem _ a),
    Orders.scalar S.rank_size ?_⟩
  intro b
  let U := fun k => S.M.filter fun i => r i ∈ b.piece k
  refine d _ S t w tag axis ((ε/100000)*B) _ _ _ (p.inner_rules _) U ?_ ?_
  · intro j k e i hi l hl
    obtain ⟨a,d⟩ := mem_filter.mp hi
    obtain ⟨v,u⟩ := mem_filter.mp hl
    exact (g.lt_iff_lt (mem_image_of_mem _ a)
      (mem_image_of_mem _ v)).mp (b.apart e _ d _ u)
  intro x y h k
  obtain ⟨i,l,a⟩ := h k
  have hit : S.Hit i x y := Sample.hit l
  have mi := hit.mem
  have e := Scales.fine p.setup
  refine ⟨i,mem_filter.mpr ⟨mi,a⟩,x,⟨hit,.inl rfl,size _ mi _ hit.left,?_,
    mul_le_mul_of_nonneg_left (band _ mi).1 e.pe.le⟩,?_,?_⟩
  · intro z hz
    exact ((S.L z).sizes (S.X i)).1.trans (size _ mi _ (hit.mem_of hz))
  · exact (short _ mi).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right p.setup.eh (by norm_num)) (p.pos mi).le)
  intro z hz
  exact size _ mi _ (hit.mem_of hz)

theorem translated (d : Scales.Run (χ:=χ) c ε η J n m f)
    (short : ∀ i ∈ S.M, S.d i ≤ (η/100000)*w i)
    (band : ∀ i ∈ S.M, w i ∈ Set.Icc B (2*B))
    (size : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ (ε/100000)*B) :
    Schedule S (m+1) (Orders.density (f (levels S.n))) := by
  obtain ⟨z,g,b⟩ := (p.shift O).radius d
    (fun _ m => (div_one _).le.trans (short _ m)) band
    (fun i a x k => by
      rw [Bundle.translated_foot,← dist_eq_norm]
      exact size _ a _ k)
  have e (i) : Guard.band (S.inUnits O one_pos) i = Guard.band S i :=
    congrArg Dyadic.idx (div_one (S.r i))
  refine ⟨z,?_,b⟩
  intro i l j a h
  exact (e i).symm.trans ((g i l j a h).trans (e j))

end Plan

end
end Voronoi.Paths
