import Voronoi.Descent.Tasks

/-!
# Within a terminal spatial group, order by radius band
-/

namespace Voronoi.Descent

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y : S.label}
variable {N O Z X Y U V Q W : R3} {b d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {N₀ : ℕ}
variable {z z' : S.label}
open Breadth
variable {t a : Finset S.label → ℝ}
variable {m l₀' : ℕ}

open Travel Paths
variable {H₀ ℓ α β γ : ℝ} {w₀ w₁ : Finset S.label → ℝ}
variable {Q₀ : Finset S.label → R3}
variable {F₀ : Finset (Finset S.label)}

variable {G : S.label → S.label → Prop}
variable {sign : Finset S.label → S.label → Bool}
variable {R₀ : R3}

theorem Plan.radius (p : Plan S c ε η J K U w sign) (test : Direct (χ:=χ) (n+1) f)
    (band : ∀ i ∈ S.M, w i ∈ Set.Icc D (2*D))
    (size : ∀ i ∈ S.M, ∀ x ∈ i, dist (S.Q i x) O ≤ ε*D) :
    Ribbon.Schedule S (n+1) (Orders.density (f (levels S.n))) := by
  let r := Timeline.index (S.M.image (Guard.band S)) ∘ Guard.band S
  let g := Timeline.index_strict (S.M.image (Guard.band S))
  refine ⟨r,fun _ l _ a => g.injOn (mem_image_of_mem _ l) (mem_image_of_mem _ a),
    Orders.scalar S.rank_size ?_⟩
  intro v
  let A := fun k => S.M.filter fun i => r i ∈ v.piece k
  refine test _ S U _ ⟨p.cap,A,sign,?_,?_⟩
  · intro l t lt i mi j mj x a b
    obtain ⟨e,z⟩ := mem_filter.mp mi
    obtain ⟨h,z'⟩ := mem_filter.mp mj
    have d := (g.lt_iff_lt (mem_image_of_mem _ e)
      (mem_image_of_mem _ h)).mp (v.apart lt _ z _ z')
    have f : ε*D ≤ ε*w i := mul_le_mul_of_nonneg_left (band _ e).1 p.setup.pe.le
    refine p.move e h d a b (p.near f ?_ e)
    linarith only [size _ e _ a,size _ h _ b,dist_triangle_right (S.Q i x) (S.Q j x) O,
      dist_nonneg (x:=S.Q i x) (y:=O)]
  intro x y g k
  obtain ⟨i,l,a⟩ := g k
  have hit : S.Hit i x y := Sample.hit l
  exact ⟨i,mem_filter.mpr ⟨hit.mem,a⟩,hit⟩

def Prepared (c ε η J K : ℝ) (S : Sample R3 χ) := ∃ U w sign, Plan S c ε η J K U w sign

theorem prepared (V : Motion χ) (p : Setup c ε η J) (K : ℝ) :
    Guard.Bound (χ:=χ) (Prepared c ε η J K) := by
  obtain ⟨n,f,h,test⟩ := direct V
  obtain ⟨M,u⟩ := spacing 4 p.pe
  obtain ⟨l,cut⟩ := smaller_balls (χ:=χ) R3 p
  refine Ribbon.spatial_radius R3 V (a:=steps V (reserve n)) (b:=n+1) (m:=l) (R:=M)
    (price_slow V (slow n h)) h.density ?_
  rintro S ⟨U,w,sign,v⟩
  refine ⟨id,w,v.tasks V test u,?_⟩
  intro F sub Z band fit
  refine cut (S.within F sub) w id Z (ordinary _) (fun _ m => v.short _ (sub m)) band fit ?_
  intro I a O D _ b near
  exact ((v.sub sub).sub a).radius (O:=O) test b near

end
end Voronoi.Descent
