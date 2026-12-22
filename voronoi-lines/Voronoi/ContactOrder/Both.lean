import Voronoi.ContactOrder.Star
import Voronoi.ContactOrder.Weak
import Voronoi.Exposure.Motion
import Voronoi.Exposure.Angles

/-!
# The two tests for the full marked graph
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k L C h m : ℕ} {R K ε t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}

open Height
variable {f : Edge S} {c o j' : Bool} {g : Frame R3} {O N X Y T : R3} {ρ ξ ζ ω θ : ℝ}
variable {G : TestGraph S 0}
open NearFoot
variable {τ : ℝ}

namespace Coded

variable (u : Coded P H L η) (colors : roles H) (p : transverse P H η c)
  (cap : ∀ e ∈ H, P.D e ≤ 1/10000) (q : Accuracy ξ ω τ ρ ζ)
  (s : 10000*η ≤ ρ) (cuts : Local.AnnularCuts R3 0 n)
include u colors p cap q s cuts

theorem one (many : n+1+Exposure.loss d₀ (Exposure.cap 0) ≤ b) (wide : 8 ≤ K) : one_large P H 1000000000 := by
  rintro f h ⟨e,m,l,d⟩ ⟨w,j,a,y⟩
  have v := u.positive h
  obtain ⟨g,b⟩ := u.scene colors p cap (by linarith only [s,q.small]) h false
  exact b.no_opposite (by linarith only [s,q.small]) cuts many wide j a
    (by linarith only [y,v]) m l (by linarith only [d,v])

theorem twice (r : η ≤ ζ) (many : Tall.count 0 n+1+Exposure.loss d₀ (Exposure.cap 0) ≤ b)
    (gap : 16 ≤ ω*(K/4)) (wide : 80000 ≤ ξ^2*(K/4)) :
    few P H 1000000000 (ρ/100) := by
  intro a U sub same band big
  by_contra! h
  obtain ⟨T,ts,size⟩ := Finset.le_card_iff_exists_subset_card.mp h
  have ne : T.Nonempty := card_pos.mp (by omega)
  obtain ⟨x,l⟩ := ne
  obtain ⟨e,_,_⟩ := mem_image.mp (ts l)
  letI : Nonempty (Edge S) := ⟨e⟩
  choose! pick hit lab using fun x hx => mem_image.mp (ts (show x ∈ T from hx))
  let V := T.image pick
  have small : V.card ≤ 3 := card_image_le.trans (by omega)
  have ss : V ⊆ U := by
    intro w hw
    obtain ⟨j,f,rfl⟩ := mem_image.mp hw
    exact hit _ f
  obtain ⟨f,t,low⟩ := V.exists_min_image P.D ⟨_,mem_image_of_mem pick l⟩
  obtain ⟨g,v⟩ := u.scene colors p cap (by linarith only [s,q.small]) (sub (ss t)) (!a)
  have d := v.star q s r cuts many gap wide V (ss.trans sub) small t
    (fun z hz => by rw [Bool.not_not]; exact same f (ss t) z (ss hz)) low
    (fun z hz => band z (ss hz) f (ss t)) (fun e h => big e (ss h))
  have b : T ⊆ V.image fun e => site e (!a) := fun j y =>
    mem_image.mpr ⟨pick j,mem_image_of_mem pick y,lab j y⟩
  have := (card_le_card b).trans d
  omega

end Coded

theorem checks (d₀ : ℕ) : Checks d₀ := by
  obtain ⟨n,cuts⟩ := RealAlgebra.Context.annular 0
  obtain ⟨ξ,ω,τ,ρ,ζ,q⟩ := NearFoot.accuracy
  have r := q.pr
  have s := q.pz
  let R := max 8 (max (64/ω) (320000/ξ^2))
  refine ⟨n+1+Tall.count 0 n+Exposure.loss d₀ (Exposure.cap 0),R,min ζ (ρ/10000),1/10000,1000000000,ρ/100,
    by omega,(by norm_num : (1:ℝ) ≤ 8).trans (le_max_left _ _),
    by positivity,by norm_num,by norm_num,by positivity,?_⟩
  intro S b L K η H P c many wide tiny u colors p cap
  obtain ⟨l,y⟩ := max_le_iff.mp wide
  obtain ⟨f,g⟩ := max_le_iff.mp y
  obtain ⟨t,z⟩ := le_min_iff.mp tiny
  have h : 10000*η ≤ ρ := by linarith only [z]
  exact ⟨u.one colors p cap q h cuts (by omega) l,
    u.twice colors p cap q h cuts t (by omega)
      (by linarith only [(div_le_iff₀ q.pw).mp f])
      (by linarith only [(div_le_iff₀ (sq_pos_of_pos q.px)).mp g])⟩

theorem weak_tests (d₀ : ℕ) : Test (some d₀) := by
  obtain ⟨V⟩ := Exposure.Flow.motion d₀
  obtain ⟨Z⟩ := Exposure.angles d₀
  exact ((checks d₀).test (single_test d₀)).long_test.test V Z

theorem all_tests : ∀ χ, Test χ
  | none => (weak_tests 0).exact_case
  | some d => weak_tests d

/-- On one interval of radii, all diameters together cost at most
a fixed polynomial in the iterated logarithm per supporting pair. -/
theorem one_range : Bound := (all_tests none).bound

end
end Voronoi.ContactOrder
