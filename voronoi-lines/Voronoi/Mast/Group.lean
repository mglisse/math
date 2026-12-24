import Voronoi.Mast.Length

/-!
# Paying for groups of close observations by the fine records
-/

namespace Voronoi.Mast

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y z : S.label}
variable {N O Z X Y U : R3} {d r c θ τ ε δ σ A B C D E T K M R ρ κ η J L : ℝ}
variable {n l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ}
variable {a t : Finset S.label → ℝ} {I : Finset (Finset S.label)}
open Breadth Paths ShortPairs
variable {e e' : Bool} {B₁ B₂ : Site R3} {D₀ : R3} {α β γ : ℝ}
open Tickets
variable {R₀ : Trio (Finset S.label) S.label}
open SpatialTree Voronoi.Plot
variable {p : Plot.Parameters χ} {o : ℤ}
variable {f : Model S p} {g : Canopy.Net R3}
variable {s : Scene f} {j₀ j₁ : ℤ}
variable {w w' : s.Cell → ℕ} {F n₁ n₂ D₁ D₂ : ℕ}
variable {B₀ : Stations.Data S.label} {π : ℕ → ℕ} {M₀ D₃ : ℕ}
variable {q₁ : Finset S.label → s.Cell} {d₁ : Finset S.label → ℝ}
variable {V : Motion χ}
open Plot.Model
local notation "D₀[" i "]" => Model.diam (S:=S) i
variable {E₀ : Finset (S.label × S.label)} {A₀ : Fin n → E₀ → Finset S.label}
variable {r₀ r₁ : Fin n} {a₀ a₁ : ↥E₀}
open Dial
open Bend (Small reach)

def finish (S : Sample R3 χ) (i : Finset S.label) := S.d i/10^7

theorem long (mi : i ∈ S.M) (x : Small f i) : 10^7*span f i ≤ finish S i := by
  unfold finish
  linarith only [small mi x,pos f mi]

theorem near (mi : i ∈ S.M) (mj : j ∈ S.M) (a : f.R.short i = f.R.short j)
    (u : span f i ≤ finish S i) (v : span f j ≤ finish S i) (e : Bool) :
    10*dist (point f e j) (point f e i) ≤ S.d i := by
  unfold span finish at u v
  obtain ⟨y,z⟩ := max_le_iff.mp u
  obtain ⟨l,r⟩ := max_le_iff.mp v
  linarith only [Dial.movement f e j i,travel mi mj a,y,z,l,r,S.positive_d _ mi]

theorem contact (mi : i ∈ S.M) (mj : j ∈ S.M) (x : Small f i)
    (a : f.R.short i = f.R.short j) (h : s.fine i ≤ s.bottom j) :
    span f j ≤ finish S i := by
  have v := s.within mi mj (s.contains ..) (h.trans (s.chain mj).1)
  change dist (f.pos i) (f.pos j) ≤ 4*(s.fine i).radius at v
  have g : offset f i ≤ span f i := le_max_left ..
  unfold span finish
  apply max_le
  · linarith only [change mi mj a,v,g,small mi x,(s.low mi).1,(s.fine i).pos]
  linarith only [Dial.above s mj h,(s.low mi).1,(s.fine i).pos]

/-- Every record and short pair specify a common point of the
intervals. Disjoint representatives therefore use distinct records. -/
theorem groups {q : Finset S.label → s.Cell} (u : I ⊆ S.M) (x : ∀ i ∈ I, Small f i)
    (all : ∀ i ∈ I, ∀ j ∈ I, f.R.short i = f.R.short j)
    (v : ∀ i ∈ I, s.fine i ≤ q i ∧ q i ≤ s.bottom i) :
    ∃ n ≤ (I.image q).card, ∃ k, Offsets.Groups (span f) (finish S) I (10^7) n k := by
  have t (r) (m : r ∈ I.image q) : (cl I q r).Nonempty := by
    obtain ⟨i,h,rfl⟩ := mem_image.mp m
    exact ⟨i,mem_cl.mpr ⟨h,rfl⟩⟩
  choose! j mem low using fun r m => exists_min_image (cl I q r) (finish S) (t r m)
  have h (i) (mi : i ∈ I) : ∃ a ∈ (I.image q).image (finish S ∘ j),
      span f i ≤ a ∧ a ≤ finish S i := by
    have l := mem_image_of_mem q mi
    obtain ⟨mj,b⟩ := mem_cl.mp (mem _ l)
    refine ⟨_,mem_image_of_mem _ l,contact (s:=s) (u mj) (u mi) (x _ mj) (all _ mj _ mi) ?_,
      low _ l _ (mem_cl.mpr ⟨mi,rfl⟩)⟩
    exact (v _ mj).1.trans (b.le.trans (v _ mi).2)
  obtain ⟨n,d,k,g,_⟩ := Offsets.groups (by norm_num : (1:ℝ) ≤ 10^7)
    (fun _ m => long (u m) (x _ m)) (fun _ m => pos f (u m)) _ h
  exact ⟨n,d.trans card_image_le,k,g⟩

end
end Voronoi.Mast
