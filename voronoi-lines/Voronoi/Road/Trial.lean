import Voronoi.Road.Graph

/-!
# Specializing the local test to the sample budget
-/

namespace Voronoi.Road

open Finset Exponent Exponent.Count Nearest Budget Orders Voronoi.Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j : Finset S.label} {N O Z X Y U : R3} {c δ ε η J L R K T D : ℝ}
variable {b n m q k h : ℕ} {P : Angles χ} {f g x y : ℕ → ℕ} {V : ℕ → Motion χ}
open Breadth Travel
open Synchrony

theorem trial (V : Motion χ) (pack : Spatial.Packing ℝ 10000 n) (p : Net b) (j₀ : ℕ) :
    Trial (χ:=χ) (length (required V n) j₀) (price V b (required V n) j₀) := by
  have d := direct V pack p j₀
  rintro q S T U F ⟨small,cap,A,sep,ok⟩
  choose! σ move using small
  refine d q S U F ⟨cap,A,σ,?_,ok⟩
  intro r l lt i mi j mj x a b
  have v := (sep lt _ mi _ mj).compare _ a b
  exact ⟨v.first,v.last,a,b,move _ v.first _ a _ v⟩

open Tier

theorem trials (a : Current.Profile μ V) :
    ∃ (l : ℕ → ℕ) (g : ℕ → ℕ → ℕ), Rate μ 1 l ∧ Rate μ 2 (fun h => g h h) ∧
      ∀ h, Trial (χ:=χ) (l h) (g h) := by
  obtain ⟨N,pack⟩ := Spatial.packing ℝ 10000
  obtain ⟨b,⟨p⟩⟩ := net
  have q := required_cost a N
  exact ⟨_,fun h => price (V h) b (required (V h) N) (Rates.turns h),
    length_cost q,price_cost a b q,fun h => trial _ pack p _⟩

end
end Voronoi.Road
