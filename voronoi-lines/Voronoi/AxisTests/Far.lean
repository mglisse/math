import Voronoi.AxisTests.Flags

/-!
# The off-axis test with directions in one patch
-/

namespace Voronoi.AxisTests

open Finset Exponent Exponent.Count Nearest Budget Orders Short
open scoped Classical
noncomputable section

variable {μ : Tier.Basis}
variable {χ : Option ℕ} {S : Sample R3 χ} {P : Angles χ} {V : ℕ → Motion χ}
variable {q k b m h n : ℕ} {J K γ ρ η δ R H c C A B M : ℝ}
variable {x y f g : ℕ → ℕ} {u v : ℕ → ℕ → ℕ}
variable {T U W : Sample R3 χ → Prop}
open Tier Transverse
attribute [local instance] Exposure.geometry
open Trials
variable {τ : ℝ}

theorem far (pv : Current.Profile μ V) (pz : Rate μ 0 P.labels) (big : 201 ≤ C) (large : 2*C ≤ H)
    (hcap0 : 2*C ≤ (P.atQ 0).δ*H)
    (pc : 0 < c) (pk : 0 < τ) (sk : τ ≤ 1) (rate : 100*C*τ = 1)
    (tiny0 : η ≤ (P.atQ 0).δ*c) (size : η ≤ 1) (M : Log.Arc.Family R3 C c η χ) :
    Plain μ (χ:=χ) (OffAxis.Prepared C H c τ) := by
  have pC : 0 < C := by linarith only [big]
  have r : 1 < 1+τ/(C+1) := lt_add_of_pos_right _ (by positivity)
  obtain ⟨w,pw,grow⟩ := Flags.length_exists (P.atQ 0) r
  let m := P.b*w
  let gap := max (max (4*C^2/(τ*c)) (201/(τ/16))) (max M.K (100*201/M.δ))
  have len := ((flag_length pv m).add pv.need).add (.const M.b)
  have pay := (fee_bound pv pz m).add ((pv.cap (fun h => (V h).need)).add (.const M.l))
  refine Plain.classify η ?_ (fun _ s _ sub => s.sub sub)
  refine Plain.classify M.δ ?_ (fun _ s _ sub => ⟨s.1.sub sub,s.2.sub sub⟩)
  refine ⟨gap,_,fun h l => fee P (V h) m l + ((V h).price (V h).need l + M.l),len,pay,?_⟩
  rintro h q S ⟨⟨⟨sm,N,dir,A,a,t⟩,one⟩,two⟩
  let V := V h
  let n := V.need
  let mix := M.atQ q
  let p := P.atQ q
  have hcap : 2*C ≤ p.δ*H := hcap0
  have tiny : η ≤ p.δ*c := tiny0
  let K := max (max (4*C^2/(τ*c)) (201/(τ/16))) (max mix.K (100*201/mix.δ))
  have step : 4*C^2 ≤ τ*c*K := (div_le_iff₀' (by positivity : 0 < τ*c)).mp
    ((le_max_left _ _).trans (le_max_left _ _))
  have adv : 201 ≤ τ/16*K := (div_le_iff₀' (by positivity : 0 < τ/16)).mp
    ((le_max_right _ _).trans (le_max_left _ _))
  have gap : mix.K ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have gr : 100*201 ≤ mix.δ*K := (div_le_iff₀' mix.pos).mp
    ((le_max_right _ _).trans (le_max_right _ _))
  let b := 2*Flags.count n m + n + mix.b
  intro B
  have t₁ : 2*Flags.count n m ≤ b := by unfold b; omega
  have t₂ : n ≤ b := by unfold b; omega
  have t₃ : mix.b ≤ b := by unfold b; omega
  have small := flags V P (B.take t₁ le_rfl)
    (OffAxis.data p A big sm large hcap a pc t pk sk rate step adv tiny) (by linarith only [sk]) le_rfl pw le_rfl
      grow
  have both : Sparse univ (fun x y => (Huge S mix.δ x ∧ Huge S mix.δ y) ∧
      (B.take t₂ le_rfl).record x y) q (V.price n (levels S.n)) := by
    refine (B.take t₂ le_rfl).progress_with (V.test q) le_rfl mix.pos (by norm_num : (0:ℝ) < 201)
      (by linarith only [mix.small,size]) gr ?_
    intro x y g v
    obtain ⟨i,hi,z⟩ := g.2 v
    refine ⟨i,hi,z,?_⟩
    intro u hu
    have d : Huge S mix.δ u :=
      hu.elim (fun e => e.symm ▸ g.1.1) (fun e => e.symm ▸ g.1.2)
    exact ⟨d i z.mem (z.mem_of hu),sm.1 i z.mem u (z.mem_of hu)⟩
  have mixed := M.cover q S N A a (B.take t₃ gap)
  refine (small.union (both.union mixed)).reorder ?_
  intro x y g
  rcases one.split two mix.small x y with h|h|h|h
  · exact .inl (.inl ⟨h,g.take t₁ le_rfl⟩)
  · exact .inl (.inr (.inl ⟨h,g.take t₂ le_rfl⟩))
  · exact .inl (.inr (.inr ⟨h,g.take t₃ gap⟩))
  · exact .inr (.inr (.inr ⟨h,g.flip.take t₃ gap⟩))

end
end Voronoi.AxisTests
