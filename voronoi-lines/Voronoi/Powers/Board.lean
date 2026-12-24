import Voronoi.Powers.Change
import Voronoi.Returns.Relay
import Voronoi.Rising.Units

/-!
# Using the contact itself to measure the turn
-/

namespace Voronoi.Powers

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F G : S.label → S.label → Prop}
variable {a t : Finset S.label → ℝ}
open Breadth Paths
open Precision
variable {D₁ : Finset S.label → ℝ} {L₁ : Finset S.label → S.label → S.label → ℝ}
variable {b₀' : Finset S.label → ℕ} {r₀ s₀ : ℕ} {T₀ U₀ : Finset S.label}
open Stations
variable {B₀ : Stations.Data S.label} {I : Finset (Finset S.label)} {f : ℕ → ℕ}
variable {u₀ v₀ : Bool} {A₀ : Fin n → S.label → S.label → Finset S.label}

/-- The upper scale is set by the whole mark. The lower scale can depend
on the tested edge. The return implication is the only link between them
required by the station argument. -/
structure Plan (S : Sample R3 χ) (D₁ : Finset S.label → ℝ)
    (L₁ : Finset S.label → S.label → S.label → ℝ) (t : Finset S.label → ℝ) : Prop where
  high : ∀ ⦃i⦄, i ∈ S.M → 10^25*t i ≤ D₁ i
  short : ∀ ⦃i x y⦄, S.Hit i x y → L₁ i x y ≤ S.d i
  symm : ∀ i x y, L₁ i x y = L₁ i y x
  grow : ∀ ⦃i j x y⦄, S.Hit i x y → S.Hit j x y → ‖S.Q j x-S.Q i x‖ ≤ S.d i →
    D₁ i ≤ L₁ j x y → 10^16*S.d i ≤ ShortPairs.length S j x y

theorem Bounds.plan (h : Bounds S m b₀') (p : Measurements S a t) :
    Plan S (top S m b₀') (fun i _ _ => S.d i) t := by
  refine ⟨fun _ l => (h.high p l).le,fun _ _ _ _ => le_rfl,fun _ _ _ => rfl,?_⟩
  intro i j x y e l near far
  linarith only [h.grow p e l near far,S.positive_d _ e.mem]

theorem Plan.shift (h : Plan S D₁ L₁ t) (O : R3) :
    Plan (S.inUnits O one_pos) D₁ L₁ t := by
  refine ⟨h.high,fun i x y e => ?_,h.symm,?_⟩
  · rw [Chords.moved_d]
    exact h.short (i:=i) (x:=x) (y:=y) ⟨e.mem,e.left,e.right,e.ne⟩
  intro i j x y e l near far
  rw [Chords.moved_d,Clusters.moved_len]
  rw [Chords.moved_d,Bundle.translated_foot,Bundle.translated_foot,sub_sub_sub_cancel_right] at near
  exact h.grow ⟨e.mem,e.left,e.right,e.ne⟩ ⟨l.mem,l.left,l.right,l.ne⟩ near far

structure Ready (S : Sample R3 χ) (D₁ : Finset S.label → ℝ)
    (L₁ : Finset S.label → S.label → S.label → ℝ) (c ε η J : ℝ)
    (a t : Finset S.label → ℝ) (B : Stations.Data S.label) : Prop where
  board : Board S c ε η J B
  measured : Measurements S a t
  limits : Plan S D₁ L₁ t
  size : B.size = S.d
  diam : B.diam = S.d
  length : B.length = t
  time : B.time = t

theorem prepare (p : Rising.Units P c ε η J 1) (g : Paths.Group S c J a t)
    (h : Plan S D₁ L₁ t) : ∃ B, Ready S D₁ L₁ c ε η J a t B := by
  obtain ⟨b,hb⟩ := Stations.caps g.dir g.cap p.narrow
  choose! code hit using fun i mi x hx => Returns.signs g p.tiny hb (i:=i) mi (x:=x) hx
  let B : Stations.Data S.label := ⟨S.d,S.d,t,t,code,b⟩
  have high (i) (mi : i ∈ S.M) : S.d i ≤ t i := diameter_le g.toMeasurements mi
  refine ⟨B,⟨p.toSetup,p.large,g.dir,g.cap,hb,g.bands,fun _ _ => le_rfl,
    fun _ _ => le_rfl,high,high,fun _ _ => le_rfl,fun _ mi => p.thin g mi,?_⟩,
    g.toMeasurements,h,rfl,rfl,rfl,rfl⟩
  exact fun i mi x hx => hit i mi x hx

theorem translated (p : Measurements S a t) (O : R3) :
    Measurements (S.inUnits O one_pos) a t := by
  refine ⟨p.pa,p.pt,fun i m => (Chords.moved_d S O i).trans (p.size i m),?_⟩
  intro i m
  rw [Chords.moved_d]
  obtain ⟨⟨x,h,y,l,d⟩,b⟩ := p.band i m
  refine ⟨⟨x,h,y,l,?_⟩,?_⟩
  · change _ ≤ ‖ShortPairs.side (S.inUnits O one_pos) i x y‖
    rw [Clusters.moved_side]
    exact d
  intro x h y l
  change ‖ShortPairs.side (S.inUnits O one_pos) i x y‖ ≤ _
  rw [Clusters.moved_side]
  exact b x h y l

namespace Ready

variable (p : Ready S D₁ L₁ c ε η J a t B₀)
include p

theorem shift (O : R3) : Ready (S.inUnits O one_pos) D₁ L₁ c ε η J a t B₀ := by
  have e : S.d = (S.inUnits O one_pos).d := funext fun _ => (div_one _).symm
  exact ⟨p.board.shift O,translated p.measured O,p.limits.shift O,p.size.trans e,
    p.diam.trans e,p.length,p.time⟩

theorem predict (mi : i ∈ S.M) (mx : x ∈ i) (e : B₀.code i x = u₀) :
    Returns.Predicts S B₀.frame t i x u₀ := by
  have z := p.board.answer _ mi _ mx
  rw [e,p.diam,p.time,p.length] at z
  exact z

end Ready

end
end Voronoi.Powers
