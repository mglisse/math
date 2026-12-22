import Voronoi.ContactOrder.Words
import Voronoi.Exponent.TallDecomposition

/-!
# The local estimate with no third specified contact
-/

namespace Voronoi.ContactOrder

open Finset Exponent Exponent.Count Nearest Budget
open scoped Classical
noncomputable section

variable {d₀ : ℕ}
variable {S : Sample R3 (some d₀)} {i j l : Finset S.label} {x y : S.label}
variable {b n k q L C h m : ℕ} {R K ε s t d r δ η : ℝ}
open Endpoint Timeline
variable {H F : Finset (Edge S)} {e w z : Edge S} {a : Bool} {P : ListData S b K} {k' : Fin b}
open Height
variable {B : Scale R3} {X Y N T : R3}

theorem components (t : dist (details P w) (details P e) ≤ δ) (a : Bool) :
    ‖P.Q w a-P.Q e a‖ ≤ δ ∧ ‖P.N w a-P.N e a‖ ≤ δ := by
  rw [Prod.dist_eq,max_le_iff] at t
  rw [← max_le_iff,← P.data_dist]
  cases a
  · exact t.1
  · exact t.2

theorem Far.grouped (u : Far P H L η) (s : single P H)
    (pk : Spatial.Packing Full (40/δ+1) n) (p : 0 < δ)
    (cap : 1000*δ ≤ 1) (room : 2000*η ≤ δ) (width : 8 ≤ (1000*δ)^2*(K/3000))
    (pack : Spatial.Packing R3 (1+1) q)
    (pay : ∀ F ⊆ H, ∀ B, Patch P F L η B δ → Cheap F C) :
    Cheap H (C*(2*(q*2))*(2*(n*2))) := by
  obtain ⟨d,r,m⟩ := s
  refine boxes (f:=details P) (mul_pos p r) pk ?_ ?_
  · rw [← mul_assoc,div_mul_cancel₀ _ p.ne']
    exact u.local_data m
  rintro F t ⟨e,h⟩ a
  have large : 4*d ≤ P.D e := (m _ (t h)).1
  let B : Scale R3 :=
    ⟨P.N e false,u.unit (t h) false,d,r,by linarith only [large,u.chord (t h)]⟩
  have narrow : Narrow P F L η B := by
    refine ⟨u.sub t,fun w l => (m w (t l)).1,fun w l => (m w (t l)).2,?_⟩
    intro w l c
    change ‖P.N w c-P.N e false‖ ≤ 9*d
    have q := (components (a w l e h) false).2
    have d1 := mul_le_mul_of_nonneg_right cap r.le
    have g : ‖P.N w c-P.N w false‖ ≤ P.D w := by
      cases c
      · rw [sub_self,norm_zero]; exact (u.positive (t l)).le
      · exact u.across (t l) true
    linarith only [g,(m _ (t l)).2,q,d1,r,
      norm_sub_le_norm_sub_add_norm_sub (P.N w c) (P.N w false) (P.N e false)]
  refine narrow.group pack ?_
  intro U v _ x
  exact pay U (v.trans t) B ⟨narrow.sub v,cap,room,width,
    fun c _ l _ k => (components (a _ (v k) _ (v l)) c).1,x⟩

def SingleTest (d₀ : ℕ) :=
  ∃ (m C : ℕ) (R σ : ℝ), 0 < m ∧ 1 ≤ R ∧ 0 < σ ∧
    ∀ {S : Sample R3 (some d₀)} {b L : ℕ} {K η : ℝ} {H : Finset (Edge S)} {P : ListData S b K},
      m ≤ b → R ≤ K → η ≤ σ → Far P H L η → roles H → single P H → Cheap H (L*C)

open Log Local

theorem single_test (d₀ : ℕ) : SingleTest d₀ := by
  obtain ⟨D,cuts⟩ := RealAlgebra.Context.annular 0
  obtain ⟨ε,test⟩ := Distant.uniform cuts (by norm_num : (1:ℝ) ≤ 10000+1)
  let δ := ε/2000
  have p := test.pos
  have t : 0 < δ := by unfold δ; positivity
  have e : ε = 2000*δ := by unfold δ; ring
  have h : Distant.FarTest R3 0 D (10000+1) (2000*δ) := e ▸ test
  obtain ⟨n,pk⟩ := Spatial.packing Full (40/δ+1)
  obtain ⟨q,pack⟩ := Spatial.packing R3 (1+1)
  obtain ⟨z,c,size⟩ := mesh R3 1 t
  let m := Middle.layers (Exposure.charge 0 D d₀)
  let r := Fintype.card (Fin z)*m+1
  let C := Orders.density (Display.cost (m+1))*(2*(Fintype.card (Fin z))^r)*
    (2*(q*2))*(2*(n*2))
  refine ⟨r,C,max 1 (24000/(1000*δ)^2),δ/2000,Nat.succ_pos _,le_max_left _ _,
    by positivity,?_⟩
  intro S b L K η H P many high near u g s
  let f : Fin r ↪o Fin b := OrderEmbedding.ofStrictMono
    (fun k : Fin r => k.castLE many) (fun _ _ l => l)
  have w : 8 ≤ (1000*δ)^2*(K/3000) := by
    linarith only [(div_le_iff₀ (by positivity)).mp ((max_le_iff.mp high).2)]
  unfold C
  rw [← mul_assoc L,← mul_assoc L,← mul_assoc L]
  refine (u.pick (Nat.succ_pos _) f).grouped s pk t (by linarith only [t,h.small])
    (by linarith only [near]) w pack ?_
  intro F sub B d
  exact d.grouped (g.sub sub) h (Nat.le_succ m) size (Nat.lt_succ_self _)

end
end Voronoi.ContactOrder
