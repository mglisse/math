import Voronoi.Falling.Join

/-!
# One group per rank in an interval order
-/

namespace Voronoi.Falling

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v z z' x' y' : S.label}
variable {N O Z X Y U V Q W : R3} {d r s c θ τ ε δ σ A B C D E H T K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ m : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {a t h w p g : Finset S.label → ℝ}
variable {f : ℕ → ℕ} {root : Finset S.label → Finset S.label}
open Breadth Paths
variable {tag : Keys S n} {axis : Fin n → R3}

def threshold (P : Angles χ) := 1000000*Width.cut (P.atQ 0)

theorem threshold_pos (P : Angles χ) : 0 < threshold P := by unfold threshold; linarith only [Width.pos_cut (P.atQ 0)]

def left (P : Angles χ) (S : Sample R3 χ) (i : Finset S.label) :=
  2*threshold P*(2:ℝ)^Dyadic.idx (S.d i)

theorem ends (P : Angles χ) (mi : i ∈ S.M) :
    threshold P*S.d i ≤ left P S i ∧ left P S i ≤ 2*threshold P*S.d i := by
  obtain ⟨l,u⟩ := Dyadic.band (S.positive_d _ mi) rfl
  have p := threshold_pos P
  unfold left
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left u p.le],mul_le_mul_of_nonneg_left l
    (by positivity)⟩

structure Arranged (P : Angles χ) (S : Sample R3 χ) (c ε η J δ : ℝ)
    (a t h : Finset S.label → ℝ) : Prop extends Rows S c ε η J a t h where
  pd : 0 < δ
  low : δ ≤ η
  faces : ∃ U, Travel.Cap S U
  strict : ∀ i ∈ S.M, left P S i < t i
  row : ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.idx (S.d i) < Dyadic.idx (S.d j) →
    1000000*S.d i ≤ δ*S.d j ∧ t i ≤ t j ∧ cost η J*left P S i ≤ δ*S.d j

namespace Arranged
variable {r₀ : Finset S.label → ℕ}
variable (b : Arranged P S c ε η J δ a t h) (e : Intervals S.M (left P S) t r₀)

include e in
theorem rows (mi : i ∈ S.M) (mj : j ∈ S.M) (l : r₀ i < r₀ j) :
    Dyadic.idx (S.d i) < Dyadic.idx (S.d j) := by
  by_contra! deny
  have z := threshold_pos P
  exact (e.grows mi mj l).not_ge (mul_le_mul_of_nonneg_left
    (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) deny) (by positivity : 0 ≤ 2*threshold P))

/-- It suffices to compare pressure to diameter across four distinct
diameter rows. The middle two intervals witness a gap. -/
def Across (P : Angles χ) (S : Sample R3 χ) (t : Finset S.label → ℝ) (C δ : ℝ) :=
  ∀ i ∈ S.M, ∀ u ∈ S.M, ∀ k ∈ S.M, ∀ j ∈ S.M,
    Dyadic.idx (S.d i) < Dyadic.idx (S.d u) → t u ≤ left P S k →
    Dyadic.idx (S.d k) < Dyadic.idx (S.d j) → t k ≤ left P S j → C*t i ≤ δ*S.d j

theorem across (pk : 0 < K) (pc : 0 < C)
    (w : ∀ i ∈ S.M, ∀ j ∈ S.M, Dyadic.idx (S.d i) < Dyadic.idx (S.d j) →
      t i ≤ K*t j ∧ C*K*left P S i ≤ δ*S.d j) : Across P S t C δ := by
  intro i mi v mv k mk j mj e l h _
  have g := mul_le_mul_of_nonneg_left l pk.le
  exact (mul_le_mul_of_nonneg_left ((w _ mi _ mv e).1.trans g) pc.le).trans
    ((mul_assoc ..).ge.trans (w _ mk _ mj h).2)

theorem by_pressure (strict : ∀ i ∈ S.M, left P S i < t i)
    (faces : ∃ U, Travel.Cap S U) (w : Across P S t C δ) :
    ∃ r : Finset S.label → Fin 3, ∀ x ∈ S.M, ∃ g,
      Windows.Sized P (S.piece r x) t g ∧
      ∀ i ∈ (S.piece r x).M, ∀ j ∈ (S.piece r x).M, g i < g j → C*t i ≤ δ*S.d j := by
  obtain ⟨s,e⟩ := intervals strict
  obtain ⟨q,v,small⟩ := Windows.extreme S (fun i => (s i : ℝ)) (fun i => -t i)
  let r := fun i => (⟨s i % 3,by omega⟩ : Fin 3)
  have same (i) (mi : i ∈ S.M) : s (q i) = s i := by exact_mod_cast v.band _ mi
  have low (i) (mi : i ∈ S.M) : t (q i) ≤ t i := neg_le_neg_iff.mp (small _ mi)
  have high (i) (mi : i ∈ S.M) : left P S i ≤ t (q i) := by
    by_contra! deny
    exact (e.rise _ (v.mem _ mi) _ mi deny.le).ne (same _ mi)
  refine ⟨r,?_⟩
  intro x _
  have sub : (S.piece r x).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  obtain ⟨U,cap⟩ := faces
  refine ⟨t ∘ q,⟨fun _ m => low _ (sub m),fun _ m => (ends P (sub m)).1.trans (high _ (sub m)),
    U,cap.unit,fun _ m => cap.near _ (sub m)⟩,?_⟩
  intro i mi j mj lt
  change t (q i) < t (q j) at lt
  have u : s i < s j := by
    by_contra! deny
    rcases deny.eq_or_lt with l|l
    · have eq := v.same _ (sub mj) _ (sub mi) (by exact_mod_cast l)
      exact lt.ne (congrArg t eq.symm)
    obtain ⟨k,mk,z,d⟩ := e.earlier (sub mi) l
    have eq := v.same _ (sub mj) _ mk (by exact_mod_cast z.symm)
    exact lt.not_ge ((congrArg t eq).trans_le ((low _ mk).trans (d.trans (high _ (sub mi)))))
  have f : s i % 3 = s j % 3 := congrArg Fin.val
    ((mem_fiber.mp mi).2.trans (mem_fiber.mp mj).2.symm)
  obtain ⟨k,mk,t₁,v⟩ := e.prev _ (sub mj) (by omega)
  obtain ⟨a,ma,t₂,g⟩ := e.prev _ mk (by omega)
  exact w _ (sub mi) _ ma _ mk _ (sub mj) (rows e (sub mi) ma (by omega)) t₂
    (rows e mk (sub mj) (by omega)) t₁

include b in
theorem group :
    ∃ r : Finset S.label → Fin 3, ∀ i ∈ S.M, ∃ g,
      Groups (S.piece r i) c ε η J δ a t h g ∧ Windows.Sized P (S.piece r i) t g := by
  have q : Across P S t (cost η J) δ := across one_pos (cost_pos b.setup) <| by
    intro i mi j mj e
    simpa only [one_mul,mul_one] using (b.row i mi j mj e).2
  obtain ⟨r,n⟩ := by_pressure b.strict b.faces q
  refine ⟨r,?_⟩
  intro x mx
  have sub : (S.piece r x).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  obtain ⟨g,f,cross⟩ := n x mx
  refine ⟨g,⟨b.toRows.sub sub,b.pd,b.low,?_,cross⟩,f⟩
  intro i mi j mj l
  exact (b.row _ (sub mi) _ (sub mj) (Plateaus.bands (S.positive_d _ (sub mi)) l)).1

end Arranged

end
end Voronoi.Falling
