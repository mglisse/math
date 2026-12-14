import Voronoi.Exponent.NearPressure

/-!
# The two possible orders for centers close to the axis

All feet large implies direct use of the lifted test in diameter
order. Otherwise switch to height order. The latter uses both the
lifted and the angular tests, with the angular direction increasing.
-/

namespace Voronoi.Exponent.Nearest

open Finset Count Polar
open scoped Classical

variable {χ : Option ℕ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {q D : ℕ} {S : Sample E χ} {C H γ K c : ℝ} {N : E}
variable {p : Test E q χ}

def DiameterBand (C H : ℝ) (S : Sample E χ) := Along C H S ∧ OneBand S.M S.d
def ByAxis (C H c : ℝ) (S : Sample E χ) :=
  SmallDiameter H S ∧ ∃ N, Axis S N C ∧ CloseAxis S N c
def HeightBand (C H c γ : ℝ) (S : Sample E χ) :=
  SmallDiameter H S ∧ SomeSmall S γ ∧
  ∃ N, Axis S N C ∧ CloseAxis S N c ∧ OneBand S.M (S.Z N)
def AllLarge (γ : ℝ) (S : Sample E χ) := ∀ i ∈ S.M, ∀ x ∈ i, γ*S.d i ≤ ‖S.Q i x‖

namespace ByAxis

theorem data (p : Test E q χ) (a : Axis S N C) (big : 201 ≤ C)
    (sm : SmallDiameter H S) (large : 2*C ≤ H) (hcap : 2*C ≤ p.δ*H)
    (near : CloseAxis S N c) (tiny : c ≤ 1/100)
    (foot : SomeSmall S γ) (cut : 100*20100*γ ≤ 1)
    (pk : 20100 ≤ K) (enough : 2080*(3*C^2)^2 ≤ p.δ^2*K) :
    Flags.Data S (S.Z N) p K 9 (1/100) N true (fun _ _ => True) := by
  have cmp (i) (hi : i ∈ S.M) (j) (g : K*S.Z N i < S.Z N j) :
      20100*S.Z N i ≤ S.Z N j :=
    (mul_le_mul_of_nonneg_right pk (a.alt hi).le).trans g.le
  have high (i) (hi : i ∈ S.M) (j) (g : K*S.Z N i < S.Z N j) :
      2*S.Z N i ≤ S.Z N j :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 20100) (a.alt hi).le).trans (cmp i hi j g)
  refine ⟨a.unit,sm.1,by norm_num,by norm_num,?_,?_,?_⟩
  · intro i hi j hj gap
    have d := a.grow near tiny foot (by norm_num : (2:ℝ) ≤ 20100) cut hi hj (cmp i hi j gap)
    linarith only [d]
  · intro i hi j hj gap x y _ b low
    have h := high i hi j gap
    rcases low with l|l
    · exact (a.view_gain near tiny hi hj h b.left (by linarith only [l])).1
    · exact (a.view_gain near tiny hi hj h b.right (by linarith only [l])).1
  · intro i hi j hj gap x y _ e b low
    have h := high i hi j gap
    have good {x y : S.label} (e : S.Hit i x y) (b : S.Hit j x y)
        (l : ‖S.Q j x‖ < 1/100*S.d i) : Witness S N p.δ j x y := by
      have z : ‖S.Q j x‖ ≤ S.d i/100 := by linarith only [l]
      have g := (a.view_gain near tiny hi hj h b.left z).2
      obtain ⟨w,r⟩ := a.endpoint_bound (by linarith only [big]) p.pos enough e b
        (by linarith only [pk]) gap.le z g
      exact ⟨b,a.alt hj,w,a.cap sm large p.pos hcap hj,r⟩
    exact low.elim (good e b) (fun l => (good e.symm b.symm l).symm)

theorem height (seed : Frame E) (comp : LiftedSlice.Uniform E q D)
    (p : Test E q) (big : 201 ≤ C) (large : 2*C ≤ H) (hcap : 2*C ≤ p.δ*H)
    (tiny : c ≤ 1/100) (cut : 100*20100*γ ≤ 1)
    (next : Solved (HeightBand C H c γ) q (E:=E)) :
    Solved (fun S : Sample E => ByAxis C H c S ∧ SomeSmall S γ) q := by
  let K := max 20100 (2080*(3*C^2)^2/p.δ^2)
  have enough : 2080*(3*C^2)^2 ≤ p.δ^2*K :=
    (div_le_iff₀' (pow_pos p.pos 2)).mp (le_max_right _ _)
  obtain ⟨k,pk,step⟩ := Flags.length_exists p (by norm_num : (1:ℝ) < 9)
  let n := LiftedSlice.length q D
  let m := p.b*k
  refine next.bands K (Flags.count n m) (Flags.cost n m p.l) ?_
  rintro S ⟨⟨sm,N,a,near⟩,foot⟩
  have t := data p a big sm large hcap near tiny foot cut (le_max_left _ _) enough
  exact ⟨S.Z N,fun _ hi => a.alt hi,fun A => Flags.whole A t seed comp le_rfl pk le_rfl step,
    fun _ sub band => represents ⟨sm.sub sub,foot.sub sub,N,a.sub sub,near.sub sub,band⟩⟩

theorem diameter (seed : Frame E) (comp : LiftedSlice.Uniform E q D)
    (pos : 0 < γ) (g : γ ≤ 201)
    (next : Solved (DiameterBand C H) q (E:=E)) :
    Solved (fun S : Sample E => ByAxis C H c S ∧ AllLarge γ S) q := by
  let n := LiftedSlice.length q D
  refine next.bands (201/γ) n (LiftedSlice.cost n) ?_
  rintro S ⟨⟨sm,N,a,_⟩,large⟩
  refine ⟨S.d,S.positive_d,?_,fun _ sub band =>
    represents ⟨⟨sm.sub sub,N,a.sub sub⟩,band⟩⟩
  intro A
  refine (A.progress seed comp le_rfl pos (by norm_num : (0:ℝ) < 201) g
    (by rw [mul_div_cancel₀ _ pos.ne']) ?_).grow (Nat.le_mul_of_pos_right _ (Budget.levels_pos _))
  intro x y g t
  obtain ⟨i,hi,m⟩ := g t
  exact ⟨i,hi,m,fun _ e => ⟨large _ m.mem _ (m.mem_of e),sm.1 _ m.mem _ (m.mem_of e)⟩⟩

theorem solve (seed : Frame E) (comp : LiftedSlice.Uniform E q D)
    (p : Test E q) (big : 201 ≤ C) (large : 2*C ≤ H) (hcap : 2*C ≤ p.δ*H)
    (tiny : c ≤ 1/100) (pos : 0 < γ) (cut : 100*20100*γ ≤ 1)
    (diam : Solved (DiameterBand C H) q (E:=E))
    (ht : Solved (HeightBand C H c γ) q (E:=E)) :
    Solved (ByAxis C H c) q (E:=E) := by
  have one := height seed comp p big large hcap tiny cut ht
  have two := diameter (c:=c) seed comp pos (by linarith only [cut]) diam
  refine one.dichotomy two ?_
  rintro S ⟨sm,N,a,near⟩
  let P := fun i => ∃ x ∈ i, ‖S.Q i x‖ ≤ γ*S.d i
  let f := fun i => decide (P i)
  refine ⟨f,?_⟩
  intro i _
  have sub : (S.piece f i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  have eq (j) (h : j ∈ (S.piece f i).M) : f j = f i := (mem_fiber.mp h).2
  have v : ByAxis C H c (S.piece f i) :=
    ⟨sm.sub sub,N,a.sub sub,near.sub sub⟩
  by_cases z : P i
  · exact .inl ⟨v,fun j hj => of_decide_eq_true ((eq j hj).trans (decide_eq_true z))⟩
  · refine .inr ⟨v,?_⟩
    intro j hj x hx
    have w : ¬ P j := of_decide_eq_false ((eq j hj).trans (decide_eq_false z))
    exact (lt_of_not_ge (fun e => w ⟨x,hx,e⟩)).le

end ByAxis
end Voronoi.Exponent.Nearest
