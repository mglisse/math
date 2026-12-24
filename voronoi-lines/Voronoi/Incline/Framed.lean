import Voronoi.Incline.Bands

/-!
# Counting one bundle on one side
-/

namespace Voronoi.Incline

open Finset Exponent Departure
open scoped Classical
noncomputable section

variable {ι : Type} {a b c d i j k : ι} {V : Finset ι} {E : Finset (ι × ι)}
variable {f g : Frame R3} {L S : ι → Site R3} {Z : ι → R3} {h : Site R3}
variable {n m q l : ℕ} {l₀ z₀ : Fin n → ℝ} {e : Fin m ↪o Fin n}
variable {s t x y r w A H K B D U R M ε δ θ η ρ σ α β τ γ : ℝ}
variable {X Y O Q N T W p u v z : R3}
variable {C : Gauge} {k₀ : Fin n}

open Exponent.Count

def Separate (V : Finset ι) (L : ι → Site R3) :=
  ∀ ⦃i j⦄, i ∈ V → j ∈ V → i ≠ j →
    (L i).u ≠ (L j).u ∧ ∀ x y, (L i).foot x ≠ (L j).foot y

namespace Bundle
variable [LinearOrder ι]
variable (B₀ : Bundle C V L f H U) (I : Windows C H U l₀ z₀)
variable (diff : Separate V L) (size : V.card ≤ m)
variable (north : ∀ k, ‖f.N-N‖ ≤ C.ε*l₀ k)
include B₀ I diff size north

theorem single (big : frameSize ≤ n) (ends : E ⊆ V ×ˢ V)
    (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, OnSide V L O N e.1 e.2 C H (l₀ k) (z₀ k) f) :
    E.card ≤ frameCost m * V.card := by
  have pick (k : Fin n) (i j : ι) (e : (i,j) ∈ E) :
      ∃ X u r θ, Observation V L O N i j C.ε H X u r θ ∧ θ ∈ Set.Icc (l₀ k) (z₀ k) ∧
        0 ≤ inner ℝ u f.T := obs _ e k
  choose! Y v R d g using pick
  let Z := fun i => base f O (L i)
  let a := fun k i j => width C (R k i j) (d k i j)
  let P : Book ι n := ⟨V,L,Z,f,fun k => l₀ k/2/32,fun k => C.D*z₀ k,Y,a,Route.single V Z,
    spreadLimit C H U,fun t => t/H⟩
  have good : P.Valid := I.valid B₀ (fun _ _ mi mj h => (diff mi mj h).1) O Y a
  apply good.count big size E
  rintro ⟨i,j⟩ h
  obtain ⟨mi,mj⟩ := mem_product.mp (ends h)
  have different : i ≠ j := ne _ h
  refine ⟨mi,mj,dist_pos.mpr ?_,different,?_⟩
  · intro l
    apply (diff mi mj different).2 (Z i) (Z j)
    rw [base_on,base_on]
    exact l
  intro k
  obtain ⟨p,⟨low,high⟩,s⟩ := g k i j h
  have near := (north k).trans (mul_le_mul_of_nonneg_left low C.pos.le)
  have cap : d k i j ≤ U := by
    have z := I.bands.valid k
    have q := I.bands.pos k
    linarith only [high,I.high k,z,q,mul_le_mul_of_nonneg_right C.long (q.le.trans z)]
  have l : H ≤ d k i j := by linarith only [I.low k,B₀.pos,low]
  have first : 64*P.lo k ≤ d k i j := by
    change 64*(l₀ k/2/32) ≤ _
    linarith only [low]
  have last : 32*d k i j ≤ P.hi k := by
    change 32*d k i j ≤ C.D*z₀ k
    linarith only [high,mul_le_mul_of_nonneg_right C.long
      ((B₀.pos.le.trans l).trans high),B₀.pos,l]
  exact Observation.visit (P:=P) p B₀ mi (high.trans (I.bands.cap k)) l near s first last
    (fun _ => rfl) (fun _ => rfl) mj cap rfl rfl

omit B₀ I diff size north in
def needed := 2*frameSize+1

theorem count (len : n = needed) (ends : E ⊆ V ×ˢ V)
    (ne : ∀ e ∈ E, e.1 ≠ e.2)
    (obs : ∀ e ∈ E, ∀ k, Step V L O N e.1 e.2 C.ε H (l₀ k) (z₀ k)) :
    E.card ≤ 2^needed * frameCost m * V.card := by
  let W (b : Fin n → Bool) := E.filter (fun e =>
    ∀ k, OnSide V L O N e.1 e.2 C H (l₀ k) (z₀ k) (Incline.side f (b k)))
  have cover : E ⊆ univ.biUnion W := by
    intro e he
    have pick (k) : ∃ b, OnSide V L O N e.1 e.2 C H (l₀ k) (z₀ k) (Incline.side f b) := by
      obtain ⟨X,u,r,θ,p,l⟩ := obs e he k
      obtain ⟨b,h⟩ := choose_side u f
      exact ⟨b,X,u,r,θ,p,l,h⟩
    choose b g using pick
    exact mem_biUnion.mpr ⟨b,mem_univ _,mem_filter.mpr ⟨he,g⟩⟩
  have bound (b) : (W b).card ≤ frameCost m * V.card := by
    have big : Fintype.card Bool * frameSize < n := by
      rw [Fintype.card_bool,len,needed]
      omega
    obtain ⟨c,t,same⟩ := repeated b big
    have sub : W b ⊆ E := filter_subset _ _
    apply (B₀.side c).single (I.sub t) diff size (N:=N) (O:=O)
      (fun k => by rw [side_N]; exact north _) (by omega) (sub.trans ends) (fun _ z => ne _ (sub z))
    intro e h k
    rw [← same k]
    exact (mem_filter.mp h).2 (t k)
  refine (card_le_card cover).trans ((Storage.union_card_le univ W (fun b _ => bound b)).trans ?_)
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,len,mul_assoc]

end Bundle

end
end Voronoi.Incline
