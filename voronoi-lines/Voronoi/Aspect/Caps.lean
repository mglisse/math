import Voronoi.Aspect.Chord

/-!
# Group marks by the direction of their chords
-/

namespace Voronoi.Aspect

open Finset Exponent Exponent.Count Nearest Budget Orders Short Transverse ContactOrder
open scoped Classical
noncomputable section

variable {χ : Option ℕ}
variable {S : Sample R3 χ} {i j k l : Finset S.label} {x y u v : S.label}
variable {N O Z T X Y U V Q W : R3} {a b d r s c θ τ ε δ σ h A B C D E H K M R ρ κ η J L : ℝ}
variable {n q l₀ n₀ k₀ b₀ : ℕ} {P : Angles χ} {F : S.label → S.label → Prop}
variable {I : Finset (Finset S.label)} {w : Finset S.label → ℝ}
variable {f : ℕ → ℕ}
variable {z z' : S.label}
open Breadth
open Bundle (stretch expanded projection station_step measured translate perpendicular)
variable {m l₀' : ℕ}

open Bundle (gap)

structure Thin (τ c : ℝ) (S : Sample R3 χ) (a : ℝ) : Prop where
  pos : 0 < a
  size : 64*a ≤ c
  band : Band S τ a

def Pointed (τ c : ℝ) (S : Sample R3 χ) :=
  ∃ a, Thin τ c S a ∧ ∃ N, ‖N‖ = 1 ∧ ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ 4*a

theorem beam (p : Thin τ c S a) (l : 128000000*c ≤ τ) (u : ‖N‖ = 1)
    (v : ∀ i ∈ S.M, ∀ x ∈ i, ‖(S.L x).u-N‖ ≤ 4*a) :
    Beam S N (32*a) c := by
  have pa := p.pos
  have g : 0 < 32*a := by positivity
  refine ⟨g,by linarith only [p.size],u,?_,?_,?_,?_⟩
  · intro i m x h
    linarith only [v _ m _ h,pa]
  · intro i m x h y k
    exact ((p.band _ m).2 _ h _ k).trans
      (mul_le_mul_of_nonneg_right (by linarith only [pa]) (S.positive_d _ m).le)
  · intro i m
    obtain ⟨x,h,y,k,b⟩ := (p.band _ m).1
    refine ⟨x,h,y,k,le_trans ?_ b⟩
    linarith only [mul_le_mul_of_nonneg_right l (mul_pos pa (S.positive_d _ m)).le]
  intro i m x h y k
  rw [dist_comm,measured g,max_le_iff,inv_mul_le_iff₀ g]
  have z : dist (S.Q i y) (S.Q i x) ≤ S.d i := (ordinary S).spread _ m _ k _ h
  refine ⟨z,(projection u (S.L x).unit _).trans ?_⟩
  have b : ‖Height.h (S.L x).u (S.Q i y-S.Q i x)‖ ≤ a*S.d i := by
    change ‖Height.h (S.L x).u (S.Q i y-(S.L x).foot (S.X i))‖ ≤ _
    rw [Bundle.residual]
    exact (p.band _ m).2 _ h _ k
  rw [norm_sub_rev N]
  rw [dist_eq_norm] at z
  linarith only [b,mul_le_mul (v _ m _ h) z (norm_nonneg _) (by positivity),
    mul_pos pa (S.positive_d _ m)]

theorem pointed (V : Motion χ) (P : Angles χ) (p : Setup c ε η J)
    (g : 100*c ≤ (P.atQ 0).δ) (l : 128000000*c ≤ τ) :
    Guard.Bound (χ:=χ) (Pointed τ c) := by
  refine by_normals p (grouped V P p g) ?_ ?_
  · rintro S ⟨a,t,_⟩ i m
    linarith only [t.band.short m,mul_le_mul_of_nonneg_right t.size (S.positive_r _ m).le,
      mul_pos t.pos (S.positive_r _ m)]
  rintro S ⟨a,t,N,u,v⟩ I sub cap bands
  have h : Thin τ c (S.within I sub) a := ⟨t.pos,t.size,t.band.sub sub⟩
  exact ⟨N,_,beam h l u (fun _ m => v _ (sub m)),cap,bands⟩

theorem thin (b : Guard.Bound (χ:=χ) (Pointed τ c)) :
    Guard.Bound (χ:=χ) (fun S => ∃ a, Thin τ c S a) := by
  have cost : Guard.Bound (χ:=χ) (fun S => ∃ N, Pointed τ c (Bundle.orient S N)) := by
    obtain ⟨f,s,h⟩ := b
    exact ⟨f,s,fun S ⟨N,l⟩ => h (Bundle.orient S N) l⟩
  obtain ⟨D,pack⟩ := Spatial.packing R3 4
  refine Bundle.parts cost (4*D) ?_
  rintro S ⟨a,p⟩
  choose! V norm near using fun i m => p.band.direction p.pos (i:=i) m
  letI : DecidableEq R3 := Classical.typeDecidableEq _
  obtain ⟨T,z,sub,step,f⟩ := Bundle.patch_cover p.pos (S.M.image V)
  let N := fun i => z (V i)
  have g (i) (m : i ∈ S.M) : N i ∈ T ∧ dist (V i) (N i) ≤ a :=
    f _ (mem_image_of_mem V m)
  have h (i) (m : i ∈ S.M) (x) (hx : x ∈ i) : gap (S.L x).u (N i) ≤ 4*a := by
    refine (Bundle.gap_triangle _ (V i) _).trans ?_
    linarith only [near _ m _ hx,(g _ m).2]
  refine ⟨R3,N,?_,?_⟩
  · intro e _
    refine (card_le_card ?_).trans (Bundle.near_caps p.pos pack step (S.L e.1).u)
    intro Z b
    obtain ⟨i,m,rfl⟩ := mem_image.mp b
    obtain ⟨m,c⟩ := mem_occurrences.mp m
    exact mem_filter.mpr ⟨(g _ m).1,h _ m _ (mem_two.mp c).1⟩
  intro i m
  have unit : ‖N i‖ = 1 := by
    obtain ⟨j,l,e⟩ := mem_image.mp (sub (g _ m).1)
    rw [← e]
    exact norm _ l
  have s : (S.piece N i).M ⊆ S.M := fun _ h => (mem_fiber.mp h).1
  refine ⟨N i,a,⟨p.pos,p.size,(p.band.sub s).face (N i)⟩,N i,unit,?_⟩
  intro j u x v
  change ‖((S.L x).face (N i)).u-N i‖ ≤ 4*a
  rw [Bundle.face_gap _ unit,← (mem_fiber.mp u).2]
  exact h _ (s u) _ v

end
end Voronoi.Aspect
