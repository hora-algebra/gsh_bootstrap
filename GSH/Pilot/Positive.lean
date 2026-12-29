module

public import GSH.Pilot.Orders

@[expose] public section

/-!
Reduction of the actual shifted-position and address demands
to one residue of the copy count. The address and all private
registers are exact on every sufficiently large lift.
-/
set_option autoImplicit false
namespace GSH.Pilot
open Orbit Pinning Pinning.Assembly Physical Stages High PowerTrials
open Mix.Residues
variable {A E M V C H : Type} {T : Avoider.Action A M V}
    {K : Pulse.Kit T C} {P : Config E K.n K.τ}
    {B : Assembly P A K.k} {L : Lamp A} {a : Factors L}
    {u : Orbit.Demand a} {f g : Line A}
    {z x y d q p t₀ m v ℓ ρ η α κ : Int} {j : P.J} {b : P.B}
    {r : Role K.n} {D : B.Draft z r j b η}

variable {I : Type} {U S W c h : Int} {R : Registry I U B.F.N}

structure Transfer (R : Registry I U B.F.N) (X : I) (a : Factors L)
    (S W p q v x c α h : Int) : Prop where
  residue : Digit W h
  all : ∀ t, t%W=h → p+x<c+q*t+α → ∃ e, 0<e ∧
    p+x+e*S=c+q*t+α ∧ Class B a q p v (x+e*S) ∧
    Mix.Guards.Lift R.book R.m e X x

theorem positive (common : Common a d K.τ U) (base : Basis R S W)
    (pq : 0<q) (small : q≤d)
    (phase : v%q=(c+α)%q) (p : Int) (X : I) (nom : Digit B.F.N x) :
    ∃ h, Transfer R X a S W p q v x c α h := by
  have pq' := common.all q pq small
  have div := Int.dvd_trans (Int.dvd_mul_right _ _) pq'
  have d₀ : S*R.width*(U/q)∣W := by
    apply Int.dvd_trans _ base.factor
    refine ⟨q,?_⟩
    rw [Int.mul_assoc (S*R.width),Int.ediv_mul_cancel div]
  obtain ⟨h,h₀,w⟩ := R.reserve div base.sp base.wp
    (Mix.LongLift.one_mod base.single) d₀ phase p X nom
  refine ⟨h,h₀,?_⟩
  intro t e enough
  obtain ⟨e,j,s,g,a⟩ := w t e enough
  rw [Int.add_assoc] at g
  exact ⟨e,j,s,⟨down g pq',down g common.small⟩,a⟩

theorem split_phase (pq : 0<q) (c v : Int) :
    ∃ α, Digit q α ∧ v%q=(c+α)%q := by
  refine ⟨(v-c)%q,Ordinary.rem pq _,?_⟩
  rw [Int.add_emod c,Int.emod_emod,←Int.add_emod,show c+(v-c)=v by omega]

theorem split_aligned (sel : Slot u f g q d ℓ ρ K.τ v κ)
    (large : L.Q<q) (c : Int) (aligned : L.enters q g c)
    (p : Mix.Period.Least q g)
    (window : ∃ y, y%(q*K.τ)=v%(q*K.τ) ∧ y%a.total=v%a.total ∧
      ℓ≤y-L.k-12*L.b ∧ y+q+d+L.k≤ρ) :
    Digit q κ ∧ v%q=(c+κ)%q := by
  obtain ⟨y,ph,e,lo,hi⟩ := window
  have h := (sel.use y ph e lo hi).2 large
  obtain ⟨j,k,_⟩ := L.permitted p large h
  have b : (y-κ)%q=c%q := h.1.trans aligned.symm
  have eq := congr_add b (show κ%q=κ%q from rfl)
  rw [Int.sub_add_cancel] at eq
  exact ⟨⟨Int.le_of_lt j,by have := L.look;have := L.kp;omega⟩,
    (down ph (Int.dvd_mul_right ..)).symm.trans eq⟩

end GSH.Pilot
