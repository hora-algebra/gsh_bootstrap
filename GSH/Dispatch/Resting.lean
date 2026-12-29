module

public import GSH.Dispatch.Moving

@[expose] public section

/-!
§11.3, late ordinary placements. With no interior marker
use a stronger auxiliary demand. This fixes the common
center even when the nearest forward marker is close.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}
open Pinning Pinning.Assembly Pilot Physical
variable {E : Type} {n₀ k₀ : Nat} {τ : Int} {P : Config E n₀ τ}
  {B : Assembly P A k₀} {η : Int} {idx : P.J} {b₀ : P.B} {o : Int}
  {role : Role n₀} {draft : B.Draft η role idx b₀ o} {R : Request draft}
  {veto display spots : Int → Prop} {prot : Protection B veto display}
namespace Clock
variable (C : Clock D a) {x : Int} {w : D.Request}

variable {family : High.Family n₀} {α : Int} {draft₁ : B.Draft η (.ordinary family) idx b₀ o}
  {R₁ : Request draft₁}

theorem token (tune : Tune P a) (S : Stretch L f g q d l r)
    (large : q≤trigger δ) (w : D.Request) (b : Int) :
    ∃ α, Digit P.D α ∧
      Token (C.demand w (limit L q δ)) f g q d l r b α := by
  by_cases h : q<L.B
  · obtain ⟨α,lo,hi,yes⟩ := S.noPilot h (C.demand w (limit L q δ)) b
    exact ⟨α,⟨lo,Int.lt_of_lt_of_le hi tune.room.1⟩,yes⟩
  obtain ⟨α,lo,hi,yes⟩ := S.markedPilot (by omega) (C.demand w (limit L q δ))
    b tune.token (by simp only [demand,limit,ite_eq_right h];omega)
  exact ⟨α,⟨lo,Int.lt_of_lt_of_le hi tune.room.2⟩,yes⟩

def Delayed (R₁ : Request draft₁) (w : D.Request) (f : High.Line A)
    (veto : Int → Prop) (l r q d δ x α c : Int) :=
  ∃ i tag y, R₁.Issued i tag (c-x) y ∧ (∀ j, veto j → ¬B.marked j tag.1) ∧
    B.F.offset tag=α+P.D*draft₁.value ∧ l+L.k+q≤c ∧ c+L.k≤r ∧
    (C.demand w (limit L q δ)).Passes d L.m f c

theorem all_late (tune : Tune P a)
    (token : Token (C.demand w (limit L q δ)) f g q d l r (x+P.D*draft₁.value) α)
    (pq : 0<q) (pd : 0<d) (collar : Collar B L family x (α+P.D*draft₁.value) q l r d)
    (use : R₁.Uses prot) (fine : Digit P.D α)
    (room : (L.k+3*L.b+1).toNat+reserve n L.k<P.copies) :
    many n L.k (C.Delayed R₁ w f veto l r q d δ x α) := by
  obtain ⟨bad,sm,all⟩ := Pilot.late tune token pq pd collar use fine
  let taken (i : Fin P.copies) (c : Int) := ∃ t y, R₁.Issued i t (c-x) y
  apply abundant sm room (R:=taken)
  · intro i e
    obtain ⟨v,u,y,g,clear,_,offset,pass⟩ := all i e
    have one := (B.F.left g.1.2.2.1).2.2 family (congrArg Prod.fst g.1.1)
    rw [offset] at one
    have base : R₁.Issued i v (x+u-x) y := by rwa [show x+u-x=u by omega]
    have := collar.left _ one
    have := collar.right _ one
    have := L.bp
    exact ⟨x+u,⟨v,y,base⟩,i,v,y,base,clear,offset,by omega,by omega,pass⟩
  · rintro _ _ _ ⟨_,_,u⟩ ⟨_,_,v⟩
    exact u.injective v rfl

end Clock
end
end GSH.Dispatch
