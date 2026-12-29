module

public import GSH.Dispatch.Periodic

@[expose] public section

/-!
The common future marker may be only a formal reference, when
no actual next marker in the band is distant. Fix it uniformly
over every request and every active trial.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}
namespace Clock
variable (C : Clock D a) {v : Fin n → D.Request} {x : Fin n → Int}
  {h : Int} {marker : Int → Prop}
open Mix.Microscopic

structure Narrow (L : Lamp A) (f : High.Line A) (d δ : Int) (E : Int → Prop) : Prop where
  defined : ∀ x, E x → L.definedAt f x
  near : ∀ x y, E x → E y → x≤y+2*d
  span : ∀ x y, E x → E y → x<y+trigger δ

variable {E : Int → Prop}

theorem cohort (h : Narrow L f d δ E) (w : D.Request) :
    Cohort (C.demand w (trigger δ)) f d E := by
  refine ⟨h.defined,h.near,?_⟩
  intro x y a b
  have := h.span x y a b
  simp only [demand]
  omega

def distant (L : Lamp A) (f : High.Line A) (δ : Int) (E : Int → Prop) (t : Int) :=
  ∃ c z, E c ∧ Readings L f c z t ∧ c+trigger δ≤t

theorem reference (h : Narrow L f d δ E) :
    ∃ t, ∀ y, distant L f δ E y → y=t := by
  apply common_reference (f:=id)
  rintro _ _ ⟨u,i,iu,w,l⟩ ⟨v,j,jv,m,r⟩
  exact future_far w.east m.east ⟨h.span _ _ iu jv,h.span _ _ jv iu⟩ l r

def sets (w : D.Request) (t k : Int) :=
  ∀ y c, y%(a.F*a.P)=k%(a.F*a.P) → y≤c → c≤y+L.k → C.fixed w c t

theorem center (h : Narrow L f d δ E)
    (main : ∀ y, distant L f δ E y → y=t) (w : D.Request) :
    ∃ k, Coarse (C.demand w (trigger δ)) f E k ∧ C.sets w t k := by
  let req := C.demand w (trigger δ)
  let west (z : Int) := ∃ c t, E c ∧ Readings L f c z t ∧ z+req.before≤c
  have band : Cohort req f d E := C.cohort h w
  obtain ⟨z,prior⟩ := common_reference (E:=west) (f:=id) (by
    rintro x y ⟨v,t,a,e,b⟩ ⟨w,t',g,i,k⟩
    exact past_far e.west i.west ⟨(band.small _ _ a g).1,(band.small _ _ g a).1⟩ b k)
  obtain ⟨k,ok⟩ := req.rough z t
  have coarse (y c : Int) (e : y%(a.F*a.P)=k%(a.F*a.P)) (b : y≤c ∧ c≤y+L.k) :
      Mix.Carry.Close a.F (t-c) req.far L.k := future_coarse (ok _ e).1 b
  refine ⟨k,⟨?_⟩,?_⟩
  · intro c i j m read x e b
    constructor
    · intro k
      rw [main j ⟨_,_,m,read,k⟩]
      exact coarse x c e b
    intro k
    rw [show i=z from prior _ ⟨_,_,m,read,k⟩]
    exact past_coarse (ok x e).2 b
  intro y c hit lo hi
  have r := coarse y c hit ⟨lo,hi⟩
  rw [C.rough] at r
  exact r

end Clock
end
end GSH.Dispatch
