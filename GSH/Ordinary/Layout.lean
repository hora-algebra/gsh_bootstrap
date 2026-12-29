import GSH.Ordinary.Mechanism

/-!
The unit scale interface of §§2.8 and 4.2, with independent left and
right integer constraints and a right vector of exact relative residues.
This file uses the public GSH.High.Layout without any change.
-/

set_option autoImplicit false
namespace GSH.Ordinary.Clock
open High Stages Pack
variable {n k : Nat} {τ : Int} {A E : Type} (C : Clock A E n τ k)

theorem cover (z : Int) (lo : 0≤z) (hi : z<C.O.N) (f : Family n) (e : E) (w : Word A)
    (bound : f.late=true → (w.length:Int)<(C.scale.lev (f.h.val+1)).d) :
    ∃ t x y v, C.info t=(f,e) ∧ (f.late=true → C.cert t=w) ∧
       C.placement.L t x ∧ C.placement.R C.cap t y v ∧ x+y=z := by
  obtain ⟨d,g⟩ := cert_available C.G.part k C.tp f w bound
  obtain ⟨t,x,y,v,lab,aux,left,right,sum⟩ :=
    C.placement.cover C.cap z ⟨lo,hi⟩ (stage f) (f.h,e) d
  refine ⟨⟨stage f,t⟩,x,y,v,?_,?_,left,right,sum⟩
  · change (family (stage f) (C.G.label (stage f) t).1.1,(C.G.label (stage f) t).1.2)=(f,e)
    rw [lab]
    exact congrArg (fun a => (a,e)) (family_stage f)
  · intro late
    exact (congrArg Subtype.val aux).trans (g late)

noncomputable def layout : High.Layout A E n τ k where
  toFrame := C.scale.frame n
  Tag := C.T
  info := C.info
  cert := C.cert
  L := C.placement.L
  R := C.placement.R C.cap
  read := C.read
  claim := C.claim
  left := C.left
  agree := by
    intro t x y v l r
    obtain ⟨d,s,h⟩ := Placement.agree l r
    exact ⟨d.1,d.2,congrArg projectPair s,
      fun i e _ => h i (C.scale.LP _) (C.links t i e)⟩
  cross := by
    intro t u x y v z ε neq l r lo hi _ _ target
    have f := Placement.cross neq l r lo hi (z:=z) target
    exact congrArg (projectPair (n:=n) (E:=E)) f
  cover := C.cover

end GSH.Ordinary.Clock

namespace GSH.High

/-- Existence of the unit-scale local-trial layout, with a newly chosen
certificate alphabet at every later module. -/
theorem hasLayout {A E : Type} {n k : Nat} {τ : Int} : HasLayout A E n τ k := by
  rintro ⟨l,_,listed⟩ he _ positive
  obtain ⟨C⟩ := Ordinary.clock n k (A:=A) ⟨l,listed⟩ he positive
  exact ⟨C.layout⟩

end GSH.High
